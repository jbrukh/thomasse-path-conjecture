import Thomasse.AllDegrees.PinMoves

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop} {W : List V} {a : Nat} {α β : V} {Y : V → Prop}

/-- If the last vertex of a pinned window is unavailable, its union with
the shifted positions loses one position. -/
private theorem pinnedBeforeLast (X : List Nat) (nd : X.Nodup) (p b : Nat)
    (bounds : ∀ j ∈ X, 0 < j ∧ p < j+b ∧ j < p) :
    2*X.length ≤ b + (overlaps X).length := by
  by_cases positive : 0 < b
  · have bound := pinnedWindow X nd (p-1) (b-1) (by
      intro j hj
      obtain ⟨h,lo,hi⟩ := bounds j hj
      exact ⟨h,by omega,by omega⟩)
    omega
  · have empty : X = [] := List.eq_nil_iff_forall_not_mem.mpr (fun j hj => by
      obtain ⟨_,lo,hi⟩ := bounds j hj
      omega)
    simp [empty]

theorem pinCount (p : Path E) (M : List V) (nd : M.Nodup) (b : Nat)
    (suffix : ∀ x ∈ M, ∃ A B : List V, p.vertices = A ++ x :: B ∧ (x :: B).length ≤ b) :
    let k := (overlaps (positions p.vertices M)).length
    2*M.length ≤ b+1+k ∧ (p.last ∉ M → 2*M.length ≤ b+k) := by
  classical
  have onPath : M ⊆ p.vertices := by
    intro x hx; obtain ⟨A,B,eq,_⟩ := suffix x hx; simp [eq]
  have bounds {j} (hj : j ∈ positions p.vertices M) :
      0 < j ∧ p.vertices.length < j+b ∧ j ≤ p.vertices.length ∧ (p.last ∉ M → j < p.vertices.length) := by
    obtain ⟨v,hv,idx⟩ := List.mem_map.mp hj
    obtain ⟨A,B,eq,len⟩ := suffix v hv
    have n := List.pairwise_append.mp ((congrArg List.Nodup eq).mp p.simple)
    have fresh : v ∉ A := fun h => n.2.2 v h v (by simp) rfl
    change p.vertices.idxOf v + 1 = j at idx
    simp [eq,List.idxOf_append,fresh] at idx
    have size : p.vertices.length = A.length+(B.length+1) := by simp [eq]
    simp only [List.length_cons] at len
    refine ⟨by omega,by omega,by omega,?_⟩
    intro no
    by_cases h : B = []
    · have whole : p.before ++ [p.last] = A ++ [v] := by simpa [h,Path.vertices] using eq
      have last : p.last = v := by
        have e := congrArg List.getLast? whole
        simpa using e
      exact False.elim (no (last ▸ hv))
    · have nonempty := List.length_pos_iff.mpr h; omega
  have n := positions_nodup nd onPath
  have h := pinnedWindow _ n p.vertices.length b (fun j hj =>
    ⟨(bounds hj).1,(bounds hj).2.1,(bounds hj).2.2.1⟩)
  rw [positions_length] at h
  refine ⟨by omega,?_⟩
  intro no
  simpa using pinnedBeforeLast _ n p.vertices.length b (fun j hj =>
    ⟨(bounds hj).1,(bounds hj).2.1,(bounds hj).2.2.2 no⟩)

namespace Pinned
variable (ref p : Pinned E W a α β Y)

abbrev R := (family E W a α β Y).Mobile ref (fun _ => True)
abbrev Q := (family E W a α β Y).InImage ref ref.R
noncomputable def Z := select W (fun x => ¬ ref.R x ∧ ¬ ref.Q x)
noncomputable def extra (w : V) := select W (fun x => E w x ∧ ¬ ref.Q x)
noncomputable def blanksOnR : Nat := by classical exact if ref.R ref.K.last then 2 else 1

theorem numberOfBlanks : ref.blanksOnR = 1 ∨ ref.blanksOnR = 2 := by
  classical by_cases h : ref.R ref.K.last <;> simp [blanksOnR,h]

theorem rootNotImage {v : V} (h : v = α ∨ v = β) : ¬ ref.Q v := by
  rintro ⟨x,_,edge⟩
  exact (((family E W a α β Y).image ref v).mp ⟨x,edge⟩).2 h

theorem blankBound (nd : W.Nodup) :
    (select W ref.Q).length + ref.blanksOnR ≤ (select W ref.R).length := by
  classical
  let F := family E W a α β Y
  let listR := select W ref.R
  have mobile := (F.mobileQualifies ref (fun _ => True) trivial).1
  have freeR : ref.H.path.last ∈ listR := mem_select.mpr ⟨ref.free_mem,mobile⟩
  have fBlank := (ref.blanks ref.free_mem).mpr (.inr rfl)
  have pBlank := (ref.blanks ref.pin_mem).mpr (.inl rfl)
  let usable := listR.erase ref.H.path.last
  have pinNe : ref.K.last ≠ ref.H.path.last := by
    intro eq
    apply ref.apart ref.K.last (by simp [Path.vertices])
    rw [eq]; exact ref.H.path_subset (by simp [Path.vertices])
  have compare (L : List V) (keep : ∀ x ∈ listR, x ≠ ref.H.path.last → x ≠ ref.K.last → x ∈ L) :
      (select W ref.Q).length ≤ L.length := by
    have inc : select W ref.Q ⊆ L.filterMap ref.next := by
      intro y hy
      obtain ⟨u,ru,h⟩ := (mem_select.mp hy).2
      change ref.next u = some y at h
      have um : u ∈ W := (ref.covers u).mp (ref.edgeTails.mem_iff.mp
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨(u,y),ref.next_iff.mp h,rfl⟩))))
      exact List.mem_filterMap.mpr ⟨u,keep u (mem_select.mpr ⟨um,ru⟩)
        (fun eq => by rw [eq,fBlank] at h; contradiction)
        (fun eq => by rw [eq,pBlank] at h; contradiction),h⟩
    exact Nat.le_trans (cardLE (select_nodup nd _) inc) (List.length_filterMap_le ..)
  have size : usable.length = listR.length - 1 := List.length_erase_of_mem freeR
  have pos := List.length_pos_of_mem freeR
  by_cases h : ref.R ref.K.last
  · have pm : ref.K.last ∈ usable := (List.mem_erase_of_ne pinNe).mpr (mem_select.mpr ⟨ref.pin_mem,h⟩)
    have bound := compare (usable.erase ref.K.last) (fun x xr xf xp =>
      (List.mem_erase_of_ne xp).mpr ((List.mem_erase_of_ne xf).mpr xr))
    rw [List.length_erase_of_mem pm] at bound
    have length := List.length_pos_of_mem pm
    have two : ref.blanksOnR = 2 := by simp [blanksOnR,h]
    change _ + _ ≤ listR.length
    omega
  · have bound := compare usable (fun x xr xf _ => (List.mem_erase_of_ne xf).mpr xr)
    have one : ref.blanksOnR = 1 := by simp [blanksOnR,h]
    change _ + _ ≤ listR.length
    omega

theorem fixedPin (one : ref.blanksOnR = 1) (free : ref.R p.H.path.last)
    (fixed : (family E W a α β Y).Agrees ref p ref.R) :
    p.K.last = ref.K.last ∧ ¬ ref.R p.K.last := by
  classical
  have notR : ¬ ref.R ref.K.last := by intro h; simp [blanksOnR,h] at one
  have blank := (fixed _ notR).trans ((ref.blanks ref.pin_mem).mpr (.inl rfl))
  rcases (p.blanks ref.pin_mem).mp blank with e|e
  · exact ⟨e.symm,e ▸ notR⟩
  · exact False.elim (notR (e ▸ free))

theorem rootHeadCount (long : a < p.H.path.vertices.length) (free : ref.R p.H.path.last)
    (fixed : (family E W a α β Y).Agrees ref p ref.R) :
    (select [p.H.path.first,p.K.first] (E p.H.path.last)).length ≤ ref.blanksOnR := by
  classical
  rcases ref.numberOfBlanks with one|two
  · obtain ⟨_,off⟩ := ref.fixedPin p one free fixed
    have ne : ¬ (E p.H.path.last p.H.path.first ∧ E p.H.path.last p.K.first) := by
      rintro ⟨h,k⟩
      obtain ⟨q,last,same⟩ := p.exchangePin long h k
      apply off
      rw [← last]
      apply (family E W a α β Y).release ref (fun _ => True) trivial (c := q) trivial
      intro x nx _
      exact (same x).trans (fixed x nx)
    by_cases h : E p.H.path.last p.H.path.first <;> by_cases k : E p.H.path.last p.K.first <;>
      simp_all [select]
  · rw [two]
    exact List.length_filter_le _ [_,_]

end Pinned
end Thomasse.AllDegrees
