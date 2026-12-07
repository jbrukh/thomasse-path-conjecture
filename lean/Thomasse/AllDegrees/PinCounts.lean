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

/-- The parameter used in the two-path count equals the exact number
of undefined successors among the movable tails. -/
theorem blankCount (nd : W.Nodup) :
    (select W ref.Q).length + ref.blanksOnR = (select W ref.R).length := by
  classical
  let F := family E W a α β Y
  let blanks := select (select W ref.R) (fun x => ref.next x = none)
  have count := F.countEnds ref ref (R := ref.R) (fun _ _ => rfl) W nd (by
    intro x y arc
    have e := ref.next_iff.mp arc
    have tail := ref.edgeTails.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨(x,y),e,rfl⟩)))
    exact ⟨(ref.covers _).mp tail,((F.image ref y).mp ⟨x,arc⟩).1⟩)
  change (select W ref.Q).length + blanks.length = _ at count
  let ends := if ref.R ref.K.last then [ref.K.last,ref.H.path.last] else [ref.H.path.last]
  have mobile := (F.mobileQualifies ref (fun _ => True) trivial).1
  change ref.R ref.H.path.last at mobile
  have apart : ref.K.last ≠ ref.H.path.last := by
    intro eq
    apply ref.apart ref.K.last (by simp [Path.vertices])
    rw [eq]; exact ref.H.path_subset (by simp [Path.vertices])
  have distinct : ends.Nodup := by dsimp only [ends]; split <;> simp [apart]
  have same (x) : x ∈ blanks ↔ x ∈ ends := by
    change x ∈ select (select W ref.R) _ ↔ _
    simp only [mem_select]
    by_cases pin : ref.R ref.K.last
    · simp only [ends,if_pos pin,List.mem_cons,List.not_mem_nil,or_false]
      exact ⟨fun ⟨⟨xw,_⟩,h⟩ => (ref.blanks xw).mp h,fun e => by
        rcases e with rfl|rfl
        · exact ⟨⟨ref.pin_mem,pin⟩,(ref.blanks ref.pin_mem).mpr (.inl rfl)⟩
        · exact ⟨⟨ref.free_mem,mobile⟩,(ref.blanks ref.free_mem).mpr (.inr rfl)⟩⟩
    · simp only [ends,if_neg pin,List.mem_singleton]
      exact ⟨fun ⟨⟨xw,rx⟩,h⟩ => ((ref.blanks xw).mp h).resolve_left (fun eq => pin (eq ▸ rx)),
        fun eq => eq ▸ ⟨⟨ref.free_mem,mobile⟩,(ref.blanks ref.free_mem).mpr (.inr rfl)⟩⟩
  have eq := Nat.le_antisymm (cardLE (select_nodup (select_nodup nd ref.R) _) (fun {x} h => (same x).mp h))
    (cardLE distinct (fun {x} h => (same x).mpr h))
  have size : ends.length = ref.blanksOnR := by dsimp [ends,blanksOnR]; split <;> rfl
  rw [← size,← eq]
  exact count

theorem blankBound (nd : W.Nodup) :
    (select W ref.Q).length + ref.blanksOnR ≤ (select W ref.R).length :=
  Nat.le_of_eq (ref.blankCount nd)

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
