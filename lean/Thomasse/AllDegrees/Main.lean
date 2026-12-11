import Thomasse.AllDegrees.Marking

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- Thomassé's directed path conjecture. In any finite nonempty oriented
graph of minimum outdegree at least d, some simple directed path has at
least 2d arcs. The ambient vertex type need not be finite. -/
theorem thomasse (ori : Oriented E) {T : List V} {d : Nat} (_positive : 0 < d)
    (deg : MinOut E T d) : Long E T (2*d) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨S,sub,strong,degree⟩ := sink E deg
  have fail : ¬ Long E S (2*d) := fun p => no (mono E sub (Nat.le_refl _) p)
  obtain ⟨a,lo,large,cap⟩ := criticalThreshold ori degree fail
  obtain ⟨s⟩ := reserveCycles large cap
  obtain ⟨r⟩ := buildReturn s ori degree lo cap
  obtain ⟨x,L,eq⟩ := List.exists_cons_of_ne_nil (r.entries_nonempty strong)
  have xu := r.entries_spare cap (by simp [eq] : x ∈ r.entries)
  obtain ⟨C,hc,_⟩ := List.mem_flatten.mp xu
  have largeC := r.legal C hc
  have count := cardLE (r.chosen.cycles _ hc).1 (B := r.U)
    (fun _ h => List.mem_flatten.mpr ⟨C,hc,h⟩)
  have small := r.smallSpare
  exact r.markingContradiction ori degree lo (by omega) cap (r.entrySize ori degree lo cap)

/-- The exact-length formulation, giving the walk, its distinct vertices
and their containment in the original graph explicitly. -/
theorem thomasseExact (ori : Oriented E) {T : List V} {d : Nat} (positive : 0 < d)
    (deg : MinOut E T d) : ∃ x L y, Walk E x L y ∧ (L ++ [y]).Nodup ∧
    (L ++ [y]) ⊆ T ∧ L.length = 2*d := by
  obtain ⟨x,L,y,w,nd,sub,len⟩ := thomasse ori positive deg
  let A := L.take (2*d)
  let B := L.drop (2*d)
  have parts : A++B=L := List.take_append_drop ..
  obtain ⟨t,walk,tail⟩ := splitWalk E (A := A) (B := B) (parts ▸ w)
  have rest := heads_steps B y
  rw [walkHead tail] at rest
  have full : (A++[t]) ++ (steps B y).map Prod.snd = L++[y] := by
    rw [← parts,List.append_assoc,List.append_assoc,← rest]
    rfl
  have prefixList : List.Sublist (A++[t]) (L++[y]) := full ▸ List.sublist_append_left _ _
  exact ⟨x,A,t,walk,prefixList.nodup nd,fun _ h => sub (prefixList.subset h),by simp [A,Nat.min_eq_left len]⟩

/-- A formulation entirely in standard Lean types. A nonempty finite
Boolean adjacency matrix has a sequence of 2d+1 distinct indices with
an arc between every consecutive pair. -/
theorem finitePath {n d : Nat} (nonempty : 0 < n) (positive : 0 < d)
    (arc : Fin n → Fin n → Bool)
    (orientation : ∀ x y, arc x y = true → arc y x = false)
    (outdegree : ∀ x, d ≤ ((List.finRange n).filter (arc x)).length) :
    ∃ p : Fin (2*d+1) → Fin n, (∀ i j, p i = p j → i = j) ∧
      ∀ i : Fin (2*d), arc (p i.castSucc) (p i.succ) = true := by
  let E := fun x y => arc x y = true
  have ori : Oriented E := by
    intro x y h opposite
    have f := orientation x y h
    change arc y x = true at opposite
    simp [opposite] at f
  have nd : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt eq
    have vals := congrArg Fin.val eq
    simp at vals
    omega
  have degree : MinOut E (List.finRange n) d := by
    refine ⟨List.length_pos_iff.mp (by simpa),fun x _ =>
      ⟨_,nd.filter (arc x),outdegree x,fun _ h => List.mem_filter.mp h⟩⟩
  obtain ⟨_,L,y,walk,unique,_,len⟩ := thomasseExact ori positive degree
  let vertices := L++[y]
  have size : vertices.length = 2*d+1 := by simp [vertices,len]
  let p := fun i : Fin (2*d+1) => vertices[i.val]'(by rw [size]; exact i.isLt)
  refine ⟨p,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    have distinct := List.pairwise_iff_getElem.mp unique
    have both (i j : Fin (2*d+1)) (lt : i.val < j.val) : p i ≠ p j :=
      distinct i.val j.val (by change _ < vertices.length; rw [size]; exact i.isLt)
        (by change _ < vertices.length; rw [size]; exact j.isLt) lt
    by_cases lt : i.val < j.val
    · exact False.elim (both i j lt eq)
    · by_cases gt : j.val < i.val
      · exact False.elim (both j i gt eq.symm)
      · omega
  · intro i
    apply steps_valid walk
    apply stepAt (i := i.val)
    · exact List.getElem?_eq_getElem (l := vertices) (size ▸ i.castSucc.isLt)
    · exact List.getElem?_eq_getElem (l := vertices) (size ▸ i.succ.isLt)

end Thomasse.AllDegrees
