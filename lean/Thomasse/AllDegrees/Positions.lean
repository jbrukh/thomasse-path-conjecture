import Thomasse.AllDegrees.Endpoints

/-! Window counts on actual one-based path positions. The predecessor of
position one is the formal position zero. -/
namespace Thomasse.AllDegrees
universe u
variable {V : Type u}

/-- Inclusion-exclusion with an ambient list containing the union. -/
theorem unionBound (A B U : List V) (na : A.Nodup) (nb : B.Nodup) (au : A ⊆ U) (bu : B ⊆ U) :
    A.length + B.length ≤ U.length + (select A (fun x => x ∈ B)).length := by
  let rest := select A (fun x => x ∉ B)
  have disjoint : (rest ++ B).Nodup := List.pairwise_append.mpr
    ⟨select_nodup na _,nb,fun x hx y hy eq => (mem_select.mp hx).2 (eq ▸ hy)⟩
  have cap := cardLE disjoint (B := U) (by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => au (mem_select.mp h).1) (fun h => bu h))
  have size := select_split A (fun x => x ∈ B)
  change (select A (fun x => x ∈ B)).length + rest.length = A.length at size
  simp only [List.length_append] at cap
  omega

/-- Earlier positions of consecutive marked pairs in an arbitrary simple list of marks. -/
noncomputable def overlaps (X : List Nat) := select X (fun i => i+1 ∈ X)

/-- The union of X and its predecessor positions, listing positions in X
only when they do not already occur among the predecessors. -/
noncomputable def predecessorUnion (X : List Nat) :=
  select X (fun j => j+1 ∉ X) ++ X.map (fun j => j-1)

/-- Lemma 4. The union has no repetitions and its cardinality plus the
overlap cardinality is exactly twice the number of selected positions. -/
theorem positionIdentity (X : List Nat) (nd : X.Nodup) (pos : ∀ j ∈ X, 0 < j) :
    (predecessorUnion X).Nodup ∧ 2*X.length = (predecessorUnion X).length + (overlaps X).length := by
  have distinct : (X.map (fun j => j-1)).Nodup := List.pairwise_map.mpr (nd.imp_of_mem (by
    intro x y hx hy ne eq
    have := pos x hx
    have := pos y hy
    exact ne (by omega)))
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨select_nodup nd _,distinct,?_⟩
    rintro x hx _ hy rfl
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp hy
    have positive := pos j hj
    exact (mem_select.mp hx).2 ((show x+1 = j by omega) ▸ hj)
  · have split := select_split X (fun j => j+1 ∈ X)
    simp only [predecessorUnion,overlaps,List.length_append,List.length_map]
    omega

private theorem pred_count (X U : List Nat) (nd : X.Nodup) (pos : ∀ j ∈ X, 0 < j)
    (inside : ∀ j ∈ X, j ∈ U ∧ j-1 ∈ U) :
    2*X.length ≤ U.length + (overlaps X).length := by
  obtain ⟨distinct,eq⟩ := positionIdentity X nd pos
  have cap := cardLE distinct (B := U) (by
    intro j hj
    rcases List.mem_append.mp hj with direct | pred
    · exact (inside j (mem_select.mp direct).1).1
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp pred
      exact (inside k hk).2)
  omega

/-- Doubling the number of extras in the last a positions of a free path.
The end misses itself and its immediate predecessor by orientation. -/
theorem freeWindow (X : List Nat) (nd : X.Nodup) (p a : Nat)
    (bounds : ∀ j ∈ X, 0 < j ∧ p < j+a ∧ j+2 ≤ p) :
    2*X.length ≤ min p a - 1 + (overlaps X).length := by
  let width := min p a
  let U := List.range' (p-width) (width-1)
  have win (v : Nat) (lo : p-width ≤ v) (hi : v+2 ≤ p) : v ∈ U := by
    apply List.mem_range'.mpr
    refine ⟨v-(p-width),?_,?_⟩
    · dsimp [width] at *; omega
    · simp only [Nat.one_mul]; omega
  have count := pred_count X U nd (fun j hj => (bounds j hj).1) (by
    intro j hj
    obtain ⟨pos,lo,hi⟩ := bounds j hj
    exact ⟨win _ (by dsimp [width]; omega) hi,
      win _ (by dsimp [width]; omega) (by omega)⟩)
  simpa [U,width] using count

/-- On the pinned path the last position can be hit. A suffix of width b
then costs at most b+1 positions including the predecessors. -/
theorem pinnedWindow (X : List Nat) (nd : X.Nodup) (p b : Nat)
    (bounds : ∀ j ∈ X, 0 < j ∧ p < j+b ∧ j ≤ p) :
    2*X.length ≤ min p b + 1 + (overlaps X).length := by
  let width := min p b
  let U := List.range' (p-width) (width+1)
  have win (v : Nat) (lo : p-width ≤ v) (hi : v ≤ p) : v ∈ U := by
    refine List.mem_range'.mpr ⟨v-(p-width),?_,?_⟩
    · dsimp [width] at *; omega
    · simp only [Nat.one_mul]; omega
  have count := pred_count X U nd (fun j hj => (bounds j hj).1) (by
    intro j hj
    obtain ⟨pos,lo,hi⟩ := bounds j hj
    exact ⟨win _ (by dsimp [width]; omega) hi,
      win _ (by dsimp [width]; omega) (by omega)⟩)
  simpa [U,width] using count

/-- A protected prefix forces an actual pair of consecutive extra heads
with its earlier position strictly before k. Counts may include other
Z vertices off the path; z is an upper bound on the combined positions. -/
theorem earlyOverlap (X : List Nat) (nd : X.Nodup) (p a k z : Nat)
    (bounds : ∀ j ∈ X, 0 < j ∧ p < j+a ∧ j+2 ≤ p)
    (lower : a+z+1 ≤ 2*X.length+k)
    (available : (select (overlaps X) (fun j => k ≤ j)).length + (k-1) ≤ z)
    (wide : 0 < a) :
    ∃ j ∈ X, j < k ∧ j+1 ∈ X := by
  classical
  apply Classical.byContradiction
  intro no
  have after : select (overlaps X) (fun j => k ≤ j) = overlaps X := by
    apply List.filter_eq_self.mpr
    intro j marked
    obtain ⟨jx,next⟩ := mem_select.mp marked
    have h : k ≤ j := Nat.le_of_not_gt (fun lt => no ⟨j,jx,lt,next⟩)
    simp [h]
  rw [after] at available
  have bound := freeWindow X nd p a bounds
  omega

end Thomasse.AllDegrees
