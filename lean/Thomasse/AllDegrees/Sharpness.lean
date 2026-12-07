import Thomasse.AllDegrees.Main

namespace Thomasse.AllDegrees

/-- The cyclic tournament on the residues 0 through 2d, pointing
clockwise through the next d residues. -/
def cyclicArc (d x y : Nat) : Prop :=
  (x < y ∧ y ≤ x+d) ∨ (y < x ∧ y+(2*d+1) ≤ x+d)

private def clockwise (d x j : Nat) :=
  if x+j < 2*d+1 then x+j else x+j-(2*d+1)

theorem cyclicOriented (d : Nat) : Oriented (cyclicArc d) := by
  intro x y
  simp only [cyclicArc]
  omega

theorem cyclicTournament {d x y : Nat} (ne : x ≠ y) :
    cyclicArc d x y ∨ cyclicArc d y x := by
  unfold cyclicArc
  omega

/-- Each vertex has exactly d distinct outneighbors in the tournament. -/
theorem cyclicRow {d x : Nat} (xv : x < 2*d+1) :
    ∃ row : List Nat, row.Nodup ∧ row.length = d ∧
      ∀ y, y ∈ row ↔ y < 2*d+1 ∧ cyclicArc d x y := by
  let row := (List.range' 1 d).map (clockwise d x)
  refine ⟨row,List.pairwise_map.mpr ?_,by simp [row],?_⟩
  · apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range' (s := 1) (n := d))
    intro j k hj hk lt eq
    have one := List.mem_range'_1.mp hj
    have two := List.mem_range'_1.mp hk
    unfold clockwise at eq
    split at eq <;> split at eq <;> omega
  · intro y
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
      have bounds := List.mem_range'_1.mp hj
      unfold cyclicArc clockwise
      split <;> omega
    · rintro ⟨yv,h⟩
      rcases h with forward|wrap
      · refine List.mem_map.mpr ⟨y-x,List.mem_range'_1.mpr (by omega),?_⟩
        unfold clockwise
        split <;> omega
      · refine List.mem_map.mpr ⟨y+(2*d+1)-x,List.mem_range'_1.mpr (by omega),?_⟩
        unfold clockwise
        split <;> omega

/-- The concrete spanning path in the sharpness example visits the residues
in order, starting at 0 and ending at 2d. -/
theorem cyclicSpanningPath {d : Nat} (positive : 0 < d) :
    Walk (cyclicArc d) 0 (List.range (2*d)) (2*d) ∧
    (List.range (2*d) ++ [2*d]) = List.range (2*d+1) ∧ (List.range (2*d+1)).Nodup := by
  have walk (i k : Nat) : Walk (cyclicArc d) i (List.range' i k) (i+k) := by
    induction k generalizing i with
    | zero => simpa using (Walk.stop i : Walk (cyclicArc d) i [] i)
    | succ k ih =>
      rw [List.range'_succ,show i+(k+1) = (i+1)+k by omega]
      exact .step (Or.inl ⟨by omega,by omega⟩) (ih (i+1))
  exact ⟨by simpa [List.range_eq_range'] using walk 0 (2*d),List.range_succ.symm,List.nodup_range⟩

/-- For every degree there is an oriented graph of that minimum
outdegree on which the conclusion cannot be increased by one arc. -/
theorem sharpness (d : Nat) : ∃ (E : Nat → Nat → Prop) (T : List Nat),
    Oriented E ∧ MinOut E T d ∧ ¬ Long E T (2*d+1) := by
  refine ⟨cyclicArc d,List.range (2*d+1),cyclicOriented d,⟨?_,?_⟩,?_⟩
  · intro empty
    have := congrArg List.length empty
    simp at this
  · intro x hx
    obtain ⟨row,simple,size,mem⟩ := cyclicRow (List.mem_range.mp hx)
    exact ⟨row,simple,by omega,fun y hy => ⟨List.mem_range.mpr ((mem y).mp hy).1,((mem y).mp hy).2⟩⟩
  · rintro ⟨x,L,y,_,simple,sub,len⟩
    have size := cardLE simple sub
    simp only [List.length_append,List.length_singleton,List.length_range] at size
    omega

end Thomasse.AllDegrees
