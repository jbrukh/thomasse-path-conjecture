import Thomasse.AllDegrees.GreedyIntervals

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

namespace ReturnData
variable {T : List V} {d a : Nat} (r : ReturnData E T d a)

/-- On each cycle with a marked endpoint, the entry count pays for all
of its marks and all but one unit of the common surplus. -/
theorem cycleBalance (ori : Oriented E) (deg : MinOut E T d) (a3 : 3 ≤ a)
    (positive : 2 ≤ r.surplus)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    {C : List V} (hc : C ∈ r.chosen.spares)
    (active : 0 < (select C (fun v => v ∈ r.exits)).length) :
    (select C (fun v => v ∈ r.exits)).length + r.surplus ≤
    (select C (fun v => v ∈ r.entries)).length + 1 := by
  classical
  let x₀ := r.chosen.path.last
  let z := cyc C x₀
  let M := markIndices C x₀ (fun v => v ∈ r.exits)
  let right := lapPosition C.length M
  have cy := r.chosen.cycles C hc
  have npos := List.length_pos_iff.mpr cy.2.1
  have size : M.length = (select C (fun v => v ∈ r.exits)).length :=
    markIndices_size cy.1 npos x₀ _
  have spos : 0 < M.length := size ▸ active
  have sorted : M.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have small (k) (km : k ∈ M) := List.mem_range.mp (mem_select.mp km).1
  have ordered {i j : Nat} (h : i < j) : right i < right j := lapPosition_ordered spos sorted small h
  have period (i) : right (i+M.length) = right i+C.length := lapPosition_period spos i
  have big (i) : C.length ≤ right i := by dsimp [right,lapPosition]; omega
  have marked (i) : z (right i+1) ∈ r.exits := by
    change cyc C x₀ (lapPosition C.length M i+1) ∈ _
    rw [cyclicNextAtLap]
    exact (mem_select.mp (cyc_mem (C := M) (x0 := 0) spos i)).2
  let boundary := fun i => Classical.choice (r.boundaryAt ori deg a3 positive cap hc x₀ (big i) (marked i))
  let left := fun i => (boundary i).left
  rw [← size]
  apply countCycleIntervals cy.1 npos x₀ (fun v => v ∈ r.entries) M spos sorted small left positive
  · intro i
    have shift {t u : Nat} (eq : u = t+C.length) (b : HitBoundary C x₀ (fun v => v ∈ r.entries) E t)
        (c : HitBoundary C x₀ (fun v => v ∈ r.entries) E u) (room : C.length ≤ t) : c.left = b.left+C.length := by
      subst u
      exact b.period c room
    exact shift (period i) (boundary i) (boundary (i+M.length)) (big i)
  · intro i _
    change left i ≤ right i ∧ right i+1 < left i+C.length
    have proper := (boundary i).proper
    have room := big i
    change right i+1-C.length < left i at proper
    exact ⟨(boundary i).width,by omega⟩
  intro i _
  -- Every covering interval except the one at i supplies a distinct missing arc.
  let others := select (List.range' (i+1) (M.length-1)) (fun j => left j ≤ right i)
  have numCover : (coveringMarks M.length left right i).length = others.length+1 := by
    have step : M.length = (M.length-1)+1 := by omega
    unfold coveringMarks
    rw [step,List.range'_succ]
    have own : left i ≤ right i := (boundary i).width
    simp [select,others,own]
  have otherBounds (j) (mem : j ∈ others) : i < j ∧ j < i+M.length ∧ left j ≤ right i := by
    obtain ⟨hj,cover⟩ := mem_select.mp mem
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hj
    exact ⟨by omega,by omega,cover⟩
  let successor := fun j => z (right j+1)
  have otherSorted : others.Pairwise (· < ·) := (List.pairwise_lt_range' (s := i+1) (n := M.length-1)).filter _
  have distinct : (others.map successor).Nodup := List.pairwise_map.mpr (otherSorted.imp_of_mem (by
    intro j l hj hl jl eq
    have first := ordered (otherBounds j hj).1
    have last := ordered (otherBounds l hl).2.1
    rw [period] at last
    have strict := ordered jl
    change cyc C x₀ (right j+1) = cyc C x₀ (right l+1) at eq
    have := cyc_inj cy.1 npos (by omega : right j+1 ≤ right l+1) (by omega) eq
    omega))
  have missing := cardLE distinct (B := r.misses (z (right i))) (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    obtain ⟨afterI,_,cover⟩ := otherBounds j hj
    let b := boundary j
    have cut := r.intervalRestrictions ori deg a3 cap hc x₀
      (b := right j+1-C.length) (l := left j) (t := right j)
      (by have h := big j; omega) b.proper b.width b.entry (marked j) b.edge
    exact mem_select.mpr ⟨(mem_select.mp (marked j)).1,fun ent => r.entriesMissExits ori deg a3 cap _ ent (marked j),
      cut.2 (right i) cover (ordered afterI) (marked i)⟩)
  -- Every entry hit by the current end lies in its longest interval.
  have hits := cardLE (select_nodup (select_nodup r.s.p.simple _) (E (z (right i))))
    (B := select (seg C x₀ (left i) (right i+1)) (fun v => v ∈ r.entries)) (by
      intro x hx
      obtain ⟨xa,edge⟩ := mem_select.mp hx
      have xc := r.headsOnCycle ori deg a3 cap hc (cycleAssigned cy x₀ (right i)) (marked i) xa edge
      obtain ⟨k,lo,hi,eq⟩ := cyc_surj (x0 := x₀) npos xc (right i+1-C.length)
      have room := big i
      have first := (boundary i).earliest k lo (by omega) (eq ▸ xa) (eq ▸ edge)
      exact mem_select.mpr ⟨mem_seg.mpr ⟨k,first,by omega,eq⟩,xa⟩)
  change (r.targets (z (right i))).length ≤ _ at hits
  have row := r.rowSurplus hc (cycleAssigned cy x₀ (right i)) (marked i) ori deg positive cap
  change r.surplus + (r.misses (z (right i))).length ≤ (r.targets (z (right i))).length at row
  simp only [List.length_map] at missing
  change (coveringMarks M.length left right i).length + (r.surplus-1) ≤
    (select (seg C x₀ (left i) (right i+1)) (fun v => v ∈ r.entries)).length
  rw [numCover]
  omega

end ReturnData
end Thomasse.AllDegrees
