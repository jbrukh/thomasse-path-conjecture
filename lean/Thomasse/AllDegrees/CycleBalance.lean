import Thomasse.AllDegrees.MarkedCycle

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

private theorem sameBoundary {C : List V} {x₀ : V} {A : V → Prop} {s t : Nat}
    (eq : s = t+C.length) (b : HitBoundary C x₀ A E t) (c : HitBoundary C x₀ A E s)
    (big : C.length ≤ t) : c.left = b.left+C.length := by
  subst s
  exact b.period c big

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
  let amount := (select C (fun v => v ∈ r.entries)).length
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
  let B := fun i => cumulative C x₀ (fun v => v ∈ r.entries) (right i)
  let heads := fun i => (r.targets (z (right i))).length
  let misses := fun i => (r.misses (z (right i))).length
  have balance := markLapBound M.length C.length amount r.surplus left right B heads misses spos positive
    period (fun i => sameBoundary (period i) (boundary i) (boundary (i+M.length)) (big i))
    (fun i => ⟨(boundary i).width,by
      have lo := (boundary i).proper
      change right i+1-C.length < left i at lo
      omega⟩)
    (fun i => by dsimp only [B]; rw [period]; exact cumulative_add cy.1 npos x₀ _ _)
    (fun i => r.rowSurplus hc (cycleAssigned cy x₀ (right i)) (marked i) ori deg positive cap)
  rw [← size]
  apply balance
  · intro i k ks all
    let offsets := List.range' 1 (k-1)
    let successor := fun j => z (right (i+j)+1)
    have simple : (offsets.map successor).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (List.pairwise_lt_range' (s := 1) (n := k-1))
      intro j l hj hl jl eq
      have bj := List.mem_range'_1.mp hj
      have bl := List.mem_range'_1.mp hl
      have strict := ordered (i := i+j) (j := i+l) (by omega)
      have first := ordered (i := i) (j := i+j) (by omega)
      have last := ordered (i := i+l) (j := i+M.length) (by omega)
      rw [period] at last
      change cyc C x₀ (right (i+j)+1) = cyc C x₀ (right (i+l)+1) at eq
      have := cyc_inj cy.1 npos (by omega : right (i+j)+1 ≤ right (i+l)+1) (by omega) eq
      omega
    have contained : offsets.map successor ⊆ r.misses (z (right i)) := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      have bj := List.mem_range'_1.mp hj
      have exit := marked (i+j)
      let b := boundary (i+j)
      have cut := r.intervalRestrictions ori deg a3 cap hc x₀
        (b := right (i+j)+1-C.length) (l := left (i+j)) (t := right (i+j))
        (by have h := big (i+j); omega) b.proper b.width b.entry exit b.edge
      exact mem_select.mpr ⟨(mem_select.mp exit).1,fun ent => r.entriesMissExits ori deg a3 cap _ ent exit,
        cut.2 (right i) (all j (by omega)) (ordered (by omega)) (marked i)⟩
    have count := cardLE simple contained
    change (offsets.map successor).length ≤ misses i at count
    simp only [offsets,List.length_map,List.length_range'] at count
    omega
  · intro i j separate
    have width : left j ≤ right j := (boundary j).width
    apply betweenCounts x₀ _ (by omega : right i ≤ right j) _ (select_nodup (select_nodup r.s.p.simple _) _)
    intro x hx
    obtain ⟨xa,hit⟩ := mem_select.mp hx
    have xc := r.headsOnCycle ori deg a3 cap hc (cycleAssigned cy x₀ (right j)) (marked j) xa hit
    obtain ⟨k,lo,hi,eq⟩ := cyc_surj (x0 := x₀) npos xc (right j+1-C.length)
    have large := big j
    have first := (boundary j).earliest k lo (by omega) (eq ▸ xa) (eq ▸ hit)
    change left j ≤ k at first
    exact ⟨xa,k,by omega,by omega,eq⟩

end ReturnData
end Thomasse.AllDegrees
