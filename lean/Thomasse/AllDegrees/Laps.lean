import Thomasse.AllDegrees.Surplus
import Thomasse.AllDegrees.Intervals

namespace Thomasse.AllDegrees
universe u
variable {V : Type u}

/-- Positions of marks on successive laps, beginning one full lap away
from zero so that every interval can extend to its left. -/
def lapPosition (n : Nat) (marks : List Nat) (i : Nat) :=
  n*(i/marks.length) + n + cyc marks 0 i

theorem lapPosition_period {n : Nat} {marks : List Nat} (nonempty : 0 < marks.length) (i : Nat) :
    lapPosition n marks (i+marks.length) = lapPosition n marks i + n := by
  simp only [lapPosition,Nat.add_div_right _ nonempty,cyc_add_length,Nat.mul_add,Nat.mul_one]
  omega

theorem lapPosition_ordered {n : Nat} {marks : List Nat} (nonempty : 0 < marks.length)
    (sorted : marks.Pairwise (· < ·)) (below : ∀ x ∈ marks, x < n) {i j : Nat} (ij : i < j) :
    lapPosition n marks i < lapPosition n marks j := by
  let s := marks.length
  have im := Nat.div_add_mod i s
  have jm := Nat.div_add_mod j s
  have il := Nat.mod_lt i nonempty
  have jl := Nat.mod_lt j nonempty
  change i%s < s at il
  change j%s < s at jl
  have ile : i/s ≤ j/s := by
    apply Nat.le_of_not_gt
    intro reverse
    have h := Nat.mul_le_mul_left s (show j/s+1 ≤ i/s by omega)
    rw [Nat.mul_add_one] at h
    omega
  by_cases quot : i/s = j/s
  · have diff : i%s < j%s := by rw [quot] at im; omega
    have less := List.pairwise_iff_getElem.mp sorted (i%s) (j%s) il jl diff
    have eq₁ : cyc marks 0 i = marks[i%s] := by simp [cyc,s,List.getElem?_eq_getElem il]
    have eq₂ : cyc marks 0 j = marks[j%s] := by simp [cyc,s,List.getElem?_eq_getElem jl]
    change n*(i/s)+n+cyc marks 0 i < n*(j/s)+n+cyc marks 0 j
    rw [quot,eq₁,eq₂]
    omega
  · have step := Nat.mul_le_mul_left n (show i/s + 1 ≤ j/s by omega)
    simp only [Nat.mul_add,Nat.mul_one] at step
    have small := below _ (cyc_mem nonempty i (x0 := 0))
    change n*(i/s)+n+cyc marks 0 i < n*(j/s)+n+cyc marks 0 j
    omega

theorem cyclicAtLap {C : List V} (x₀ : V) (marks : List Nat) (i : Nat) :
    cyc C x₀ (lapPosition C.length marks i) = cyc C x₀ (cyc marks 0 i) := by
  unfold lapPosition cyc
  simp [Nat.add_mod,Nat.mul_mod]

theorem cyclicNextAtLap {C : List V} (x₀ : V) (marks : List Nat) (i : Nat) :
    cyc C x₀ (lapPosition C.length marks i + 1) = cyc C x₀ (cyc marks 0 i+1) := by
  rw [show lapPosition C.length marks i + 1 =
    ((cyc marks 0 i+1) + C.length) + C.length*(i/marks.length) by unfold lapPosition; omega]
  unfold cyc
  rw [Nat.add_mul_mod_self_left,Nat.add_mod_right]

/-- Alternative potential proof of the interval bound, indexed by physical marks. The coverage
hypothesis bounds a run of consecutive marked ends by distinct missing
arcs of the first one. Separation bounds the heads of the next mark by
the increase in the cumulative count. -/
theorem markLapBound (s n t D : Nat) (L E B heads misses : Nat → Nat)
    (positive : 0 < s) (surplus : 2 ≤ D)
    (ep : ∀ i, E (i+s) = E i + n) (lp : ∀ i, L (i+s) = L i + n)
    (width : ∀ i, L i ≤ E i ∧ E i < L i + n)
    (period : ∀ i, B (i+s) = B i+t)
    (pointwise : ∀ i, D + misses i ≤ heads i)
    (covered : ∀ i k, k ≤ s → (∀ j, j < k → L (i+j) ≤ E i) → k ≤ misses i+1)
    (separated : ∀ i j, E i < L j → heads j + B i ≤ B j) :
    s + D ≤ t + 1 := by
  have existsK (i : Nat) : ∃ k, E i < L (i+k) ∧ ∀ j, E i < L (i+j) → k ≤ j :=
    leastValue ⟨s,by rw [lp]; exact (width i).2⟩
  let k := fun i => Classical.choose (existsK i)
  have spec (i) := Classical.choose_spec (existsK i)
  have first (i) : E i < L (i+k i) ∧ ∀ j, E i < L (i+j) → k i ≤ j := spec i
  have limits (i) : 0 < k i ∧ k i ≤ s := by
    refine ⟨?_,(first i).2 s (by rw [lp]; exact (width i).2)⟩
    by_cases z : k i = 0
    · have bad := (first i).1; rw [z,Nat.add_zero] at bad; have w := (width i).1; omega
    · omega
  have translated (i j) : E (i+s) < L (i+s+j) ↔ E i < L (i+j) := by
    rw [show i+s+j=i+j+s by omega,lp,ep]; omega
  have same (i) : k (i+s) = k i := Nat.le_antisymm
    ((first (i+s)).2 _ ((translated i _).mpr (first i).1))
    ((first i).2 _ ((translated i _).mp (first (i+s)).1))
  let f := fun i => i+k i
  have result := lapBound s (t : Int) D (fun i => (B i : Int)) (fun i => (heads i : Int))
    (fun i => (misses i : Int)+1) f positive (by omega) (fun i => by dsimp only; rw [period]; omega)
    (fun i => by unfold f; rw [same]; omega) (fun i => by have h := limits i; dsimp [f]; omega)
    (fun i => by
      have bound := covered i (k i) (limits i).2 (fun j hj => Nat.le_of_not_gt (fun e => by have := (first i).2 j e; omega))
      dsimp [f]; omega)
    (fun i => by have h := separated i (f i) (first i).1; dsimp only; omega)
    (fun i => by have h := pointwise i; dsimp only; omega)
  omega

end Thomasse.AllDegrees
