import Thomasse.AllDegrees.Prefix

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- The critical threshold together with the bounds from the reserved cycles. -/
theorem criticalThreshold {T : List V} {d : Nat} (pos : 0 < d) (ori : Oriented E)
    (deg : MinOut E T d) (strong : Strong E T) (ceiling : ¬ Long E T (2*d)) :
    ∃ a, 3 ≤ a ∧ a+2 ≤ d ∧
      (∃ p : Packing E, p.support ⊆ T ∧ 2*d < p.support.length ∧ p.GirthAtLeast a) ∧
      ∀ p : Packing E, p.support ⊆ T → p.GirthAtLeast (a+1) → p.support.length ≤ 2*d := by
  obtain ⟨a,large,cap⟩ := selectThreshold ori deg ceiling
  obtain ⟨s⟩ := reserveCycles large cap
  obtain ⟨_,_,_,_,lo,hi⟩ := s.referenceBounds pos ori deg strong ceiling
  exact ⟨a,lo,hi,large,cap⟩

/-- Exact all-orders path theorem for each positive degree at most four. -/
theorem throughFour (ori : Oriented E) {T : List V} {d : Nat}
    (pos : 0 < d) (small : d ≤ 4) (deg : MinOut E T d) : Long E T (2*d) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨S,sub,strong,ds⟩ := sink E deg
  have ceiling : ¬ Long E S (2*d) := fun path => no (mono E sub (Nat.le_refl _) path)
  obtain ⟨a,lo,hi,_⟩ := criticalThreshold pos ori ds strong ceiling
  omega

end Thomasse.AllDegrees
