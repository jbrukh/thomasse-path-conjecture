import Thomasse.AllDegrees.Main

namespace Thomasse.AllDegrees.GraphStatement

/-- Count the outgoing neighbours by summing individual zero-one entries. -/
def rowSum {α : Type} (row : α → Bool) : List α → Nat
  | [] => 0
  | v :: vs => (if row v then 1 else 0) + rowSum row vs

theorem count_eq {α : Type} (row : α → Bool) (vs : List α) :
    rowSum row vs = (vs.filter row).length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    cases h : row v <;> simp [rowSum, h, ih, Nat.add_comm]

/-- Ordinary labelled finite graphs expressed without project-specific predicates.
The hypotheses list loops and pairs of opposite arcs separately. -/
theorem statement {n d : Nat} (hn : n > 0) (hd : d > 0)
    (arc : Fin n → Fin n → Bool)
    (loopless : ∀ x, arc x x = false)
    (noOpposites : ∀ x y, x ≠ y → ¬ (arc x y = true ∧ arc y x = true))
    (degree : ∀ x, d ≤ rowSum (arc x) (List.finRange n)) :
    ∃ p : Fin (2*d+1) → Fin n,
      (∀ i j, p i = p j → i = j) ∧
      ∀ i : Fin (2*d), arc (p i.castSucc) (p i.succ) = true := by
  apply Thomasse.AllDegrees.finitePath hn hd arc
  · intro x y edge
    by_cases e : x = y
    · subst y
      exact loopless x
    · cases h : arc y x
      · rfl
      · exact False.elim (noOpposites x y e ⟨edge, h⟩)
  · intro x
    simpa [count_eq] using degree x

/-- A five-vertex cyclic tournament and two extra vertices, each pointing
only to 0 and 1. It has missing pairs, zero minimum indegree and several
strong components. -/
def asymmetric (x y : Fin 7) : Bool :=
  if x.val < 5 then
    decide (y.val < 5 ∧ (y.val = (x.val+1)%5 ∨ y.val = (x.val+2)%5))
  else decide (y.val < 2)

example : ∀ x, asymmetric x x = false := by decide
example : ∀ x y, x ≠ y → ¬ (asymmetric x y = true ∧ asymmetric y x = true) := by decide
example : ∀ x, rowSum (asymmetric x) (List.finRange 7) = 2 := by decide
example : ∀ x : Fin 7, asymmetric x 5 = false := by decide
example : asymmetric 5 6 = false ∧ asymmetric 6 5 = false := by decide

theorem concrete : ∃ p : Fin 5 → Fin 7, (∀ i j, p i = p j → i = j) ∧
    ∀ i : Fin 4, asymmetric (p i.castSucc) (p i.succ) = true := by
  exact statement (n := 7) (d := 2) (by decide) (by decide) asymmetric
    (by decide) (by decide) (by decide)

end Thomasse.AllDegrees.GraphStatement
