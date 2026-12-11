import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Equiv.Fintype
import Thomasse.AllDegrees.Main

/-!
# Thomassé's directed path conjecture, stated with Mathlib's `Digraph`

A thin bridge from `Thomasse.AllDegrees.finitePath` (stated with a Boolean
adjacency matrix on `Fin n`) to Mathlib's vocabulary: a `Digraph` on an
arbitrary nonempty `Fintype`, orientation as asymmetry of `G.Adj`, and
out-degree as the `Finset.card` of the out-neighbourhood.
-/

open Finset

namespace ThomasseMathlib

/-- Length of a filtered `List.finRange` equals the card of the filtered `univ`. -/
theorem finRange_filter_length {n : ℕ} (f : Fin n → Bool) :
    ((List.finRange n).filter f).length = (univ.filter (fun i => f i = true)).card := by
  rw [Finset.card_def, Finset.filter_val, Fin.univ_def]
  simp [Multiset.filter_coe]

/-- **Thomassé's directed path conjecture** (Oberwolfach 2005), Mathlib form.
In a finite nonempty oriented digraph in which every vertex has at least
`d ≥ 1` out-neighbours, there are `2d+1` distinct vertices `p 0, …, p (2d)`
with an arc `p i → p (i+1)` for every `i < 2d`: a directed path with `2d` arcs. -/
theorem thomasse {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (oriented : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    {d : ℕ} (hd : 0 < d)
    (outdeg : ∀ v, d ≤ (univ.filter (G.Adj v)).card) :
    ∃ p : Fin (2 * d + 1) → V, Function.Injective p ∧
      ∀ i : Fin (2 * d), G.Adj (p i.castSucc) (p i.succ) := by
  classical
  set n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let arc : Fin n → Fin n → Bool := fun i j => decide (G.Adj (e.symm i) (e.symm j))
  have hn : 0 < n := Fintype.card_pos
  have orient : ∀ x y, arc x y = true → arc y x = false := by
    intro x y h
    simp only [arc, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    exact oriented _ _ h
  have deg : ∀ x, d ≤ ((List.finRange n).filter (arc x)).length := by
    intro x
    rw [finRange_filter_length]
    refine le_trans (outdeg (e.symm x)) (le_of_eq ?_)
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      simpa [arc] using hv
    · intro a _ b _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      simpa [arc] using hj
  obtain ⟨p, inj, step⟩ := Thomasse.AllDegrees.finitePath hn hd arc orient deg
  refine ⟨fun i => e.symm (p i), ?_, ?_⟩
  · intro i j h
    exact inj i j (e.symm.injective h)
  · intro i
    simpa [arc] using step i

end ThomasseMathlib

#print axioms ThomasseMathlib.thomasse
