import Thomasse.Basic

namespace Thomasse
universe u
variable {V : Type u} (E : V → V → Prop)

/-- A set of return arcs on an oriented path closes a cycle with
at least two more vertices than the number of heads. -/
theorem closePathOriented (ori : Oriented E) {x y : V} {L A : List V} (w : Walk E x L y)
    (nd : (L ++ [y]).Nodup) (ne : A ≠ []) (na : A.Nodup)
    (heads : ∀ z ∈ A, z ∈ L ∧ E y z) :
    ∃ C, Cycle E C ∧ C ⊆ L ++ [y] ∧ A.length + 2 ≤ C.length := by
  induction w with
  | stop =>
    obtain ⟨a,B,rfl⟩ := List.exists_cons_of_ne_nil ne
    exact False.elim (List.not_mem_nil (heads a (by simp)).1)
  | @step x z L y edge tail ih =>
    by_cases back : E y x
    · have path : Walk E x (x :: L) y := .step edge tail
      obtain ⟨M,v,eq⟩ := snoc (x :: L) (by simp)
      rw [eq] at path
      obtain ⟨_,_,last⟩ := splitWalk E (A := M) path
      have enters : E v y := by cases last with | step arc rest => cases rest; exact arc
      have extra : v ∉ A := fun hv => ori v y enters (heads v hv).2
      have size := cardLE (List.nodup_cons.mpr ⟨extra, na⟩) (B := x :: L) (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · simp [eq]
        · exact (heads a ha).1)
      exact ⟨_, ⟨nd, by simp, x, join E (.step edge tail) (.step back (.stop x))⟩,
        fun _ h => h, by simp at size ⊢; omega⟩
    · have remain : ∀ a ∈ A, a ∈ L ∧ E y a := by
        intro a ha
        obtain ⟨inside, arc⟩ := heads a ha
        rcases List.mem_cons.mp inside with rfl | h
        · exact False.elim (back arc)
        · exact ⟨h, arc⟩
      obtain ⟨C,cy,sub,size⟩ := ih (List.nodup_cons.mp nd).2 remain
      exact ⟨C,cy,fun _ h => List.mem_cons_of_mem x (sub h),size⟩

/-- The path `P` contains all of `D`, and whenever a
vertex of `P` lies outside `D`, the whole of `D` precedes it. -/
def Initial (D P : List V) : Prop :=
  D ⊆ P ∧ ∀ A B z, P = A ++ z :: B → z ∉ D → D ⊆ A

theorem initialSelf {D P : List V} (a : P ⊆ D) (b : D ⊆ P) : Initial D P :=
  ⟨b,fun A B z e h => False.elim (h (a (by rw [e]; simp)))⟩

theorem initialPush {D P : List V} (i : Initial D P) (v : V) : Initial D (P ++ [v]) := by
  refine ⟨fun _ h => List.mem_append.mpr (.inl (i.1 h)),?_⟩
  intro A B z eq nz
  cases B with
  | nil =>
    have : P = A := List.append_inj_left eq (by have := congrArg List.length eq; simp at this; omega)
    exact this ▸ i.1
  | cons b B =>
    obtain ⟨M,t,h⟩ := snoc (b :: B) (by simp)
    rw [h,← List.cons_append,← List.append_assoc] at eq
    exact i.2 A M z (List.append_inj_left eq (by have := congrArg List.length eq; simp at this ⊢; omega)) nz

end Thomasse
