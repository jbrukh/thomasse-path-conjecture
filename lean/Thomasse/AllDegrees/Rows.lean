import Thomasse.AllDegrees.ExtraHeads

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem select_union_size {W : List V} (R Q : V → Prop) :
    let r := (select W R).length
    let q := (select W Q).length
    let i := (select W (fun x => R x ∧ Q x)).length
    let z := (select W (fun x => ¬ R x ∧ ¬ Q x)).length
    W.length + i = r + q + z := by
  let card (P : V → Prop) := (select W P).length
  have split (P Q : V → Prop) : card (fun x => P x ∧ Q x) +
      card (fun x => P x ∧ ¬ Q x) = card P := by
    classical
    have f (S : V → Prop) : select (select W P) S = select W (fun x => P x ∧ S x) := by
      simp [select,List.filter_filter,Bool.and_comm]
    simpa only [f,card] using select_split (select W P) Q
  have s₁ := split R Q
  have s₂ := split (fun x => ¬ Q x) R
  have t := select_split W Q
  have eq : (fun x => ¬ Q x ∧ R x) = (fun x => R x ∧ ¬ Q x) :=
    funext fun _ => propext And.comm
  have eq' : (fun x => ¬ Q x ∧ ¬ R x) = (fun x => ¬ R x ∧ ¬ Q x) :=
    funext fun _ => propext And.comm
  rw [eq,eq'] at s₂
  dsimp only [card] at s₁ s₂
  dsimp only
  omega

end Thomasse.AllDegrees
