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

/-- The lower bounds used for one and two starts, including the extra unit
when there are mobile tails in Q. l need only be a lower bound on blanks. -/
theorem orientationRows {W : List V} (nd : W.Nodup) (ori : Oriented E)
    (R Q : V → Prop) (d l : Nat)
    (deg : ∀ w ∈ W, R w → d ≤ (select W (E w)).length)
    (blanks : (select W Q).length + l ≤ (select W R).length) :
    let I := select W (fun x => R x ∧ Q x)
    let Z := select W (fun x => ¬ R x ∧ ¬ Q x)
    let p := fun w => (select W (fun y => E w y ∧ ¬ Q y)).length
    (I = [] → ∀ w ∈ W, R w → 2*d + Z.length + l ≤ 2*p w + W.length) ∧
    (I ≠ [] → ∃ w ∈ I, 2*d + Z.length + l + 1 ≤ 2*p w + W.length) := by
  dsimp only
  obtain ⟨base,improved⟩ := extraHeadBound ori W nd R Q d deg
  have sizes := select_union_size (W := W) R Q
  dsimp only at sizes
  constructor
  · intro empty w hw hr
    rw [empty,List.length_nil] at sizes
    have := base w hw hr
    dsimp only at this
    omega
  · intro nonempty
    obtain ⟨w,hw,win⟩ := improved nonempty
    refine ⟨w,hw,?_⟩
    dsimp only at win
    omega

/-- At least one mobile tail is blank in every one-path reference system. -/
theorem oneBlank {W : List V} (nd : W.Nodup) {root : V} {a : Nat}
    (ref : OnSupport E W root a) (R : V → Prop) (endR : R ref.val.path.last) :
    (select W ((legalEnds E W root a).InImage ref R)).length + 1 ≤
      (select W R).length := by
  let F := legalEnds E W root a
  have count := F.countEnds ref ref (R := R) (fun _ _ => rfl) W nd (by
    intro x y arc
    have e := ref.val.next_iff.mp arc
    have tail := ref.val.edgeTails.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(x,y),e,rfl⟩))
    exact ⟨(ref.property.2.1 _).mp tail,((F.image ref y).mp ⟨x,arc⟩).1⟩)
  have endW : ref.val.path.last ∈ W := (ref.property.2.1 _).mp (ref.val.path_subset (by simp [Path.vertices]))
  have endIn : ref.val.path.last ∈ select (select W R) (fun x => F.next ref x = none) :=
    mem_select.mpr ⟨mem_select.mpr ⟨endW,endR⟩,ref.val.endBlank⟩
  have pos := List.length_pos_of_mem endIn
  change (select W (F.InImage ref R)).length + 1 ≤ (select W R).length
  omega

end Thomasse.AllDegrees
