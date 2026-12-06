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
  classical
  let covered := select W R
  have endW : ref.val.path.last ∈ W := (ref.property.2.1 _).mp (ref.val.path_subset (by simp [Path.vertices]))
  have member : ref.val.path.last ∈ covered := mem_select.mpr ⟨endW,endR⟩
  let usable := covered.erase ref.val.path.last
  have inc : select W ((legalEnds E W root a).InImage ref R) ⊆ usable.filterMap ref.val.next := by
    intro y hy
    obtain ⟨v,mob,assigned⟩ := (mem_select.mp hy).2
    have edge := ref.val.next_iff.mp assigned
    have source := ref.val.edgeTails.mem_iff.mp (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨(v,y),edge,rfl⟩))
    have vm : v ∈ covered := mem_select.mpr ⟨(ref.property.2.1 _).mp source,mob⟩
    have ne : v ≠ ref.val.path.last := by
      intro ve
      change ref.val.next v = some y at assigned
      rw [ve,ref.val.endBlank] at assigned
      contradiction
    exact List.mem_filterMap.mpr ⟨v,(List.mem_erase_of_ne ne).mpr vm,assigned⟩
  have sz := cardLE (select_nodup nd _) inc
  have lim := List.length_filterMap_le ref.val.next usable
  have len : usable.length = covered.length - 1 := List.length_erase_of_mem member
  have pos := List.length_pos_of_mem member
  change _ + 1 ≤ covered.length
  omega

end Thomasse.AllDegrees
