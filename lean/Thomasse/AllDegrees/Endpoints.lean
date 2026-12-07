import Thomasse.Counting

/-! Endpoints on a fixed support. The family can restrict the legal configurations,
the eligible free ends, and the roots. Successors outside the support are blank. -/
namespace Thomasse.AllDegrees

universe u v
variable {V : Type u} {C : Type v}

/-- All configurations in the family have the same set of nonblank images
(the nonroots) and each such image has a unique predecessor. -/
structure EndFamily (V : Type u) (C : Type v) where
  next : C → V → Option V
  freeEnd : C → V
  nonroot : V → Prop
  image : ∀ c y, (∃ x, next c x = some y) ↔ nonroot y
  unique : ∀ c x x' y, next c x = some y → next c x' = some y → x = x'

namespace EndFamily
variable (F : EndFamily V C) (ref : C) (eligible : V → Prop)

def Agrees (c : C) (R : V → Prop) : Prop :=
  ∀ x, ¬ R x → F.next c x = F.next ref x

def Qualifies (R : V → Prop) : Prop :=
  R (F.freeEnd ref) ∧ ∀ x, R x → eligible x ∧
    ∃ c, F.freeEnd c = x ∧ F.Agrees ref c R

/-- Union of all qualifying sets of tails. -/
def Mobile (x : V) : Prop := ∃ R, F.Qualifies ref eligible R ∧ R x

theorem mobileQualifies (initial : eligible (F.freeEnd ref)) :
    F.Qualifies ref eligible (F.Mobile ref eligible) := by
  constructor
  · refine ⟨(· = F.freeEnd ref), ⟨rfl, ?_⟩, rfl⟩
    rintro x rfl
    exact ⟨initial, ref, rfl, fun _ _ => rfl⟩
  · rintro x ⟨R, good, hx⟩
    obtain ⟨ex, c, h, equal⟩ := good.2 x hx
    exact ⟨ex, c, h, fun y hy => equal y (fun yr => hy ⟨R, good, yr⟩)⟩

/-- Changing assignments on mobile tails and the new free end suffices
to prove that this end was already mobile. -/
theorem release (initial : eligible (F.freeEnd ref)) {c : C}
    (can : eligible (F.freeEnd c))
    (fixed : ∀ y, ¬ F.Mobile ref eligible y → y ≠ F.freeEnd c →
      F.next c y = F.next ref y) : F.Mobile ref eligible (F.freeEnd c) := by
  let R := F.Mobile ref eligible
  have good := F.mobileQualifies ref eligible initial
  refine ⟨fun y => R y ∨ y = F.freeEnd c, ⟨Or.inl good.1, ?_⟩, Or.inr rfl⟩
  rintro y (hy | rfl)
  · obtain ⟨ey, w, h, fix⟩ := good.2 y hy
    exact ⟨ey, w, h, fun z hz => fix z (fun m => hz (Or.inl m))⟩
  · exact ⟨can, c, rfl, fun z hz => fixed z (fun m => hz (.inl m)) (fun e => hz (.inr e))⟩

def InImage (c : C) (R : V → Prop) (y : V) : Prop :=
  ∃ x, R x ∧ F.next c x = some y

/-- The set Q of nonblank images on R is invariant under a witness. -/
theorem imageInvariant {R : V → Prop} {c : C} (fixed : F.Agrees ref c R) (y : V) :
    F.InImage c R y ↔ F.InImage ref R y := by
  have subset {a b : C} (eq : ∀ x, ¬ R x → F.next a x = F.next b x) :
      F.InImage a R y → F.InImage b R y := by
    rintro ⟨x, hx, arc⟩
    obtain ⟨v, hv⟩ := (F.image b y).mpr ((F.image a y).mp ⟨x, arc⟩)
    refine ⟨v, ?_, hv⟩
    apply Classical.byContradiction
    intro no
    exact no ((F.unique a x v y arc ((eq v no).trans hv)) ▸ hx)
  exact ⟨subset fixed, subset fun x hx => (fixed x hx).symm⟩

/-- Consecutive extra heads in a witness give an actual vertex of Z. -/
theorem overlapOutside {R : V → Prop} {c : C} (fixed : F.Agrees ref c R)
    {x y : V} (extraX : ¬ F.InImage ref R x) (extraY : ¬ F.InImage ref R y)
    (arc : F.next c x = some y) : ¬ R x ∧ ¬ F.InImage ref R x :=
  ⟨fun hx => extraY ((F.imageInvariant ref fixed y).mp ⟨x, hx, arc⟩), extraX⟩

end EndFamily

/-- Restrict a finite vertex list by a (possibly noncomputable) predicate. -/
noncomputable def select (W : List V) (P : V → Prop) : List V := by
  classical exact W.filter (fun x => decide (P x))

@[simp] theorem mem_select {W : List V} {P : V → Prop} {x : V} :
    x ∈ select W P ↔ x ∈ W ∧ P x := by classical simp [select]

theorem select_nodup {W : List V} (nd : W.Nodup) (P : V → Prop) :
    (select W P).Nodup := by classical exact nd.filter _

theorem select_split (W : List V) (P : V → Prop) :
    (select W P).length + (select W (fun x => ¬ P x)).length = W.length := by
  classical simpa [select] using partitionSize (fun x => decide (P x)) W

/-- Lemma 2. In any agreeing configuration, the ends in R are exactly
the tails left over after counting the distinct images in Q. -/
theorem EndFamily.countEnds (F : EndFamily V C) (ref c : C) {R : V → Prop}
    (fixed : F.Agrees ref c R) (W : List V) (nd : W.Nodup)
    (inside : ∀ x y, F.next c x = some y → x ∈ W ∧ y ∈ W) :
    (select W (F.InImage ref R)).length +
      (select (select W R) (fun x => F.next c x = none)).length = (select W R).length := by
  classical
  let tails := select W R
  let heads := tails.filterMap (F.next c)
  have distinct : heads.Nodup := (select_nodup nd R).filterMap (F.next c) (by
    intro x z ne y xy y' zy eq
    subst y'
    exact ne (F.unique c x z y xy zy))
  have same (y) : y ∈ heads ↔ y ∈ select W (F.InImage ref R) := by
    constructor
    · intro h
      obtain ⟨x,hx,arc⟩ := List.mem_filterMap.mp h
      exact mem_select.mpr ⟨(inside x y arc).2,(F.imageInvariant ref fixed y).mp
        ⟨x,(mem_select.mp hx).2,arc⟩⟩
    · intro h
      obtain ⟨x,hx,arc⟩ := (F.imageInvariant ref fixed y).mpr (mem_select.mp h).2
      exact List.mem_filterMap.mpr ⟨x,mem_select.mpr ⟨(inside x y arc).1,hx⟩,arc⟩
  have count := Nat.le_antisymm (cardLE distinct (fun {y} h => (same y).mp h))
    (cardLE (select_nodup nd _) (fun {y} h => (same y).mpr h))
  rw [← count]
  change (tails.filterMap (F.next c)).length + (select tails (fun x => F.next c x = none)).length = tails.length
  induction tails with
  | nil => simp [select]
  | cons x xs ih => cases h : F.next c x <;> simp [select,h] at ih ⊢ <;> omega

/-- Every nonempty induced oriented graph has a vertex with internal
outdegree strictly below half its order. -/
theorem sparseRow {E : V → V → Prop} (ori : Oriented E) {I : List V}
    (nd : I.Nodup) (ne : I ≠ []) :
    ∃ w ∈ I, 2 * (select I (E w)).length < I.length := by
  apply Classical.byContradiction
  intro no
  let d := (I.length + 1) / 2
  have deg : MinOut E I d := by
    refine ⟨ne, ?_⟩
    intro w hw
    refine ⟨select I (E w), select_nodup nd _, ?_, fun _ hy => mem_select.mp hy⟩
    have bad : ¬ 2 * (select I (E w)).length < I.length := fun h => no ⟨w, hw, h⟩
    dsimp [d]; omega
  have impossible := orderBound E ori deg
  dsimp [d] at impossible
  omega

/-- Equation (1) in the form used in both applications. If the intersection
is empty every prescribed row works. Otherwise a row inside the intersection
has the strengthened lower bound. Counts are doubled to avoid division. -/
theorem extraHeadBound {E : V → V → Prop} (ori : Oriented E)
    (W : List V) (nd : W.Nodup) (R Q : V → Prop) (d : Nat)
    (deg : ∀ w ∈ W, R w → d ≤ (select W (E w)).length) :
    let I := select W (fun w => R w ∧ Q w)
    let q := (select W Q).length
    let p := fun w => (select W (fun y => E w y ∧ ¬ Q y)).length
    (∀ w ∈ W, R w → d ≤ p w + q) ∧
      (I ≠ [] → ∃ w ∈ I, 2*d + I.length + 1 ≤ 2*p w + 2*q) := by
  classical
  dsimp only
  let I := select W (fun w => R w ∧ Q w)
  let Qonly := select (select W Q) (fun x => ¬ R x)
  let extra := fun w => select W (fun y => E w y ∧ ¬ Q y)
  have rows (w : V) (hw : w ∈ W) (hr : R w) :
      d ≤ (extra w).length + (select W Q).length := by
    have bound := cardLE (select_nodup nd (E w)) (B := extra w ++ select W Q) (by
      intro y hy
      obtain ⟨yw, edge⟩ := mem_select.mp hy
      by_cases qy : Q y
      · exact List.mem_append_right _ (mem_select.mpr ⟨yw,qy⟩)
      · exact List.mem_append_left _ (mem_select.mpr ⟨yw,edge,qy⟩))
    simpa using Nat.le_trans (deg w hw hr) bound
  refine ⟨rows, ?_⟩
  intro ne
  obtain ⟨w, wi, low⟩ := sparseRow ori (I := I) (select_nodup nd _) ne
  have member := mem_select.mp wi
  have de := deg w member.1 member.2.1
  have partition : I.length + Qonly.length = (select W Q).length := by
    have same : select (select W Q) R = I := by
      simp [I, select, List.filter_filter, Bool.and_comm]
    simpa [Qonly, same] using select_split (select W Q) R
  have size := cardLE (select_nodup nd (E w))
    (B := extra w ++ Qonly ++ select I (E w)) (by
      intro y hy
      obtain ⟨yw, edge⟩ := mem_select.mp hy
      by_cases qy : Q y
      · by_cases ry : R y
        · exact List.mem_append_right _ (mem_select.mpr ⟨mem_select.mpr ⟨yw,ry,qy⟩, edge⟩)
        · exact List.mem_append_left _ (List.mem_append_right _
            (mem_select.mpr ⟨mem_select.mpr ⟨yw,qy⟩,ry⟩))
      · exact List.mem_append_left _ (List.mem_append_left _ (mem_select.mpr ⟨yw,edge,qy⟩)))
  simp only [List.length_append] at size
  refine ⟨w, wi, ?_⟩
  change 2*d + I.length + 1 ≤ 2*(extra w).length + 2*(select W Q).length
  omega

end Thomasse.AllDegrees
