import Thomasse.Counting

/-! Endpoints on a fixed support. The family can restrict the legal configurations,
the free ends and the roots. Successors outside the support are blank. -/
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
variable (F : EndFamily V C) (ref : C)

def Agrees (c : C) (R : V → Prop) : Prop :=
  ∀ x, ¬ R x → F.next c x = F.next ref x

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

namespace EndFamily
variable (F : EndFamily V C) (ref : C) (allowed : C → Prop)

/-- A switch changes only the assignments of the old and new free ends.
All nonroots retain a unique predecessor, so the head transferred from
the new end to the old end is determined. -/
inductive Reach : C → Prop where
  | start : Reach ref
  | step {p q : C} : Reach p → allowed q →
      (∀ x, x ≠ F.freeEnd q → x ≠ F.freeEnd p → F.next q x = F.next p x) → Reach q

def Ends (x : V) := ∃ p, F.Reach ref allowed p ∧ F.freeEnd p = x

theorem permitted (ok : allowed ref) {p : C} (reach : F.Reach ref allowed p) : allowed p := by
  cases reach with
  | start => exact ok
  | step _ legal _ => exact legal

theorem unchanged {p : C} (reach : F.Reach ref allowed p) :
    F.Agrees ref p (F.Ends ref allowed) := by
  induction reach with
  | start => exact fun _ _ => rfl
  | @step p q h g eq ih =>
    intro x nx
    exact (eq x (fun e => nx ⟨q,.step h g eq,e.symm⟩) (fun e => nx ⟨p,h,e.symm⟩)).trans (ih x nx)

/-- The heads with changeable predecessors are exactly the images of
reachable free ends under any reachable configuration's assignments. -/
theorem pairing (blank : ∀ c, F.next c (F.freeEnd c) = none)
    {p : C} (reach : F.Reach ref allowed p) {x y : V} (used : F.next p x = some y) :
    F.Ends ref allowed x ↔ ∃ q, F.Reach ref allowed q ∧ F.next q x ≠ some y := by
  constructor
  · rintro ⟨q,h,rfl⟩
    exact ⟨q,h,by rw [blank]; simp⟩
  · rintro ⟨q,h,change⟩
    exact Classical.byContradiction fun outside =>
      change (((F.unchanged ref allowed h) x outside).trans
        (((F.unchanged ref allowed reach) x outside).symm.trans used))

/-- Each root is counted once in B and the current free end has no image. -/
theorem headCount {W : List V} (nd : W.Nodup) (roots : List V)
    (endW : ∀ c, F.freeEnd c ∈ W) (blank : ∀ c, F.next c (F.freeEnd c) = none) :
    (select W (fun y => F.InImage ref (F.Ends ref allowed) y ∨ y ∈ roots)).length + 1 ≤
    (select W (F.Ends ref allowed)).length + roots.length := by
  classical
  let R := F.Ends ref allowed
  let Q := F.InImage ref R
  let covered := select W R
  have member : F.freeEnd ref ∈ covered := mem_select.mpr ⟨endW ref,ref,.start,rfl⟩
  let usable := covered.erase (F.freeEnd ref)
  have inc : select W (fun y => Q y ∨ y ∈ roots) ⊆ usable.filterMap (F.next ref) ++ roots := by
    intro y hy
    rcases (mem_select.mp hy).2 with ⟨x,h,assigned⟩|root
    · have xw : x ∈ W := by obtain ⟨q,_,rfl⟩ := h; exact endW q
      have ne : x ≠ F.freeEnd ref := by intro e; rw [e,blank] at assigned; contradiction
      exact List.mem_append_left _ (List.mem_filterMap.mpr
        ⟨x,(List.mem_erase_of_ne ne).mpr (mem_select.mpr ⟨xw,h⟩),assigned⟩)
    exact List.mem_append_right _ root
  have sz := cardLE (select_nodup nd _) inc
  rw [List.length_append] at sz
  have lim := List.length_filterMap_le (F.next ref) usable
  have len : usable.length = covered.length - 1 := List.length_erase_of_mem member
  have pos := List.length_pos_of_mem member
  change (select W (fun y => Q y ∨ y ∈ roots)).length + 1 ≤ covered.length + _
  omega


/-- In particular |Q|+1=|R| whenever every other reachable end has
an assigned arc in the initial configuration. -/
theorem pairSize {W : List V} (nd : W.Nodup)
    (endW : ∀ c, F.freeEnd c ∈ W) (blank : ∀ c, F.next c (F.freeEnd c) = none)
    (active : ∀ x ∈ W, F.Ends ref allowed x → x ≠ F.freeEnd ref →
      ∃ y ∈ W, F.next ref x = some y) :
    (select W (F.InImage ref (F.Ends ref allowed))).length + 1 =
      (select W (F.Ends ref allowed)).length := by
  classical
  let R := F.Ends ref allowed
  let Q := F.InImage ref R
  have le : (select W Q).length + 1 ≤ (select W R).length := by
    simpa [Q,R] using F.headCount ref allowed nd [] endW blank
  apply Nat.le_antisymm le
  have member : F.freeEnd ref ∈ select W R := mem_select.mpr ⟨endW ref,ref,.start,rfl⟩
  let L := (select W R).erase (F.freeEnd ref)
  let f := fun x => (F.next ref x).getD x
  have info (x) (hx : x ∈ L) : f x ∈ select W Q ∧ F.next ref x = some (f x) := by
    obtain ⟨xw,rx⟩ := mem_select.mp (List.mem_of_mem_erase hx)
    have ne : x ≠ F.freeEnd ref := fun e => (select_nodup nd R).not_mem_erase (e ▸ hx)
    obtain ⟨y,yw,arc⟩ := active x xw rx ne
    have eq : f x = y := by simp [f,arc]
    rw [eq]
    exact ⟨mem_select.mpr ⟨yw,x,rx,arc⟩,arc⟩
  have simple : (L.map f).Nodup := by
    have n : L.Nodup := (select_nodup nd R).erase _
    apply List.pairwise_map.mpr (n.imp_of_mem ?_)
    intro x y hx hy ne eq
    exact ne (F.unique ref x y (f y) (eq ▸ (info x hx).2) (info y hy).2)
  have limit := cardLE simple (B := select W Q) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact (info x hx).1)
  rw [List.length_map,show L.length = _ from List.length_erase_of_mem member] at limit
  change (select W R).length ≤ (select W Q).length + 1
  omega

end EndFamily
end Thomasse.AllDegrees
