import Thomasse.AllDegrees.Endpoints
import Thomasse.PathExtension

/-! A path and disjoint directed cycles are represented by a permutation of
their support. The arc from the end back to the start is virtual. It is the
only permutation edge that need not belong to the graph. -/
namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop} {W T : List V}

structure System (E : V → V → Prop) (W : List V) where
  succ : V → V
  inj : ∀ {x y}, succ x = succ y → x = y
  onto : ∀ y, ∃ x, succ x = y
  outside : ∀ x, x ∉ W → succ x = x
  last : V
  last_mem : last ∈ W
  arc : ∀ x ∈ W, x ≠ last → E x (succ x)

namespace System
variable (c : System E W)

def start : V := c.succ c.last

theorem succ_mem {x : V} (hx : x ∈ W) : c.succ x ∈ W := by
  apply Classical.byContradiction
  intro no
  have eq := c.inj (c.outside (c.succ x) no)
  exact no (eq.symm ▸ hx)

theorem pre_mem {x y : V} (hy : y ∈ W) (eq : c.succ x = y) : x ∈ W := by
  apply Classical.byContradiction
  intro no
  exact no ((c.outside x no ▸ eq : x = y) ▸ hy)

theorem start_mem : c.start ∈ W := c.succ_mem c.last_mem

def singleton (E : V → V → Prop) (x : V) : System E [x] where
  succ := id
  inj := id
  onto y := ⟨y,rfl⟩
  outside _ _ := rfl
  last := x
  last_mem := by simp
  arc y hy hn := False.elim (hn (by simpa using hy))

noncomputable def next (x : V) : Option V := by
  classical exact if x ∈ W ∧ x ≠ c.last then some (c.succ x) else none

theorem next_some {x y : V} :
    c.next x = some y ↔ x ∈ W ∧ x ≠ c.last ∧ c.succ x = y := by
  classical by_cases h : x ∈ W ∧ x ≠ c.last <;> simp_all [next, and_assoc]

/-- The permutation switch interchanges the successors of two tails. -/
private noncomputable def exchange (a b x : V) : V := by
  classical exact if x = a then b else if x = b then a else x

@[simp] private theorem exchange_left (a b : V) : exchange a b a = b := by
  classical simp [exchange]
@[simp] private theorem exchange_right (a b : V) : exchange a b b = a := by
  classical by_cases e : a = b <;> simp_all [exchange]
private theorem exchange_fixed {a b x : V} (xa : x ≠ a) (xb : x ≠ b) :
    exchange a b x = x := by classical simp [exchange,xa,xb]
private theorem exchange_twice (a b x : V) : exchange a b (exchange a b x) = x := by
  by_cases p : x = a
  · subst x; simp
  by_cases q : x = b
  · subst x; simp
  simp [exchange_fixed p q]

private theorem switched_inj (a b : V) {x y : V}
    (e : c.succ (exchange a b x) = c.succ (exchange a b y)) : x = y := by
  have h := congrArg (exchange a b) (c.inj e)
  simpa only [exchange_twice] using h

private theorem switched_onto (a b y : V) : ∃ x, c.succ (exchange a b x) = y := by
  obtain ⟨t, ht⟩ := c.onto y
  exact ⟨exchange a b t, by simpa only [exchange_twice] using ht⟩

/-- An arc to a nonroot head replaces its old incoming arc and releases
its predecessor. Which path or cycle contains the head is immaterial here. -/
noncomputable def switch (v : V) (hv : v ∈ W) (hit : E c.last (c.succ v)) : System E W where
  succ x := c.succ (exchange c.last v x)
  inj := c.switched_inj _ _
  onto := c.switched_onto _ _
  outside x hx := by
    have a : x ≠ c.last := fun e => hx (e ▸ c.last_mem)
    have b : x ≠ v := fun e => hx (e ▸ hv)
    rw [exchange_fixed a b, c.outside x hx]
  last := v
  last_mem := hv
  arc x hx xv := by
    by_cases e : x = c.last
    · subst x; simpa using hit
    · simpa [exchange_fixed e xv] using c.arc x hx e

@[simp] theorem switch_start {v : V} (hv : v ∈ W) (hit : E c.last (c.succ v)) :
    (c.switch v hv hit).start = c.start := by simp [switch,start]

theorem switch_fixed {v x : V} (hv : v ∈ W) (hit : E c.last (c.succ v))
    (xw : x ≠ c.last) (xv : x ≠ v) : (c.switch v hv hit).next x = c.next x := by
  classical simp [next,switch,xw,xv,exchange_fixed xw xv]

/-- Extend the path by a fresh vertex. -/
noncomputable def extendBy (z : V) (fresh : z ∉ W) (hit : E c.last z) : System E (z :: W) where
  succ x := c.succ (exchange c.last z x)
  inj := c.switched_inj _ _
  onto := c.switched_onto _ _
  outside x hx := by
    have no : x ∉ W := fun hx' => hx (List.mem_cons_of_mem _ hx')
    have a : x ≠ c.last := fun e => no (e ▸ c.last_mem)
    have b : x ≠ z := fun e => hx (by simp [e])
    rw [exchange_fixed a b, c.outside x no]
  last := z
  last_mem := by simp
  arc x hx xz := by
    have hw : x ∈ W := (List.mem_cons.mp hx).resolve_left xz
    by_cases e : x = c.last
    · subst x; simpa [c.outside z fresh] using hit
    · simpa [exchange_fixed e xz] using c.arc x hw e

/-- If the virtual arc is real, breaking at any prescribed vertex exposes it. -/
def openAt (back : E c.last c.start) (v : V) (hv : v ∈ W) : System E W where
  succ := c.succ
  inj := c.inj
  onto := c.onto
  outside := c.outside
  last := v
  last_mem := hv
  arc x hx _ := by
    by_cases eq : x = c.last
    · exact eq ▸ back
    · exact c.arc x hx eq

/-- The fixed-start family used for unconstrained systems. -/
noncomputable def fixedStart (E : V → V → Prop) (W : List V) (s : V) :
    EndFamily V {c : System E W // c.start = s} where
  next c := c.val.next
  freeEnd c := c.val.last
  nonroot y := y ∈ W ∧ y ≠ s
  image c y := by
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨xw, xe, e⟩ := c.val.next_some.mp hx
      refine ⟨e ▸ c.val.succ_mem xw, fun ys => xe (c.val.inj ?_)⟩
      exact e.trans (ys.trans c.property.symm)
    · rintro ⟨yw, ys⟩
      obtain ⟨x, eq⟩ := c.val.onto y
      refine ⟨x, c.val.next_some.mpr ⟨c.val.pre_mem yw eq, ?_, eq⟩⟩
      rintro rfl
      exact ys (eq.symm.trans c.property)
  unique c _ _ _ h h' := c.val.inj ((c.val.next_some.mp h).2.2.trans
    (c.val.next_some.mp h').2.2.symm)

end System

/-- Take a maximum support among all one-path systems in a finite graph. -/
theorem maximumSystem {T : List V} (E : V → V → Prop) (hne : T ≠ []) :
    ∃ W, W.Nodup ∧ W ⊆ T ∧ Nonempty (System E W) ∧
      ∀ X, X.Nodup → X ⊆ T → System E X → X.length ≤ W.length := by
  obtain ⟨x, t, eq⟩ := List.exists_cons_of_ne_nil hne
  have m : x ∈ T := by simp [eq]
  let P := fun n => ∃ W : List V, W.Nodup ∧ W ⊆ T ∧ Nonempty (System E W) ∧ W.length = n
  obtain ⟨k, ⟨W,nd,sub,sys,size⟩, best⟩ := maximum P T.length
    ⟨1, List.length_pos_of_mem m, [x], by simp, by simpa using m, ⟨System.singleton E x⟩, rfl⟩
  exact ⟨W,nd,sub,sys,fun X nx sx cx => size ▸ best _ (cardLE nx sx) ⟨X,nx,sx,⟨cx⟩,rfl⟩⟩

/-- On any maximum support, all ends of every system (with any root) have
their full minimum outdegree on that support. -/
theorem confinedOnMaximum {W T : List V} {d : Nat} (deg : MinOut E T d)
    (nd : W.Nodup) (sub : W ⊆ T)
    (maximal : ∀ X, X.Nodup → X ⊆ T → System E X → X.length ≤ W.length)
    (c : System E W) : d ≤ (select W (E c.last)).length := by
  obtain ⟨L, nl, dl, heads⟩ := deg.2 c.last (sub c.last_mem)
  refine Nat.le_trans dl (cardLE nl ?_)
  intro y hy
  obtain ⟨yt, edge⟩ := heads y hy
  refine mem_select.mpr ⟨?_,edge⟩
  apply Classical.byContradiction
  intro no
  have bound := maximal (y :: W) (List.nodup_cons.mpr ⟨no,nd⟩)
    (List.cons_subset.mpr ⟨yt,sub⟩) (c.extendBy y no edge)
  simp only [List.length_cons] at bound
  omega

end Thomasse.AllDegrees
