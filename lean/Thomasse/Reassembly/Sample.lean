import Thomasse.Reassembly.Grid
import Thomasse.Reassembly.Offsets

/-!
# Reassembly, part 4: from a sample with routes to a longer cycle

A `Sample` assigns to each of `m` labels a cut vertex of `C`, its successor on `C`,
and an exterior route (empty for an unmarked vertex); routes of different labels are
disjoint.  A tuple of labels is a *column* (`IsColumn`) if consecutive entries are
joined by their routes, cyclically, and at least one route is nonempty: this is a
closed walk of the auxiliary digraph that meets a mark.

`OrderedSample` is the geometric input: for every tuple whose windows of length `s`
are pairwise disjoint (`Spaced`) and every increasing list of `j` offsets below `s`,
the original cycle decomposes into the `j²` cuts and the gaps between them, in the
order recorded by a `Layout`.  It holds for samples indexed in their cyclic order on
`C`, but this is NOT proved here; it is an explicit hypothesis.

`denseReconstruction` combines `manyOffsets`, the layout and `gridCycle`.
-/
namespace Thomasse
universe u
variable {V : Type u} (E : V → V → Prop)

/-- The `i`-th entry of a tuple (default `0`). -/
def entry (x : List Nat) (i : Nat) := x[i]?.getD 0

theorem entryMem {x : List Nat} {i : Nat} (h : i < x.length) : entry x i ∈ x := by
  unfold entry
  rw [List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem entryShift {x : List Nat} {i : Nat} (h : i < x.length) (m t : Nat) :
    entry (shiftTuple m t x) i = (entry x i + t)%m := by
  simp [entry,shiftTuple,List.getElem?_map,List.getElem?_eq_getElem h]

/-- An ordered decomposition of the original cycle at a `j × j` array of cuts: the
gap after each cut leads to the next cut along the cycle.  No detours occur here. -/
structure Layout (C : List V) (j : Nat) (cut succ : Nat → Nat → V) where
  order : RowOrder j
  gap : Nat → Nat → List V
  interval : ∀ i < j, ∀ t < j, Walk E (succ i t) (gap i t)
    (cut (order.original i t).1 (order.original i t).2)
  core : ∀ i < j, ∀ t < j, (cut i t :: gap i t) ⊆ C
  clean : ∀ i < j, ∀ t < j, (cut i t :: gap i t).Nodup
  apart : ∀ i < j, ∀ t < j, ∀ a < j, ∀ b < j, ∀ v ∈ cut i t :: gap i t,
    v ∈ cut a b :: gap a b → i = a ∧ t = b
  cover : ∀ v ∈ C, ∃ i < j, ∃ t < j, v ∈ cut i t :: gap i t

/-- A sample: for each label below `m`, a cut vertex, its successor on the cycle,
and a fixed exterior route (possibly empty).  Routes of different labels are
disjoint. -/
structure Sample (T C : List V) (m : Nat) where
  cut : Nat → V
  succ : Nat → V
  route : Nat → List V
  outside : ∀ a < m, Outside T C (route a)
  simple : ∀ a < m, (route a).Nodup
  apart : ∀ a < m, ∀ b < m, ∀ v ∈ route a, v ∈ route b → a = b

/-- A column: a `j`-tuple of labels whose consecutive entries are joined by their
routes, cyclically, with at least one nonempty route.  This is a closed walk of
length `j` in the auxiliary digraph that meets a mark. -/
def IsColumn {T C : List V} {m : Nat} (p : Sample (V := V) T C m) (j : Nat) (x : List Nat) :=
  (∀ i < j, Walk E (p.cut (entry x i)) (p.cut (entry x i) :: p.route (entry x i))
    (p.succ (entry x (inc j i)))) ∧ ∃ i < j, p.route (entry x i) ≠ []

/-- The windows of `s` consecutive labels starting at the entries of a tuple are
pairwise disjoint in the cyclic order.  This is expressed without a distance. -/
def Spaced (m j s : Nat) (x : List Nat) :=
  ∀ i < j, ∀ a < j, ∀ t < s, ∀ b < s,
    (entry x i + t)%m = (entry x a + b)%m → i = a ∧ t = b

/-- The label in row `i` and column `t` of the array obtained from a tuple and a
list of offsets. -/
def label (m : Nat) (x offsets : List Nat) (i t : Nat) :=
  (entry x i + entry offsets t)%m

/-- Spacing is invariant under translation. -/
theorem shiftBackSpacing {x : List Nat} {m j s u : Nat} (hx : x.length = j)
    (sp : Spaced m j s (shiftTuple m u x)) : Spaced m j s x := by
  intro i hi a ha t ht b hb eq
  apply sp i hi a ha t ht b hb
  rw [entryShift (by omega),entryShift (by omega),Nat.mod_add_mod,Nat.mod_add_mod,
    Nat.add_right_comm (entry x i) u t,Nat.add_right_comm (entry x a) u b,
    ← Nat.mod_add_mod,← Nat.mod_add_mod (entry x a + b),eq]

theorem orderedEntry {L : List Nat} (ord : L.Pairwise (· < ·))
    {a b : Nat} (ha : a < L.length) (hb : b < L.length)
    (e : entry L a = entry L b) : a = b := by
  simp [entry,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb] at e
  have q := List.pairwise_iff_getElem.mp ord
  by_cases h : a < b
  · exact False.elim ((Nat.ne_of_lt (q a b ha hb h)) e)
  by_cases k : b < a
  · exact False.elim ((Nat.ne_of_lt (q b a hb ha k)) e.symm)
  omega

/-- The geometric input on the sample.  For every spaced tuple and every increasing
list of `j` offsets below `s`, the original cycle has a layout at the resulting
array of cuts.  This concerns only the decomposition of `C`; no routes occur. -/
def OrderedSample {T C : List V} {m : Nat} (p : Sample T C m) (j s : Nat) :=
  ∀ x, ValidTuple m j x → Spaced m j s x →
  ∀ L : List Nat, L.length = j → L.Pairwise (· < ·) → (∀ t ∈ L, t < s) →
    Nonempty (Layout E C j (fun i t => p.cut (label m x L i t))
      (fun i t => p.succ (label m x L i t)))

/-- Reconstruction from a dense set of good tuples.  If the good tuples (valid,
spaced columns) satisfy the density condition of `manyOffsets`, an ordered sample
yields a cycle longer than `C`: choose a tuple with `j` good translates, lay out the
cycle at the resulting array, route every cut and apply `gridCycle`. -/
theorem denseReconstruction {T C : List V} {m j s : Nat} (p : Sample T C m)
    (nd : C.Nodup) (sub : C ⊆ T) (ord : OrderedSample E p j s)
    (X G : List (List Nat)) (allX : ∀ x, x ∈ X ↔ ValidTuple m j x)
    (good : ∀ x ∈ G, ValidTuple m j x ∧ Spaced m j s x ∧ IsColumn E p j x)
    (ng : G.Nodup) (pos : 0 < j) (sm : s ≤ m)
    (dense : X.length * (j-1) < s * G.length) :
    ∃ B, Cycle E B ∧ B ⊆ T ∧ C.length < B.length := by
  obtain ⟨x,hx,L,len,sorted,hits⟩ := manyOffsets m j s X G
    (fun x => (allX x).mpr) (fun x h => (good x h).1) ng sm dense
  have valid := (allX x).mp hx
  have xlen := valid.1
  have atT (t) (ht : t < j) := hits _ (entryMem (x := L) (i := t) (by omega))
  have spaced := shiftBackSpacing xlen (good _ (atT 0 pos).2).2.1
  obtain ⟨lay⟩ := ord x valid spaced L len sorted (fun t ht => (hits t ht).1)
  have mp : 0 < m := by have := (atT 0 pos).1; omega
  let f := label m x L
  have bound (i t) : f i t < m := Nat.mod_lt _ mp
  have col (t) (ht : t < j) := (good _ (atT t ht).2).2.2
  suffices h : Nonempty (Routing E T C j) by
    obtain ⟨r⟩ := h
    obtain ⟨g⟩ := r.makeGrid sub
    exact gridCycle E nd g
  refine ⟨⟨lay.order,fun i t => p.cut (f i t),fun i t => p.succ (f i t),
    lay.gap,fun i t => p.route (f i t),lay.interval,?_,lay.core,lay.clean,lay.apart,
    lay.cover,fun i _ t _ => p.outside _ (bound i t),fun i _ t _ => p.simple _ (bound i t),?_,?_⟩⟩
  · intro i hi t ht
    have jump := (col t ht).1 i hi
    have lt : inc j i < j := Nat.mod_lt _ pos
    rw [entryShift (by omega),entryShift (by omega)] at jump
    exact jump
  · intro i hi t ht a ha b hb v h k
    have eq := p.apart _ (bound i t) _ (bound a b) v h k
    obtain ⟨r,u⟩ := spaced i hi a ha _ (atT t ht).1 _ (atT b hb).1 eq
    exact ⟨r,orderedEntry sorted (by omega) (by omega) u⟩
  · obtain ⟨i,hi,h⟩ := (col 0 pos).2
    rw [entryShift (by omega)] at h
    exact ⟨i,hi,0,pos,h⟩

end Thomasse
