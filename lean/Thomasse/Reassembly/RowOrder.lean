import Std

/-!
# Reassembly, part 1: the permutation of cuts

The reassembly step selects a `j × j` array of cut vertices on the cycle `C`: row
`i` lies in the `i`-th of `j` disjoint intervals of `C`, and the columns appear in
the same order inside every interval.  Row labels follow the auxiliary closed walk,
so a replacement path leads from row `i` to row `i + 1` in the same column.

After a replacement path the cycle is followed to the next cut: this advances the
column by one, and after the last column it moves to the first column of the row
that comes next along `C`.  `RowOrder` records the cyclic order of the rows along
`C`.  The lemmas `returns`, `unique`, `visits` and `step` show that the resulting
next-cut map is a single cycle through all `j²` cuts: its `n`-th iterate from the
start is the cut in row `row n` and column `n % j`.
-/
namespace Thomasse

/-- Translation by `t` is injective on residues below `j`. -/
theorem translateCancel {j a b t : Nat} (ha : a < j) (hb : b < j)
    (ht : t < j) (eq : (a+t)%j = (b+t)%j) : a = b := by
  have undo (v : Nat) (hv : v < j) : ((v+t)%j + (j-t))%j = v := by
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le (by omega),
      Nat.add_mod_right, Nat.mod_eq_of_lt hv]
  exact (undo a ha).symm.trans ((congrArg (fun n => (n+(j-t))%j) eq).trans (undo b hb))

/-- Translation by `t` is surjective on residues below `j`. -/
theorem translateOnto {j r t : Nat} (hr : r < j) (ht : t < j) :
    ∃ a, a < j ∧ (a+t)%j = r := by
  refine ⟨(r+(j-t))%j,Nat.mod_lt _ (by omega),?_⟩
  rw [Nat.mod_add_mod,Nat.add_assoc,Nat.sub_add_cancel (by omega),
    Nat.add_mod_right,Nat.mod_eq_of_lt hr]

/-- The cyclic order of the `j` rows along the original cycle.  `ord k` is the row
met in position `k`, and `afterRow` sends a row to the next row along the cycle.
Row labels themselves follow the auxiliary walk, so a jump adds one to the label. -/
structure RowOrder (j : Nat) where
  pos : 0 < j
  ord : Nat → Nat
  afterRow : Nat → Nat
  small : ∀ k, k < j → ord k < j
  inj : ∀ a b, a < j → b < j → ord a = ord b → a = b
  onto : ∀ a, a < j → ∃ k, k < j ∧ ord k = a
  follow : ∀ k, k < j → afterRow (ord k) = ord (k+1)
  wrap : ord j = ord 0

namespace RowOrder
variable {j : Nat} (p : RowOrder j)

/-- The row of the `n`-th cut on the tour. -/
def row (n : Nat) := (p.ord (n/j) + n%j)%j

/-- The next cut on the tour: take the replacement path to row `i + 1`, then follow
the cycle to the next column, or to the first column of the following row. -/
def next (i t : Nat) :=
  if t+1 < j then ((i+1)%j,t+1) else (p.afterRow ((i+1)%j),0)

/-- After `j²` steps the tour is back at its start. -/
theorem returns : (p.row (j*j), (j*j)%j) = (p.row 0,0%j) := by
  simp [row,Nat.mul_div_cancel_left _ p.pos,Nat.mul_mod_right,p.wrap]

/-- The first `j²` cuts on the tour are pairwise distinct. -/
theorem unique {n m : Nat} (hn : n < j*j) (hm : m < j*j)
    (a : p.row n = p.row m) (b : n%j = m%j) : n = m := by
  have u := (Nat.div_lt_iff_lt_mul p.pos).mpr hn
  have v := (Nat.div_lt_iff_lt_mul p.pos).mpr hm
  unfold row at a
  rw [b] at a
  have e := p.inj _ _ u v (translateCancel (p.small _ u) (p.small _ v)
    (Nat.mod_lt _ p.pos) a)
  have h := Nat.div_add_mod n j
  rw [e,b,Nat.div_add_mod] at h
  exact h.symm

/-- Every cut of the array is visited within the first `j²` steps. -/
theorem visits {i t : Nat} (hi : i < j) (ht : t < j) :
    ∃ n, n < j*j ∧ p.row n = i ∧ n%j = t := by
  obtain ⟨a,ha,eq⟩ := translateOnto hi ht
  obtain ⟨k,hk,h⟩ := p.onto a ha
  have div : (t+j*k)/j = k := by rw [Nat.add_mul_div_left _ _ p.pos,Nat.div_eq_of_lt ht, Nat.zero_add]
  have md : (t+j*k)%j = t := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]
  exact ⟨t+j*k,(Nat.div_lt_iff_lt_mul p.pos).mp (by rw [div]; exact hk),by unfold row; rw [div,md,h,eq],md⟩

/-- One step of the next-cut map advances the tour by one. -/
theorem step (n : Nat) (hn : n < j*j) :
    p.next (p.row n) (n%j) = (p.row (n+1),(n+1)%j) := by
  have u := (Nat.div_lt_iff_lt_mul p.pos).mpr hn
  have a := Nat.div_add_mod n j
  have b := Nat.mod_lt n p.pos
  have repr : n+1 = (n%j+1)+j*(n/j) := by omega
  unfold next row
  rw [Nat.mod_add_mod,Nat.add_assoc]
  split
  · rename_i h
    have div : (n+1)/j = n/j := by
      rw [repr,Nat.add_mul_div_left _ _ p.pos,Nat.div_eq_of_lt h,Nat.zero_add]
    have md : (n+1)%j = n%j+1 := by rw [repr,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    rw [div,md]
  · rename_i h
    have e : n%j+1 = j := by omega
    have f : n+1 = j*(n/j+1) := by rw [Nat.mul_succ]; omega
    rw [e,Nat.add_mod_right,Nat.mod_eq_of_lt (p.small _ u),p.follow _ u,f,
      Nat.mul_div_cancel_left _ p.pos,Nat.mul_mod_right,Nat.add_zero]
    have sm : p.ord (n/j+1) < j := by
      by_cases last : n/j+1 = j
      · rw [last,p.wrap]; exact p.small _ p.pos
      exact p.small _ (by omega)
    simp only [Nat.add_zero,Nat.mod_eq_of_lt sm]
end RowOrder

/-- The next cut along the ORIGINAL cycle, before any rewiring: the next column in
the same row, or the first column of the following row. -/
def RowOrder.original {j : Nat} (p : RowOrder j) (i t : Nat) :=
  if t+1 < j then (i,t+1) else (p.afterRow i,0)

/-- The successor of a row label along the auxiliary walk. -/
def inc (j i : Nat) := (i+1)%j

theorem incOnto {j : Nat} (pos : j > 0) (a : Nat) (ha : a < j) :
    ∃ i < j, inc j i = a := by
  by_cases h : j = 1
  · subst j; exact ⟨0,by omega,by unfold inc; omega⟩
  exact translateOnto ha (by omega : 1 < j)

theorem incInj {j a b : Nat} (ha : a < j) (hb : b < j)
    (eq : inc j a = inc j b) : a = b := by
  by_cases h : j = 1
  · omega
  exact translateCancel ha hb (by omega : 1 < j) eq

end Thomasse
