import Thomasse.Counting

/-!
# Reassembly, part 3: a tuple with many good translates

Tuples of sample labels are lists of naturals below `m`.  `manyOffsets` is the
finite, quantitative form of the averaging argument: if the set `G` of good
`j`-tuples is dense enough, some tuple has `j` translates by offsets below `s` that
are all good.
-/
namespace Thomasse

/-- Translate every entry of a tuple by `t` modulo `m`. -/
def shiftTuple (m t : Nat) (x : List Nat) := x.map (fun a => (a+t)%m)

/-- A `j`-tuple of labels below `m`. -/
def ValidTuple (m j : Nat) (x : List Nat) := x.length = j ∧ ∀ a ∈ x, a < m

/-- Translating back and forth returns the original tuple. -/
theorem undoShift {m j t : Nat} {x : List Nat} (v : ValidTuple m j x) (ht : t < m) :
    shiftTuple m t (shiftTuple m (m-t) x) = x := by
  unfold shiftTuple
  rw [List.map_map]
  have h : ∀ a ∈ x, ((a+(m-t))%m+t)%m = a := by
    intro a ha
    rw [Nat.mod_add_mod,Nat.add_assoc,Nat.sub_add_cancel (by omega),
      Nat.add_mod_right,Nat.mod_eq_of_lt (v.2 a ha)]
  exact List.map_congr_left h |>.trans (List.map_id _)

/-- Averaging over a common offset.  Let `X` contain all `j`-tuples of labels below
`m` and let `G` be a duplicate-free list of good tuples.  If
`|X|·(j - 1) < s·|G|`, then some tuple has `j` distinct offsets below `s` whose
translates are all good.  Each translate of a uniform tuple is uniform, so on
average a tuple has more than `j - 1` good offsets. -/
theorem manyOffsets (m j s : Nat) (X G : List (List Nat))
    (full : ∀ x, ValidTuple m j x → x ∈ X)
    (good : ∀ x ∈ G, ValidTuple m j x) (ng : G.Nodup)
    (sm : s ≤ m) (dense : X.length * (j-1) < s * G.length) :
    ∃ x ∈ X, ∃ offsets : List Nat, offsets.length = j ∧
      offsets.Pairwise (· < ·) ∧ ∀ t ∈ offsets, t < s ∧ shiftTuple m t x ∈ G := by
  let test := fun x t => decide (shiftTuple m t x ∈ G)
  let f := fun x t => if test x t then 1 else 0
  have col (t) (ht : t ∈ List.range s) :
      G.length ≤ total (fun x => f x t) X := by
    have tm : t < m := Nat.lt_of_lt_of_le (List.mem_range.mp ht) sm
    change G.length ≤ total (fun x => if test x t then 1 else 0) X
    rw [indicatorTotal (fun x => test x t)]
    let inv := shiftTuple m (m-t)
    have nd : (G.map inv).Nodup := by
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ ng
      intro a b ha hb ne eq
      exact ne ((undoShift (good a ha) tm).symm.trans
        ((congrArg (shiftTuple m t) eq).trans (undoShift (good b hb) tm)))
    have sub : G.map inv ⊆ X.filter (fun x => test x t) := by
      intro y hy
      obtain ⟨x,hx,e⟩ := List.mem_map.mp hy
      subst y
      apply List.mem_filter.mpr
      constructor
      · apply full
        refine ⟨by simp [inv,shiftTuple,(good x hx).1],?_⟩
        intro b hb
        obtain ⟨a,_,eq⟩ := List.mem_map.mp hb
        exact eq ▸ Nat.mod_lt _ (by omega)
      · simp [test,inv,undoShift (good x hx) tm,hx]
    simpa using cardLE nd sub
  have lower := totalLE _ (List.range s) _ col
  rw [List.length_range,← swapTypes f X (List.range s)] at lower
  have existsRow : ∃ x ∈ X, j ≤ total (f x) (List.range s) := by
    apply Classical.byContradiction
    intro no
    have up : ∀ Y : List (List Nat), Y ⊆ X →
        total (fun x => total (f x) (List.range s)) Y ≤ Y.length * (j-1) := by
      intro Y
      induction Y with
      | nil => simp [total]
      | cons x Y ih =>
        intro sub
        have a := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
        have b : ¬ j ≤ total (f x) (List.range s) := fun h => no ⟨x,sub (by simp),h⟩
        simp only [total,List.length_cons,Nat.succ_mul]; omega
    have := up X (fun _ h => h)
    omega
  obtain ⟨x,hx,h⟩ := existsRow
  unfold f at h
  rw [indicatorTotal] at h
  refine ⟨x,hx,((List.range s).filter (test x)).take j,by rw [List.length_take,Nat.min_eq_left h],
    (List.pairwise_lt_range.filter _).take,?_⟩
  intro t ht
  obtain ⟨l,a⟩ := List.mem_filter.mp (List.mem_of_mem_take ht)
  exact ⟨List.mem_range.mp l,of_decide_eq_true a⟩

end Thomasse
