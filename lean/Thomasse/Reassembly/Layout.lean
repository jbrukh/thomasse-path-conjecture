import Thomasse.Reassembly.Sample

/-!
# Cutting a simple cycle into an ordered array of intervals

In Lemma 9.2 the positions of the cuts can change independently in each row.
`layoutOfTiles` cuts the original cycle at these positions. The interval after
each cut may be empty. The intervals, together with their initial cuts, cover
one turn of the cycle exactly once.
-/
namespace Thomasse
universe u
variable {V : Type u} (E : V → V → Prop)

/-! ## Sequences that increase at every step -/

theorem stepMono_le (q : Nat → Nat) (N : Nat) (mono : ∀ r, r < N → q r < q (r+1)) :
    ∀ b, b ≤ N → ∀ a, a ≤ b → q a ≤ q b := by
  intro b
  induction b with
  | zero =>
    intro _ a ha
    have e : a = 0 := by omega
    subst e
    exact Nat.le_refl _
  | succ b ih =>
    intro hb a ha
    by_cases e : a = b + 1
    · subst e
      exact Nat.le_refl _
    · have h1 := ih (by omega) a (by omega)
      have h2 := mono b (by omega)
      omega

theorem stepMono_lt (q : Nat → Nat) (N : Nat) (mono : ∀ r, r < N → q r < q (r+1))
    {a b : Nat} (hab : a < b) (hb : b ≤ N) : q a < q b := by
  have h1 := mono a (by omega)
  have h2 := stepMono_le q N mono b hb (a+1) (by omega)
  omega

/-- A point of `[q 0, q N)` lies in one of the intervals `[q r, q (r+1))`. -/
theorem tile_exists (q : Nat → Nat) (N : Nat) (mono : ∀ r, r < N → q r < q (r+1))
    (k : Nat) (lo : q 0 ≤ k) (hi : k < q N) : ∃ r, r < N ∧ q r ≤ k ∧ k < q (r+1) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : k < q N
    · obtain ⟨r, hr, a, b⟩ := ih (fun r hr => mono r (by omega)) h
      exact ⟨r, by omega, a, b⟩
    · exact ⟨N, by omega, by omega, hi⟩

/-- The intervals `[q r, q (r+1))` are pairwise disjoint. -/
theorem tile_unique (q : Nat → Nat) (N : Nat) (mono : ∀ r, r < N → q r < q (r+1))
    {r r' k : Nat} (hr : r < N) (hr' : r' < N) (h1 : q r ≤ k) (h2 : k < q (r+1))
    (h1' : q r' ≤ k) (h2' : k < q (r'+1)) : r = r' := by
  apply Classical.byContradiction
  intro ne
  by_cases lt : r < r'
  · have := stepMono_le q N mono r' (by omega) (r+1) (by omega)
    omega
  · have := stepMono_le q N mono r (by omega) (r'+1) (by omega)
    omega

/-- Two numbers in a window of length `n` with the same residue modulo `n` are equal. -/
theorem eq_of_mod_eq {n k k' : Nat} (hk : k ≤ k') (hlt : k' < k + n)
    (h : k % n = k' % n) : k = k' := by
  have a := Nat.div_add_mod k n
  have b := Nat.div_add_mod k' n
  rw [h] at a
  by_cases e : k / n = k' / n
  · rw [e] at a
    omega
  · by_cases lt : k / n < k' / n
    · have c := Nat.mul_le_mul_left n (show k / n + 1 ≤ k' / n by omega)
      rw [Nat.mul_add_one] at c
      omega
    · have c := Nat.mul_le_mul_left n (show k' / n + 1 ≤ k / n by omega)
      rw [Nat.mul_add_one] at c
      omega

/-! ## Positions on the cycle, taken modulo its length -/

/-- The vertex of `C` at position `k` modulo the length of `C` (default `x0`). -/
def cyc (C : List V) (x0 : V) (k : Nat) : V := C[k % C.length]?.getD x0

theorem cyc_eq {C : List V} {x0 : V} {k : Nat} (h : 0 < C.length) :
    C[k % C.length]? = some (cyc C x0 k) := by
  have lt : k % C.length < C.length := Nat.mod_lt _ h
  unfold cyc
  rw [List.getElem?_eq_getElem lt]
  rfl

theorem cyc_of_getElem? {C : List V} {x0 v : V} {k : Nat}
    (h : C[k % C.length]? = some v) : cyc C x0 k = v := by
  unfold cyc
  rw [h]
  rfl

theorem cyc_mem {C : List V} {x0 : V} (h : 0 < C.length) (k : Nat) : cyc C x0 k ∈ C :=
  List.mem_iff_getElem?.mpr ⟨_, cyc_eq (x0 := x0) (k := k) h⟩

theorem cyc_add_length {C : List V} {x0 : V} (k : Nat) :
    cyc C x0 (k + C.length) = cyc C x0 k := by
  unfold cyc
  rw [Nat.add_mod_right]

/-- `cyc` is injective on every window of `|C|` consecutive positions. -/
theorem cyc_inj {C : List V} {x0 : V} (nd : C.Nodup) (h : 0 < C.length) {k k' : Nat}
    (hk : k ≤ k') (hlt : k' < k + C.length) (e : cyc C x0 k = cyc C x0 k') : k = k' := by
  have a := cyc_eq (C := C) (x0 := x0) (k := k) h
  have b := cyc_eq (C := C) (x0 := x0) (k := k') h
  have lt : k % C.length < C.length := Nat.mod_lt _ h
  have lt' : k' % C.length < C.length := Nat.mod_lt _ h
  rw [List.getElem?_eq_getElem lt] at a
  rw [List.getElem?_eq_getElem lt'] at b
  have ea : C[k % C.length] = cyc C x0 k := Option.some.inj a
  have eb : C[k' % C.length] = cyc C x0 k' := Option.some.inj b
  have same : k % C.length = k' % C.length := by
    apply Classical.byContradiction
    intro ne
    have pw := List.pairwise_iff_getElem.mp nd
    by_cases l : k % C.length < k' % C.length
    · exact pw _ _ lt lt' l (by rw [ea, eb, e])
    · exact pw _ _ lt' lt (by omega) (by rw [ea, eb, e])
  exact eq_of_mod_eq hk hlt same

/-- Every vertex of `C` occurs in every window of `|C|` consecutive positions. -/
theorem cyc_surj {C : List V} {x0 v : V} (h : 0 < C.length) (hv : v ∈ C) (a : Nat) :
    ∃ κ, a ≤ κ ∧ κ < a + C.length ∧ cyc C x0 κ = v := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hv
  obtain ⟨b, hb, eq⟩ := translateOnto (j := C.length) (r := i) (t := a % C.length) hi
    (Nat.mod_lt _ h)
  refine ⟨a + b, by omega, by omega, ?_⟩
  apply cyc_of_getElem?
  have md : (a + b) % C.length = i := by
    rw [Nat.add_comm a b, ← Nat.add_mod_mod, eq]
  rw [md, List.getElem?_eq_getElem hi, e]

/-! ## Arcs of a closed walk -/

theorem walk_head {x y a : V} {L : List V} (w : Walk E x L y) (h : L[0]? = some a) :
    a = x := by
  cases w with
  | stop => simp at h
  | step e w' =>
    simp at h
    exact h.symm

theorem walk_arc {x y : V} {L : List V} (w : Walk E x L y) :
    ∀ (i : Nat) (a b : V), L[i]? = some a → L[i+1]? = some b → E a b := by
  induction w with
  | stop =>
    intro i a b h _
    simp at h
  | @step x z L y e w ih =>
    intro i a b ha hb
    cases i with
    | zero =>
      simp at ha
      have bz : b = z := walk_head E w (by simpa using hb)
      rw [← ha, bz]
      exact e
    | succ i =>
      exact ih i a b (by simpa using ha) (by simpa using hb)

theorem walk_last {x y a : V} {L : List V} (w : Walk E x L y) :
    L[L.length - 1]? = some a → E a y := by
  induction w with
  | stop =>
    intro h
    simp at h
  | @step x z L y e w ih =>
    intro h
    cases L with
    | nil =>
      cases w
      simp at h
      rw [← h]
      exact e
    | cons c L' =>
      apply ih
      simpa using h

/-- Consecutive positions of a cycle are joined by arcs. -/
theorem cyc_step {C : List V} {x0 : V} (cy : Cycle E C) (k : Nat) :
    E (cyc C x0 k) (cyc C x0 (k+1)) := by
  obtain ⟨_, ne, x, w⟩ := cy
  have h : 0 < C.length := by
    obtain ⟨a, L, e⟩ := List.exists_cons_of_ne_nil ne
    rw [e]
    simp
  have a := cyc_eq (C := C) (x0 := x0) (k := k) h
  have b := cyc_eq (C := C) (x0 := x0) (k := k+1) h
  have lt : k % C.length < C.length := Nat.mod_lt _ h
  have repr : k + 1 = (k % C.length + 1) + C.length * (k / C.length) := by
    have := Nat.div_add_mod k C.length
    omega
  have md : (k+1) % C.length = (k % C.length + 1) % C.length := by
    have t := Nat.add_mul_mod_self_left (k % C.length + 1) C.length (k / C.length)
    rw [← repr] at t
    exact t
  by_cases c : k % C.length + 1 < C.length
  · rw [md, Nat.mod_eq_of_lt c] at b
    exact walk_arc E w _ _ _ a b
  · have e : k % C.length + 1 = C.length := by omega
    rw [md, e, Nat.mod_self] at b
    have hx := walk_head E w b
    have a' : C[C.length - 1]? = some (cyc C x0 k) := by
      rw [show C.length - 1 = k % C.length by omega]
      exact a
    rw [hx]
    exact walk_last E w a'

/-! ## Segments of the cycle -/

/-- The vertices of `C` at the positions `a, a+1, …, b-1`, taken modulo `|C|`. -/
def seg (C : List V) (x0 : V) (a b : Nat) : List V := (List.range' a (b - a)).map (cyc C x0)

theorem mem_seg {C : List V} {x0 v : V} {a b : Nat} :
    v ∈ seg C x0 a b ↔ ∃ κ, a ≤ κ ∧ κ < b ∧ cyc C x0 κ = v := by
  unfold seg
  rw [List.mem_map]
  constructor
  · rintro ⟨κ, hκ, e⟩
    have := List.mem_range'_1.mp hκ
    exact ⟨κ, this.1, by omega, e⟩
  · rintro ⟨κ, h1, h2, e⟩
    exact ⟨κ, List.mem_range'_1.mpr ⟨h1, by omega⟩, e⟩

theorem seg_cons {C : List V} {x0 : V} {a b : Nat} (h : a < b) :
    seg C x0 a b = cyc C x0 a :: seg C x0 (a+1) b := by
  unfold seg
  have e : b - a = (b - (a+1)) + 1 := by omega
  rw [e, List.range'_succ, List.map_cons]

/-- The walk along the cycle from position `a` to position `b ≥ a`. -/
theorem seg_walk {C : List V} {x0 : V} (arc : ∀ k, E (cyc C x0 k) (cyc C x0 (k+1))) :
    ∀ (d a b : Nat), b = a + d → Walk E (cyc C x0 a) (seg C x0 a b) (cyc C x0 b) := by
  intro d
  induction d with
  | zero =>
    intro a b e
    have ba : b = a := by omega
    subst ba
    have nil : seg C x0 b b = [] := by
      unfold seg
      simp
    rw [nil]
    exact .stop _
  | succ d ih =>
    intro a b e
    rw [seg_cons (by omega)]
    exact .step (arc a) (ih (a+1) b (by omega))

theorem seg_nodup {C : List V} {x0 : V} (nd : C.Nodup) (h : 0 < C.length) {a b : Nat}
    (hb : b ≤ a + C.length) : (seg C x0 a b).Nodup := by
  unfold seg
  apply List.pairwise_map.mpr
  have base := List.pairwise_lt_range' (s := a) (n := b - a)
  apply List.Pairwise.imp_of_mem _ base
  intro κ κ' hκ hκ' lt eq
  have h1 := List.mem_range'_1.mp hκ
  have h2 := List.mem_range'_1.mp hκ'
  have := cyc_inj nd h (Nat.le_of_lt lt) (by omega) eq
  omega

/-! ## Tiling a window of the cycle by the blocks of an array of cuts -/

/-- Unwrapped position at which row `ord k` starts.  Row `j` is row `0` again, one
turn of the cycle later. -/
def rowStart (j n : Nat) (ord : Nat → Nat) (U : Nat → Nat → Nat) (k : Nat) : Nat :=
  if k < j then U (ord k) 0 else U (ord 0) 0 + n

/-- Unwrapped position of the cut in column `t` of row `ord k`.  Column `j` is the
start of the next row. -/
def colStart (j n : Nat) (ord : Nat → Nat) (U : Nat → Nat → Nat) (k t : Nat) : Nat :=
  if t < j then U (ord k) t else rowStart j n ord U (k+1)

/-- Unwrapped position at which the block of the cut in row `i`, column `t` ends;
`rk` is the inverse of `ord`. -/
def endPos (j n : Nat) (ord : Nat → Nat) (U : Nat → Nat → Nat) (rk : Nat → Nat)
    (i t : Nat) : Nat :=
  if t + 1 < j then U i (t+1) else rowStart j n ord U (rk i + 1)

theorem colStart_lt {j n : Nat} {ord : Nat → Nat} {U : Nat → Nat → Nat} {k t : Nat}
    (ht : t < j) : colStart j n ord U k t = U (ord k) t := by
  unfold colStart
  rw [if_pos ht]

theorem colStart_zero {j n : Nat} {ord : Nat → Nat} {U : Nat → Nat → Nat} (hj : 0 < j)
    {k : Nat} (hk : k < j) : colStart j n ord U k 0 = rowStart j n ord U k := by
  unfold colStart rowStart
  rw [if_pos hj, if_pos hk]

theorem colStart_last {j n : Nat} {ord : Nat → Nat} {U : Nat → Nat → Nat} (k : Nat) :
    colStart j n ord U k j = rowStart j n ord U (k+1) := by
  unfold colStart
  rw [if_neg (Nat.lt_irrefl j)]

theorem endPos_ord {j n : Nat} {ord : Nat → Nat} {U : Nat → Nat → Nat} {rk : Nat → Nat}
    {k : Nat} (h : rk (ord k) = k) (t : Nat) :
    endPos j n ord U rk (ord k) t = colStart j n ord U k (t+1) := by
  unfold endPos colStart
  rw [h]

theorem colStart_step {j n : Nat} {ord : Nat → Nat} {U : Nat → Nat → Nat}
    (small : ∀ k, k < j → ord k < j)
    (H1 : ∀ i, i < j → ∀ t, t + 1 < j → U i t < U i (t+1))
    (H2 : ∀ k, k + 1 < j → U (ord k) (j-1) < U (ord (k+1)) 0)
    (H3 : U (ord (j-1)) (j-1) < U (ord 0) 0 + n)
    {k : Nat} (hk : k < j) :
    ∀ t, t < j → colStart j n ord U k t < colStart j n ord U k (t+1) := by
  intro t ht
  unfold colStart
  rw [if_pos ht]
  by_cases h : t + 1 < j
  · rw [if_pos h]
    exact H1 _ (small k hk) t h
  · rw [if_neg h]
    have et : t = j - 1 := by omega
    subst et
    unfold rowStart
    by_cases h2 : k + 1 < j
    · rw [if_pos h2]
      exact H2 k h2
    · rw [if_neg h2]
      have ek : k = j - 1 := by omega
      subst ek
      exact H3

theorem rowStart_step {j n : Nat} {ord : Nat → Nat} {U : Nat → Nat → Nat} (hj : 0 < j)
    (small : ∀ k, k < j → ord k < j)
    (H1 : ∀ i, i < j → ∀ t, t + 1 < j → U i t < U i (t+1))
    (H2 : ∀ k, k + 1 < j → U (ord k) (j-1) < U (ord (k+1)) 0)
    (H3 : U (ord (j-1)) (j-1) < U (ord 0) 0 + n) :
    ∀ k, k < j → rowStart j n ord U k < rowStart j n ord U (k+1) := by
  intro k hk
  have h := stepMono_lt (colStart j n ord U k) j (colStart_step small H1 H2 H3 hk)
    (a := 0) (b := j) hj (Nat.le_refl j)
  rw [colStart_zero hj hk, colStart_last] at h
  exact h

theorem rowStart_last {j n : Nat} {ord : Nat → Nat} {U : Nat → Nat → Nat} (hj : 0 < j) :
    rowStart j n ord U j = rowStart j n ord U 0 + n := by
  unfold rowStart
  rw [if_neg (Nat.lt_irrefl j), if_pos hj]

/-- The abstract layout statement.  The cut in row `i` and column `t` sits at the
unwrapped position `U i t`.  If these positions increase along every row (`H1`),
from the last cut of a row to the first cut of the next row in the order `ord`
(`H2`), and from the last cut of the last row to the first cut of the first row one
turn later (`H3`), then the cycle has a layout at this array of cuts. -/
theorem layoutOfTiles {C : List V} {x0 : V} (cy : Cycle E C) {j : Nat} (hj : 0 < j)
    (ord : Nat → Nat)
    (small : ∀ k, k < j → ord k < j)
    (inj : ∀ a b, a < j → b < j → ord a = ord b → a = b)
    (onto : ∀ a, a < j → ∃ k, k < j ∧ ord k = a)
    (wrap : ord j = ord 0)
    (U : Nat → Nat → Nat)
    (H1 : ∀ i, i < j → ∀ t, t + 1 < j → U i t < U i (t+1))
    (H2 : ∀ k, k + 1 < j → U (ord k) (j-1) < U (ord (k+1)) 0)
    (H3 : U (ord (j-1)) (j-1) < U (ord 0) 0 + C.length)
    (cut succ : Nat → Nat → V)
    (Hc : ∀ i, i < j → ∀ t, t < j → cut i t = cyc C x0 (U i t))
    (Hs : ∀ i, i < j → ∀ t, t < j → succ i t = cyc C x0 (U i t + 1)) :
    Nonempty (Layout E C j cut succ) := by
  have nd := cy.1
  have hn : 0 < C.length := by
    obtain ⟨a, L, e⟩ := List.exists_cons_of_ne_nil cy.2.1
    rw [e]
    simp
  have arc : ∀ k, E (cyc C x0 k) (cyc C x0 (k+1)) := fun k => cyc_step E cy k
  have cStep := fun k (hk : k < j) => colStart_step (n := C.length) small H1 H2 H3 hk
  have rStep := rowStart_step (n := C.length) hj small H1 H2 H3
  have rLast := rowStart_last (n := C.length) (ord := ord) (U := U) hj
  -- an inverse of `ord`
  obtain ⟨rk, hrk⟩ : ∃ rk : Nat → Nat, ∀ k, k < j → rk (ord k) = k := by
    classical
    refine ⟨fun r => if h : ∃ k, k < j ∧ ord k = r then Classical.choose h else 0, ?_⟩
    intro k hk
    have h : ∃ k', k' < j ∧ ord k' = ord k := ⟨k, hk, rfl⟩
    show (if h : ∃ k', k' < j ∧ ord k' = ord k then Classical.choose h else 0) = k
    rw [dif_pos h]
    have sp := Classical.choose_spec h
    exact inj _ _ sp.1 hk sp.2
  -- the block of the cut in row `ord k`, column `t`
  have block : ∀ k, k < j → ∀ t, t < j → ∀ v,
      (v ∈ cut (ord k) t ::
          seg C x0 (U (ord k) t + 1) (endPos j C.length ord U rk (ord k) t)) ↔
      ∃ κ, colStart j C.length ord U k t ≤ κ ∧
        κ < colStart j C.length ord U k (t+1) ∧ cyc C x0 κ = v := by
    intro k hk t ht v
    have lt := cStep k hk t ht
    rw [Hc _ (small k hk) t ht, endPos_ord (hrk k hk)]
    rw [colStart_lt ht] at lt ⊢
    rw [← seg_cons (C := C) (x0 := x0) lt, mem_seg]
  -- every block lies in its row, and every row in the window of length `|C|`
  have window : ∀ k, k < j → ∀ t, t < j → ∀ κ,
      colStart j C.length ord U k t ≤ κ → κ < colStart j C.length ord U k (t+1) →
      rowStart j C.length ord U k ≤ κ ∧ κ < rowStart j C.length ord U (k+1) ∧
      rowStart j C.length ord U 0 ≤ κ ∧ κ < rowStart j C.length ord U 0 + C.length := by
    intro k hk t ht κ lo hi
    have a := stepMono_le (colStart j C.length ord U k) j (cStep k hk) t (by omega) 0
      (by omega)
    have b := stepMono_le (colStart j C.length ord U k) j (cStep k hk) j (Nat.le_refl j)
      (t+1) (by omega)
    rw [colStart_zero hj hk] at a
    rw [colStart_last] at b
    have c := stepMono_le (rowStart j C.length ord U) j rStep k (by omega) 0 (by omega)
    have d := stepMono_le (rowStart j C.length ord U) j rStep j (Nat.le_refl j) (k+1)
      (by omega)
    rw [rLast] at d
    omega
  refine ⟨⟨⟨hj, ord, fun i => ord (rk i + 1), small, inj, onto, ?_, wrap⟩,
    fun i t => seg C x0 (U i t + 1) (endPos j C.length ord U rk i t), ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- follow
    intro k hk
    show ord (rk (ord k) + 1) = ord (k+1)
    rw [hrk k hk]
  · -- interval
    intro i hi t ht
    obtain ⟨k, hk, rfl⟩ := onto i hi
    have lt := cStep k hk t ht
    rw [colStart_lt ht] at lt
    have w := seg_walk E arc (colStart j C.length ord U k (t+1) - (U (ord k) t + 1))
      (U (ord k) t + 1) (colStart j C.length ord U k (t+1)) (by omega)
    show Walk E (succ (ord k) t)
      (seg C x0 (U (ord k) t + 1) (endPos j C.length ord U rk (ord k) t)) _
    rw [Hs _ (small k hk) t ht, endPos_ord (hrk k hk)]
    unfold RowOrder.original
    by_cases h : t + 1 < j
    · rw [if_pos h]
      show Walk E _ _ (cut (ord k) (t+1))
      rw [Hc _ (small k hk) (t+1) h, ← colStart_lt (n := C.length) (ord := ord) (U := U) h]
      exact w
    · rw [if_neg h]
      show Walk E _ _ (cut (ord (rk (ord k) + 1)) 0)
      rw [hrk k hk]
      have e2 : colStart j C.length ord U k (t+1) = rowStart j C.length ord U (k+1) := by
        unfold colStart
        rw [if_neg h]
      rw [e2] at w ⊢
      by_cases h2 : k + 1 < j
      · have e3 : rowStart j C.length ord U (k+1) = U (ord (k+1)) 0 := by
          unfold rowStart
          rw [if_pos h2]
        rw [Hc _ (small (k+1) h2) 0 hj, ← e3]
        exact w
      · have ek : k + 1 = j := by omega
        have e3 : rowStart j C.length ord U (k+1) = U (ord 0) 0 + C.length := by
          unfold rowStart
          rw [if_neg h2]
        have tgt : cut (ord (k+1)) 0 = cyc C x0 (rowStart j C.length ord U (k+1)) := by
          rw [e3, cyc_add_length, ek, wrap]
          exact Hc _ (small 0 hj) 0 hj
        rw [tgt]
        exact w
  · -- core
    intro i hi t ht v hv
    obtain ⟨k, hk, rfl⟩ := onto i hi
    obtain ⟨κ, _, _, e⟩ := (block k hk t ht v).mp hv
    rw [← e]
    exact cyc_mem hn κ
  · -- clean
    intro i hi t ht
    obtain ⟨k, hk, rfl⟩ := onto i hi
    have lt := cStep k hk t ht
    have win := window k hk t ht (colStart j C.length ord U k t) (Nat.le_refl _) lt
    have win2 := window k hk t ht (colStart j C.length ord U k (t+1) - 1) (by omega)
      (by omega)
    show (cut (ord k) t ::
      seg C x0 (U (ord k) t + 1) (endPos j C.length ord U rk (ord k) t)).Nodup
    rw [Hc _ (small k hk) t ht, endPos_ord (hrk k hk)]
    rw [colStart_lt ht] at lt win
    rw [← seg_cons (C := C) (x0 := x0) lt]
    exact seg_nodup nd hn (by omega)
  · -- apart
    intro i hi t ht a ha b hb v hv hv'
    obtain ⟨k, hk, rfl⟩ := onto i hi
    obtain ⟨k', hk', rfl⟩ := onto a ha
    obtain ⟨κ, lo, up, e⟩ := (block k hk t ht v).mp hv
    obtain ⟨κ', lo', up', e'⟩ := (block k' hk' b hb v).mp hv'
    have w1 := window k hk t ht κ lo up
    have w2 := window k' hk' b hb κ' lo' up'
    have same : κ = κ' := by
      by_cases le : κ ≤ κ'
      · exact cyc_inj nd hn le (by omega) (e.trans e'.symm)
      · exact (cyc_inj nd hn (by omega) (by omega) (e'.trans e.symm)).symm
    subst same
    have kk : k = k' :=
      tile_unique (rowStart j C.length ord U) j rStep hk hk' w1.1 w1.2.1 w2.1 w2.2.1
    subst kk
    have tb : t = b :=
      tile_unique (colStart j C.length ord U k) j (cStep k hk) ht hb lo up lo' up'
    exact ⟨rfl, tb⟩
  · -- cover
    intro v hv
    obtain ⟨κ, lo, up, e⟩ := cyc_surj (x0 := x0) hn hv (rowStart j C.length ord U 0)
    rw [← rLast] at up
    obtain ⟨k, hk, a, b⟩ := tile_exists (rowStart j C.length ord U) j rStep κ lo up
    rw [← colStart_zero hj hk] at a
    rw [← colStart_last (j := j) (n := C.length) (ord := ord) (U := U) k] at b
    obtain ⟨t, ht, c, d⟩ := tile_exists (colStart j C.length ord U k) j (cStep k hk) κ a b
    exact ⟨ord k, small k hk, t, ht, (block k hk t ht v).mpr ⟨κ, c, d, e⟩⟩

end Thomasse
