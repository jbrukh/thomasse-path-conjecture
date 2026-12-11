import Thomasse.Basic

/-! Positions and directed segments on one cycle. -/
namespace Thomasse
universe u
variable {V : Type u} (E : V → V → Prop)

/-- Translation by `t` is surjective on residues below `j`. -/
theorem translateOnto {j r t : Nat} (hr : r < j) (ht : t < j) :
    ∃ a, a < j ∧ (a+t)%j = r := by
  refine ⟨(r+(j-t))%j,Nat.mod_lt _ (by omega),?_⟩
  rw [Nat.mod_add_mod,Nat.add_assoc,Nat.sub_add_cancel (by omega),
    Nat.add_mod_right,Nat.mod_eq_of_lt hr]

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

end Thomasse
