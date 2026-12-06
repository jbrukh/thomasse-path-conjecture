import Thomasse.Basic

/-!
# Finite counting

Double counting with `total`, an extremal principle (`maximum`), and the order
bound `2d < |T|` for oriented graphs of minimum out-degree `d` (`orderBound`).
-/
namespace Thomasse
universe u
variable {V : Type u} (E : V → V → Prop)

/-- The sum of `f` over a list. -/
def total (f : V → Nat) : List V → Nat
  | [] => 0
  | a :: S => f a + total f S

/-- Sums are additive. -/
theorem addTotal (f g : V → Nat) (S : List V) :
    total (fun x => f x + g x) S = total f S + total g S := by
  induction S with
  | nil => rfl
  | cons a S ih => simp only [total,ih]; omega

/-- Double counting: interchange two finite sums over lists of vertices. -/
theorem swap (f : V → V → Nat) (A B : List V) :
    total (fun x => total (f x) B) A =
      total (fun y => total (fun x => f x y) A) B := by
  induction A with
  | nil =>
    simp only [total]
    induction B with
    | nil => rfl
    | cons a B ih => simp only [total]; omega
  | cons a A ih =>
    simp only [total,ih]
    exact (addTotal (f a) (fun y => total (fun x => f x y) A) B).symm

/-- A sum of terms each at least `d` is at least `d` times the number of terms. -/
theorem totalLE (f : V → Nat) (S : List V) (d : Nat)
    (h : ∀ x ∈ S, d ≤ f x) : S.length * d ≤ total f S := by
  induction S with
  | nil => simp [total]
  | cons x S ih =>
    have l := ih (fun y m => h y (List.mem_cons_of_mem x m))
    have k := h x (by simp)
    simp only [List.length_cons,Nat.succ_mul,total]; omega

/-- A sum of terms each at most `d`, one of them strictly smaller, is strictly
below `d` times the number of terms. -/
theorem totalLT (f : V → Nat) (S : List V) (d : Nat)
    (h : ∀ x ∈ S, f x ≤ d) (lt : ∃ x ∈ S, f x < d) :
    total f S < S.length * d := by
  suffices aux : total f S ≤ S.length * d ∧
      ((∃ x ∈ S, f x < d) → total f S < S.length * d) from aux.2 lt
  clear lt
  induction S with
  | nil => simp [total]
  | cons x S ih =>
    obtain ⟨l,r⟩ := ih (fun y m => h y (List.mem_cons_of_mem x m))
    have k := h x (by simp)
    simp only [List.length_cons,Nat.succ_mul,total]
    refine ⟨by omega,?_⟩
    rintro ⟨a,m,b⟩
    rcases List.mem_cons.mp m with eq|m
    · subst a; omega
    · have := r ⟨a,m,b⟩; omega

/-- Extremal principle: a nonempty set of naturals bounded by `n` has a largest
element among the numbers up to `n`. -/
theorem maximum (P : Nat → Prop) (n : Nat) (has : ∃ k, k ≤ n ∧ P k) :
    ∃ k, P k ∧ ∀ m, m ≤ n → P m → m ≤ k := by
  induction n with
  | zero =>
    obtain ⟨k,_,h⟩ := has
    exact ⟨k,h,by intros; omega⟩
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨_,h,fun _ le _ => le⟩
    have prev : ∀ m, m ≤ n+1 → P m → m ≤ n := by
      intro m le p
      have ne : m ≠ n+1 := by intro eq; exact h (eq ▸ p)
      omega
    obtain ⟨m,l,p⟩ := has
    obtain ⟨k,a,b⟩ := ih ⟨m,prev m l p,p⟩
    exact ⟨k,a,fun t le q => b t (prev t le q) q⟩

/-- A list splits into the elements passing a Boolean test and the rest. -/
theorem partitionSize (p : V → Bool) (A : List V) :
    (A.filter p).length + (A.filter (fun x => !(p x))).length = A.length := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    cases h : p a <;> simp [List.filter_cons,h] <;> omega

/-- Counting arcs: an oriented graph of minimum out-degree at least `d` has more
than `2d` vertices. -/
theorem orderBound (ori : Oriented E) {T : List V} {d : Nat} (dt : MinOut E T d) :
    2*d < T.length := by
  classical
  let f := fun x y => if E x y then 1 else 0
  let g := fun x => total (f x) T
  let h := fun y => total (fun x => f x y) T
  have low : T.length * d ≤ total g T := by
    apply totalLE
    intro x m
    obtain ⟨A,n,l,a⟩ := dt.2 x m
    have sub : A ⊆ T.filter (fun y => decide (E x y)) := by
      intro y hy; simp [a y hy]
    have k := cardLE n sub
    have eq (B : List V) : (B.filter (fun y => decide (E x y))).length = total (f x) B := by
      induction B with
      | nil => rfl
      | cons b B ih =>
        by_cases e : E x b <;> simp [List.filter_cons,e,total,ih,f,Nat.add_comm]
    rw [eq] at k
    exact Nat.le_trans l k
  have high (x) (m : x ∈ T) : g x + h x < T.length := by
    unfold g h
    rw [← addTotal]
    have t := totalLT (fun y => f x y + f y x) T 1 (by
      intro y _
      by_cases e : E x y
      · simp [f,e,ori x y e]
      · simp [f,e]; split <;> omega) ⟨x,m,by
        have ne : ¬ E x x := fun e => ori x x e e
        simp [f,ne]⟩
    simpa using t
  obtain ⟨x,A,eq⟩ := List.exists_cons_of_ne_nil dt.1
  have top := totalLT (fun x => g x + h x) T T.length
    (fun y m => Nat.le_of_lt (high y m)) ⟨x,by simp [eq],high x (by simp [eq])⟩
  rw [addTotal] at top
  have same : total g T = total h T := swap f T T
  apply Classical.byContradiction
  intro no
  have z := Nat.mul_le_mul_left T.length (show T.length ≤ 2*d by omega)
  rw [show 2*d = d+d by omega,Nat.mul_add] at z
  omega

/-- Double counting for sums over lists of two arbitrary types. -/
theorem swapTypes {A B : Type} (f : A → B → Nat) (X : List A) (Y : List B) :
    total (fun x => total (f x) Y) X =
    total (fun y => total (fun x => f x y) X) Y := by
  induction X with
  | nil =>
    simp only [total]
    induction Y with
    | nil => rfl
    | cons a Y ih => simp only [total]; omega
  | cons a X ih =>
    simp only [total,ih]
    exact (addTotal (f a) (fun y => total (fun x => f x y) X) Y).symm

/-- The sum of an indicator function is the number of elements passing the test. -/
theorem indicatorTotal {A : Type} (p : A → Bool) (X : List A) :
    total (fun x => if p x then 1 else 0) X = (X.filter p).length := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    simp only [total,ih,List.filter_cons]
    split <;> simp <;> omega

end Thomasse
