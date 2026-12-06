import Std

/-!
Arithmetic checks and an alternative proof of the interval argument.
All hypotheses here are explicit. The graph-theoretic construction of
the sets, the paths and their properties is described in the all-degrees manuscript.
This file uses Lean's standard library only.
-/
namespace Thomasse.AllDegrees

-- Sections 1 and 3. After the doubled counts for the chosen row,
-- some overlap must be among the first k-1 vertices.
theorem prefixCount (d m a z k p base hits : Int)
    (hk : k = m + a - 2*d)
    (lower : 2*p ≥ 2*d - m + z + 1)
    (split : 2*p = base + hits)
    (window : base ≤ a-1) (cap : hits ≤ z) :
    2 ≤ k ∧ z - (k-1) < hits := by omega

-- The order of the spare cycles and the gain in joining F and J.
theorem spareCount (d m a k b q f u : Int)
    (hk : k = m + a - 2*d) (hb : 1 ≤ b) (hq : q < k)
    (hf : f = k+b-q+1) (hu : u = m-(k+b)) :
    b+2 ≤ f ∧ u = 2*d-a-b ∧ u ≤ 2*d-a-1 ∧ u+a+f > 2*d := by omega

-- Sections 4 and 6. pathT is the order supplied by induction in T.
theorem entryCount (d a b f u A S pathT D : Int)
    (uf : u = 2*d-a-b) (low : b+2 ≤ f) (high : f ≤ a)
    (inductionT : 2*(d-A)+1 ≤ pathT) (spares : pathT + u ≤ 2*d)
    (heads : d-f+2 ≤ S) (defD : D = d-b-u+A) :
    2*A ≥ u+1 ∧ D = A+a-d ∧ D > 1 ∧ A-S ≤ D-2 := by omega

-- In Section 5 choose a row at least as large as the average when
-- I is nonempty (e=1), and any specified row otherwise (e=0).
-- For a long free path, overlaps count the nonroot extras only.
theorem forcedEquality (d n a z l e p extras overlaps : Int)
    (size : n ≤ 2*d-a-1) (blanks : l=1 ∨ l=2) (inter : e=0 ∨ e=1)
    (orientation : 2*extras ≥ 2*d-n+z+l+e)
    (short : p ≤ a → 2*extras ≤ a+l+z)
    (long : p > a → 2*extras ≤ a-1+overlaps+2*l)
    (cap : overlaps ≤ z) :
    l=2 ∧ e=0 ∧ p>a ∧ overlaps=z ∧ 2*extras=a+3+z := by omega

-- A root outside Q is in R or in Z. In the equality case all
-- of Z are overlaps, and a root in R can itself be exposed.
theorem rootContradiction (d n a z extras : Int)
    (size : n ≤ 2*d-a-1)
    (orientation : 2*extras ≥ 2*d-n+z+2)
    (singleton : 2*extras ≤ a+2+z) : False := by omega

-- A maximum over one lap. Proved directly to avoid any external library.
private theorem maxLap (P : Nat → Int) (s : Nat) (hs : 0 < s) :
    ∃ i, i < s ∧ ∀ j, j < s → P j ≤ P i := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      refine ⟨0, by omega, ?_⟩
      intro j hj
      have : j = 0 := by omega
      subst j; exact Int.le_refl _
    · obtain ⟨i, hi, best⟩ := ih (by omega)
      by_cases cmp : P k ≤ P i
      · refine ⟨i, by omega, ?_⟩
        intro j hj
        by_cases eq : j = k
        · subst j; exact cmp
        · exact best j (by omega)
      · refine ⟨k, by omega, ?_⟩
        intro j hj
        by_cases eq : j = k
        · subst j; exact Int.le_refl _
        · have hji := best j (by omega)
          omega

/-!
Alternative to the repeated greedy selection on page 8.
Index the marked ends in S along the repeated cycle by natural numbers.
There are s per lap. B(i) counts A up to and including end i relative
to a fixed origin. It gains t each lap. Let f(i) be the first later
index whose interval starts strictly after end i. The corresponding
copy one lap away works, so i < f(i) ≤ i+s. The intervals ending at
i,...,f(i)-1 all contain end i. They are distinct modulo one lap.

Here H(i) counts the A positions in interval i. C(i) counts intervals
containing end i. The hypotheses 'covered' and 'separated' state the
two set inclusions above as cardinal inequalities. No restriction on
the magnitude of s, t, or the lengths of the intervals is needed.
-/
theorem lapBound (s : Nat) (t D : Int) (B H C : Nat → Int) (f : Nat → Nat)
    (positive : s > 0) (surplus : D > 1)
    (period : ∀ i, B (i+s) = B i + t)
    (shift : ∀ i, f (i+s) = f i + s)
    (jump : ∀ i, i < f i ∧ f i ≤ i+s)
    (covered : ∀ i, (f i : Int) - i ≤ C i)
    (separated : ∀ i, H (f i) ≤ B (f i) - B i)
    (pointwise : ∀ i, D + C i - 1 ≤ H i) :
    t ≥ (s : Int) + D - 1 := by
  let P : Nat → Int := fun i => B i - f i
  obtain ⟨i, hi, best⟩ := maxLap P s positive
  have rise : P i + D - 1 ≤ P (f i) := by
    have a := covered (f i)
    have b := separated i
    have c := pointwise (f i)
    unfold P
    omega
  have step := jump i
  by_cases h : f i < s
  · have bad := best (f i) h
    omega
  · let j := f i - s
    have hj : j < s := by unfold j; omega
    have eq : f i = j + s := by unfold j; omega
    have back := best j hj
    have translated : P (f i) = P j + t - s := by
      rw [eq]
      unfold P
      rw [period j, shift j]
      omega
    omega


-- Obtain the least offset with a desired property, given an upper witness.
private theorem firstOffset (P : Nat → Prop) (s : Nat) (h : P s) :
    ∃ k, k ≤ s ∧ P k ∧ ∀ j, j < k → ¬ P j := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases earlier : ∃ j, j < s ∧ P j
    · obtain ⟨j, hj, hp⟩ := earlier
      obtain ⟨k, hk, ok, least⟩ := ih j hj hp
      exact ⟨k, by omega, ok, least⟩
    · exact ⟨s, by omega, h, fun j hj hp => earlier ⟨j,hj,hp⟩⟩

-- How many of the next k intervals (including interval i) cover end i?
-- Endpoints are increasing, so only the left boundaries require a test.
-- The interval is open on its left and closed on its right.
def coverCount (left : Nat → Int) (x : Int) (i : Nat) : Nat → Int
  | 0 => 0
  | k+1 => coverCount left x i k + if left (i+k) < x then 1 else 0

private theorem prefixCovered (left : Nat → Int) (x : Int) (i s k : Nat)
    (hk : k ≤ s) (h : ∀ j, j < k → left (i+j) < x) :
    (k : Int) ≤ coverCount left x i s := by
  induction s generalizing k with
  | zero =>
    have h0 : k = 0 := by omega
    subst k
    simp [coverCount]
  | succ s ih =>
    rw [coverCount]
    by_cases u : k ≤ s
    · have a := ih k u h
      split <;> omega
    · have a := ih s (by omega) (fun j hj => h j (by omega))
      rw [if_pos (h s (by omega))]
      omega

/-!
Full interval inequality for arbitrary periodic integer intervals (L i,E i].
The ends increase and repeat with s marks per lap of length n.
An interval is nonempty and shorter than a lap. B is any nondecreasing
cumulative count on positions with increment t per lap. In the manuscript
B counts the members of A, and D is the surplus in (10).
The support term in (12) is exactly the difference B(E i)-B(L i).
The other term is computed by coverCount over the next s intervals,
one representative of each residue. No earlier interval can contain
the current end, and the next copy of the interval is already past it.
-/
theorem cyclicIntervals (s : Nat) (n t D : Int) (L E : Nat → Int) (B : Int → Int)
    (positive : 0 < s) (surplus : 1 < D)
    (ordered : ∀ i j, i < j → E i < E j)
    (rightPeriod : ∀ i, E (i+s) = E i + n)
    (leftPeriod : ∀ i, L (i+s) = L i + n)
    (width : ∀ i, L i < E i ∧ E i < L i + n)
    (monotone : ∀ x y, x ≤ y → B x ≤ B y)
    (repeatB : ∀ x, B (x+n) = B x + t)
    (pointwise : ∀ i, D + coverCount L (E i) i s - 1 ≤ B (E i) - B (L i)) :
    t ≥ (s : Int) + D - 1 := by
  have existsK (i : Nat) :
      ∃ k, k ≤ s ∧ E i ≤ L (i+k) ∧ ∀ j, j < k → ¬ E i ≤ L (i+j) := by
    apply firstOffset (fun j => E i ≤ L (i+j)) s
    rw [leftPeriod]
    have w := width i
    omega
  let k := fun i => Classical.choose (existsK i)
  have spec (i : Nat) : k i ≤ s ∧ E i ≤ L (i+k i) ∧
      ∀ j, j < k i → ¬ E i ≤ L (i+j) := Classical.choose_spec (existsK i)
  have trans (i j : Nat) : E (i+s) ≤ L (i+s+j) ↔ E i ≤ L (i+j) := by
    have eq : i+s+j = i+j+s := by omega
    rw [eq, rightPeriod, leftPeriod]
    omega
  have same (i : Nat) : k (i+s) = k i := by
    have a := spec i
    have b := spec (i+s)
    have u := (trans i (k (i+s))).mp b.2.1
    have v := (trans i (k i)).mpr a.2.1
    have h1 : ¬ k (i+s) < k i := fun h => a.2.2 _ h u
    have h2 : ¬ k i < k (i+s) := fun h => b.2.2 _ h v
    omega
  let f := fun i => i+k i
  apply lapBound s t D (fun i => B (E i)) (fun i => B (E i) - B (L i))
    (fun i => coverCount L (E i) i s) f positive surplus
  · intro i
    rw [rightPeriod, repeatB]
  · intro i
    unfold f
    rw [same]
    omega
  · intro i
    have a := spec i
    have h := width (i+k i)
    have gt : i < i+k i := by
      by_cases z : i+k i = i
      · have ne := a.2.1
        rw [z] at ne
        have q := width i
        omega
      · omega
    unfold f
    omega
  · intro i
    have a := spec i
    have all : ∀ j, j < k i → L (i+j) < E i := by
      intro j hj
      have e := a.2.2 j hj
      -- For these offsets the right end is at least E i.
      have right : E i ≤ E (i+j) := by
        by_cases hz : j=0
        · simp [hz]
        · have q := ordered i (i+j) (by omega)
          omega
      omega
    have amount := prefixCovered L (E i) i s (k i) a.1 all
    unfold f
    omega
  · intro i
    have a := monotone (E i) (L (f i)) (spec i).2.1
    omega
  · exact pointwise

end Thomasse.AllDegrees
