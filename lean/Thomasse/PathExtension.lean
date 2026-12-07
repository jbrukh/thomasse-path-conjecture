import Thomasse.Basic

/-!
# The path-extension lemma

Let `T` be strongly connected of minimum out-degree `d`, with no path of length
`2d`, and let `C` be a longest cycle of `T`, with at least `d + 1` vertices.  Every
simple path outside `C` can be prolonged, outside `C`, until its last vertex sends
an arc into `C`; going once around `C` then yields `ℓ(T) ≥ |C| + ℓ(T - C)`
(`Extension`).

The key point (`Escape`, proved in `escapeProof`) is that the last vertex of an
exterior path always has an out-neighbour off the path.  Otherwise it closes a
second cycle with at least `d + 1` vertices, disjoint from `C` (`trapped`), and a
connecting walk between the two cycles yields a path of length at least `2d`
(`linkCycles`).
-/
namespace Thomasse
universe u
variable {V : Type u} (E : V → V → Prop)

/-- Path-extension lemma (statement): for `d ≥ d₀`, in a strong counterexample `T`
with a longest cycle `C` on at least `d + 1` vertices, a simple path with `n` arcs
in the exterior `H` of `C` gives a simple path of `T` with `|C| + n` arcs. -/
def Extension (d₀ : Nat) : Prop :=
  ∀ d ≥ d₀, ∀ T C, Strong E T → MinOut E T d → ¬ Long E T (2*d) →
    Longest E T C → d + 1 ≤ C.length →
    ∀ H, Outside T C H → ∀ n, Long E H n → Long E T (C.length + n)

variable {d₀ : Nat}

/-- Statement of the escape property: for `d ≥ d₀`, in a strong counterexample `T`
with a longest cycle `C` on at least `d + 1` vertices, the last vertex of a simple
path outside `C` has an out-neighbour which is not on the path. -/
def Escape (d₀ : Nat) : Prop :=
  ∀ d ≥ d₀, ∀ T C, Strong E T → MinOut E T d → ¬ Long E T (2*d) →
    Longest E T C → d + 1 ≤ C.length →
    ∀ x L y, Walk E x L y → (L ++ [y]).Nodup → Outside T C (L ++ [y]) →
      ∃ z ∈ T, E y z ∧ z ∉ (L ++ [y])

/-- The escape property implies the path-extension lemma: prolong the exterior path
until its last vertex sends an arc into `C`, then go around `C`. -/
theorem extend (esc : Escape E d₀) : Extension E d₀ := by
  intro d big T C st dt bad lc lo H out n path
  obtain ⟨x,L,y,w,nd,sub,len⟩ := path
  have o : Outside T C (L ++ [y]) :=
    ⟨fun _ h => out.1 (sub h), fun a h => out.2 a (sub h)⟩
  clear sub out H
  suffices aux : ∀ f : Nat, 2*d ≤ L.length + f → Long E T (C.length+n) from
    aux (2*d) (by omega)
  intro f
  induction f generalizing L y with
  | zero =>
    intro h
    exact False.elim (bad ⟨x,L,y,w,nd,o.1,by omega⟩)
  | succ f ih =>
    intro h
    obtain ⟨z,zt,e,fresh⟩ := esc d big T C st dt bad lc lo x L y w nd o
    by_cases hz : z ∈ C
    · obtain ⟨M,t,q,s,i,k⟩ := rotate E lc.1 hz
      exact mono E (fun _ h => h) (by omega) (splice E w nd o e q s i lc.2.1 k)
    · have nw : Walk E x (L ++ [y]) z := join E w (.step e (.stop z))
      apply ih _ _ nw
      · apply List.pairwise_append.mpr
        refine ⟨nd,by simp,?_⟩
        intro a ha b hb eq
        have : b = z := by simpa using hb
        exact fresh ((eq.trans this) ▸ ha)
      · simp; omega
      · constructor
        · intro a ha
          rcases List.mem_append.mp ha with ha|ha
          · exact o.1 ha
          · have : a = z := by simpa using ha
            exact this ▸ zt
        · intro a ha
          rcases List.mem_append.mp ha with ha|ha
          · exact o.2 a ha
          · have : a = z := by simpa using ha
            exact this ▸ hz
      · simp; omega

/-- The last vertex of a path closes a cycle through its earliest out-neighbour on
the path.  The cycle contains every listed out-neighbour, hence has more vertices
than the list has entries. -/
theorem closePath {x y : V} {L A : List V} (w : Walk E x L y)
    (nd : (L ++ [y]).Nodup) (ne : A ≠ []) (na : A.Nodup)
    (heads : ∀ z ∈ A, z ∈ L ∧ E y z) :
    ∃ C, Cycle E C ∧ C ⊆ L ++ [y] ∧ A.length + 1 ≤ C.length := by
  induction w with
  | stop =>
    obtain ⟨a,B,eq⟩ := List.exists_cons_of_ne_nil ne
    subst A
    exact False.elim (List.not_mem_nil (heads a (by simp)).1)
  | @step x z L y e w ih =>
    by_cases h : E y x
    · have le := cardLE na (B := x :: L) (fun a ha => (heads a ha).1)
      exact ⟨_,⟨nd,by simp,x,join E (.step e w) (.step h (.stop x))⟩,
        fun _ a => a,by simp; simp at le; omega⟩
    have sub : ∀ a ∈ A, a ∈ L ∧ E y a := by
      intro a ha
      obtain ⟨m,b⟩ := heads a ha
      rcases List.mem_cons.mp m with eq | m
      · exact False.elim (h (eq ▸ b))
      exact ⟨m,b⟩
    obtain ⟨C,c,s,l⟩ := ih (List.nodup_cons.mp nd).2 sub
    exact ⟨C,c,fun a ha => List.mem_cons_of_mem x (s ha),l⟩

/-- In an oriented graph the predecessor of the final vertex is an extra
vertex of the closing cycle: the final vertex cannot send an arc back to it.
This is the sharp order bound in Lemma 2.1(ii). -/
theorem closePathOriented (ori : Oriented E) {x y : V} {L A : List V} (w : Walk E x L y)
    (nd : (L ++ [y]).Nodup) (ne : A ≠ []) (na : A.Nodup)
    (heads : ∀ z ∈ A, z ∈ L ∧ E y z) :
    ∃ C, Cycle E C ∧ C ⊆ L ++ [y] ∧ A.length + 2 ≤ C.length := by
  induction w with
  | stop =>
    obtain ⟨a,B,rfl⟩ := List.exists_cons_of_ne_nil ne
    exact False.elim (List.not_mem_nil (heads a (by simp)).1)
  | @step x z L y edge tail ih =>
    by_cases back : E y x
    · have path : Walk E x (x :: L) y := .step edge tail
      obtain ⟨M,v,eq⟩ := snoc (x :: L) (by simp)
      rw [eq] at path
      obtain ⟨_,_,last⟩ := splitWalk E (A := M) path
      have enters : E v y := by cases last with | step arc rest => cases rest; exact arc
      have extra : v ∉ A := fun hv => ori v y enters (heads v hv).2
      have size := cardLE (List.nodup_cons.mpr ⟨extra, na⟩) (B := x :: L) (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · simp [eq]
        · exact (heads a ha).1)
      exact ⟨_, ⟨nd, by simp, x, join E (.step edge tail) (.step back (.stop x))⟩,
        fun _ h => h, by simp at size ⊢; omega⟩
    · have remain : ∀ a ∈ A, a ∈ L ∧ E y a := by
        intro a ha
        obtain ⟨inside, arc⟩ := heads a ha
        rcases List.mem_cons.mp inside with rfl | h
        · exact False.elim (back arc)
        · exact ⟨h, arc⟩
      obtain ⟨C,cy,sub,size⟩ := ih (List.nodup_cons.mp nd).2 remain
      exact ⟨C,cy,fun _ h => List.mem_cons_of_mem x (sub h),size⟩

/-- Bookkeeping for `linkCycles`: the path `P` contains all of `D`, and whenever a
vertex of `P` lies outside `D`, the whole of `D` precedes it. -/
def Initial (D P : List V) : Prop :=
  D ⊆ P ∧ ∀ A B z, P = A ++ z :: B → z ∉ D → D ⊆ A

theorem initialSelf {D P : List V} (a : P ⊆ D) (b : D ⊆ P) : Initial D P :=
  ⟨b,fun A B z e h => False.elim (h (a (by rw [e]; simp)))⟩

theorem initialPush {D P : List V} (i : Initial D P) (v : V) : Initial D (P ++ [v]) := by
  refine ⟨fun _ h => List.mem_append.mpr (.inl (i.1 h)),?_⟩
  intro A B z eq nz
  cases B with
  | nil =>
    have : P = A := List.append_inj_left eq (by have := congrArg List.length eq; simp at this; omega)
    exact this ▸ i.1
  | cons b B =>
    obtain ⟨M,t,h⟩ := snoc (b :: B) (by simp)
    rw [h,← List.cons_append,← List.append_assoc] at eq
    exact i.2 A M z (List.append_inj_left eq (by have := congrArg List.length eq; simp at this ⊢; omega)) nz

/-- Two disjoint cycles in a strong graph.  Following a connecting walk from the
exterior cycle `D` to the cycle `C`, while keeping every vertex of `D` on the
current path, yields a simple path with at least `|D| + |C| - 1` arcs. -/
theorem linkCycles {T C D : List V} {a b : V} {W : List V}
    (dc : Cycle E D) (ds : Outside T C D) (cc : Cycle E C) (cs : C ⊆ T)
    (w : Walk E a W b) (ws : W ⊆ T) (bc : b ∈ C)
    (p : ∃ x L, Walk E x L a ∧ (L ++ [a]).Nodup ∧ Outside T C (L ++ [a]) ∧
      Initial D (L ++ [a])) :
    Long E T (D.length + C.length - 1) := by
  induction w with
  | stop =>
    obtain ⟨x,L,_,_,o,_⟩ := p
    exact False.elim (o.2 _ (by simp) bc)
  | @step a z W b e w ih =>
    obtain ⟨x,L,path,nd,out,contains⟩ := p
    have len := cardLE dc.1 contains.1
    simp at len
    by_cases hit : z ∈ C
    · obtain ⟨M,t,q,s,i,k⟩ := rotate E cc hit
      exact mono E (fun _ h => h) (by omega) (splice E path nd out e q s i cs k)
    have zs : z ∈ T := by
      cases w with
      | stop => exact cs bc
      | step => exact ws (by simp)
    apply ih (fun _ h => ws (List.mem_cons_of_mem a h)) bc
    by_cases onD : z ∈ D
    · obtain ⟨u,M,q,n,s,i⟩ := ending E dc onD
      exact ⟨u,M,q,n,⟨fun _ h => ds.1 (s h),fun _ h => ds.2 _ (s h)⟩,initialSelf s i⟩
    by_cases old : z ∈ L ++ [a]
    · rcases List.mem_append.mp old with old|same
      · obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp old
        subst L
        obtain ⟨v,q,r⟩ := splitWalk E (A := A) path
        have vz : v = z := by cases r; rfl
        subst v
        have sub : A ++ [z] ⊆ (A ++ z :: B) ++ [a] := by
          intro t ht
          simp at ht ⊢
          exact ht.elim Or.inl (fun e => .inr (.inl e))
        have dn : (A ++ [z]).Nodup := by
          rw [List.append_assoc] at nd
          obtain ⟨l,_,cross⟩ := List.pairwise_append.mp nd
          apply List.pairwise_append.mpr
          exact ⟨l,by simp,fun u hu t ht => cross u hu t (by simp at ht; simp [ht])⟩
        -- A connector that re-enters its initial cycle is restarted above.
        refine ⟨x,A,q,dn,⟨fun _ h => out.1 (sub h),fun _ h => out.2 _ (sub h)⟩,?_⟩
        rw [List.append_assoc] at contains
        have k := contains.2 A (B ++ [a]) z rfl onD
        apply initialPush
        refine ⟨k,?_⟩
        intro U F t eq nt
        apply contains.2 U (F ++ z :: (B ++ [a])) t _ nt
        simp [eq]
      · have za : z = a := by simpa using same
        subst z
        exact ⟨x,L,path,nd,out,contains⟩
    · obtain ⟨q,n,s⟩ := push E path nd out.1 e zs old
      refine ⟨x,_,q,n,⟨s,?_⟩,initialPush contains z⟩
      intro t ht
      rcases List.mem_append.mp ht with h|h
      · exact out.2 t h
      · exact (show t = z by simpa using h) ▸ hit

/-- A simple path whose last vertex has no out-neighbour off the path contains a
cycle with at least `d + 2` vertices. -/
theorem trappedOriented (ori : Oriented E) {T L : List V} {d : Nat} {x y : V}
    (pos : 0 < d) (dt : MinOut E T d) (w : Walk E x L y)
    (nd : (L ++ [y]).Nodup) (s : (L ++ [y]) ⊆ T)
    (no : ¬ ∃ z ∈ T, E y z ∧ z ∉ (L ++ [y])) :
    ∃ D, Cycle E D ∧ D ⊆ L ++ [y] ∧ d + 2 ≤ D.length := by
  obtain ⟨A,n,l,a⟩ := dt.2 y (s (by simp))
  have ne : A ≠ [] := by intro eq; rw [eq] at l; simp at l; omega
  have heads : ∀ z ∈ A, z ∈ L ∧ E y z := by
    intro z hz
    obtain ⟨zt,e⟩ := a z hz
    have old : z ∈ L ++ [y] := Classical.byContradiction (fun h => no ⟨z,zt,e,h⟩)
    rcases List.mem_append.mp old with m|m
    · exact ⟨m,e⟩
    · have : z = y := by simpa using m
      subst z
      exact False.elim (ori y y e e)
  obtain ⟨D,cy,sub,k⟩ := closePathOriented E ori w nd ne n heads
  exact ⟨D,cy,sub,by omega⟩

/-- The weaker order bound used by the earlier induction. -/
theorem trapped (ori : Oriented E) {T L : List V} {d : Nat} {x y : V}
    (pos : 0 < d) (dt : MinOut E T d) (w : Walk E x L y)
    (nd : (L ++ [y]).Nodup) (s : (L ++ [y]) ⊆ T)
    (no : ¬ ∃ z ∈ T, E y z ∧ z ∉ (L ++ [y])) :
    ∃ D, Cycle E D ∧ D ⊆ L ++ [y] ∧ d + 1 ≤ D.length := by
  obtain ⟨D,cy,sub,size⟩ := trappedOriented E ori pos dt w nd s no
  exact ⟨D,cy,sub,by omega⟩

/-- The escape property holds in every oriented graph.  Together with `extend` this
proves the path-extension lemma. -/
theorem escapeProof (ori : Oriented E) (D₀ : Nat) : Escape E D₀ := by
  intro d _ T C st dt bad lc lo x L y w nd out
  apply Classical.byContradiction
  intro no
  have pos : 0 < d := by
    by_cases h : d = 0
    · exact False.elim (bad ⟨x,L,y,w,nd,out.1,by omega⟩)
    omega
  obtain ⟨D,dc,sub,k⟩ := trapped E ori pos dt w nd out.1 no
  have ds : Outside T C D := ⟨fun _ h => out.1 (sub h),fun _ h => out.2 _ (sub h)⟩
  obtain ⟨a,A,ha⟩ := List.exists_cons_of_ne_nil dc.2.1
  obtain ⟨b,B,hb⟩ := List.exists_cons_of_ne_nil lc.1.2.1
  have ad : a ∈ D := by simp [ha]
  have bc : b ∈ C := by simp [hb]
  obtain ⟨W,q,s⟩ := st a (ds.1 ad) b (lc.2.1 bc)
  obtain ⟨u,M,r,n,i,j⟩ := ending E dc ad
  have p := linkCycles E dc ds lc.1 lc.2.1 q s bc
    ⟨u,M,r,n,⟨fun _ h => ds.1 (i h),fun _ h => ds.2 _ (i h)⟩,initialSelf i j⟩
  exact bad (mono E (fun _ h => h) (by omega) p)

end Thomasse
