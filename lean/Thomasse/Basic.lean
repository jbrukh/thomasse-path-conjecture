import Std

/-!
# Basic definitions: oriented graphs, walks, paths and cycles

A graph is presented by an ambient vertex type `V`, an arc relation
`E : V → V → Prop` and a finite list of vertices.  Induced subgraphs restrict the
vertex list and keep the relation.  All lengths count arcs.

* `Oriented E`    : no loops and no pair of opposite arcs.
* `MinOut E S d`  : `S` is nonempty and every vertex of `S` has at least `d`
                    distinct out-neighbours inside `S`.
* `Walk E x L y`  : a walk from `x` to `y`; `L` lists every vertex except the final `y`.
* `Long E S n`    : `S` contains a simple directed path with at least `n` arcs.
* `Strong E S`    : `S` is strongly connected by walks inside `S`.
* `Cycle E C`     : `C` lists the vertices of a simple directed cycle, once each.
* `Longest E S C` : `C` is a longest cycle among those contained in `S`.
* `Outside S C H` : `H ⊆ S` avoids `C`.

The module also contains the elementary walk surgery used everywhere else
(`join`, `splice`, `splitWalk`, `rotate`, `ending`, `push`) and the counting
principle `cardLE`.
-/
namespace Thomasse
universe u
variable {V : Type u} (E : V → V → Prop)

/-- An oriented graph: an arc `x → y` excludes the arc `y → x`.  In particular
there are no loops. -/
def Oriented : Prop := ∀ x y, E x y → ¬ E y x

/-- Minimum out-degree at least `d` on the nonempty vertex list `S`: every vertex of
`S` has a duplicate-free list of at least `d` out-neighbours inside `S`. -/
def MinOut (S : List V) (d : Nat) : Prop :=
  S ≠ [] ∧ ∀ x ∈ S, ∃ L : List V, L.Nodup ∧ d ≤ L.length ∧
    ∀ y ∈ L, y ∈ S ∧ E x y

/-- `Walk E x L y` is a directed walk that visits the vertices of `L` in order,
starting at `x`, and then ends at `y`.  It has `L.length` arcs. -/
inductive Walk : V → List V → V → Prop where
  | stop (x) : Walk x [] x
  | step {x z L y} : E x z → Walk z L y → Walk x (x :: L) y

/-- Concatenation of walks. -/
theorem join {x y z : V} {L M : List V}
    (p : Walk E x L y) (q : Walk E y M z) : Walk E x (L ++ M) z := by
  induction p with
  | stop => exact q
  | step e _ ih => exact .step e (ih q)

/-- `S` contains a simple directed path with at least `n` arcs: the vertex list
`L ++ [y]` has no repetition and lies in `S`. -/
def Long (S : List V) (n : Nat) : Prop :=
  ∃ x L y, Walk E x L y ∧ (L ++ [y]).Nodup ∧
    (L ++ [y]) ⊆ S ∧ n ≤ L.length

/-- Strong connectivity of the vertex list `S`: any two of its vertices are joined by
a walk inside `S`. -/
def Strong (S : List V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ L, Walk E x L y ∧ L ⊆ S

/-- A simple directed cycle, given by its duplicate-free nonempty vertex list `C`
and a closed walk through exactly these vertices. -/
def Cycle (C : List V) : Prop :=
  C.Nodup ∧ C ≠ [] ∧ ∃ x, Walk E x C x

/-- `C` is a longest directed cycle contained in `S`. -/
def Longest (S C : List V) : Prop :=
  Cycle E C ∧ C ⊆ S ∧ ∀ D, Cycle E D → D ⊆ S → D.length ≤ C.length

/-- The list `H` lies in `S` and avoids the cycle `C`: it lies in the exterior of
`C`. -/
def Outside (S C H : List V) : Prop :=
  H ⊆ S ∧ ∀ x ∈ H, x ∉ C

/-- Monotonicity of `Long` in the vertex set and in the length. -/
theorem mono {S T : List V} {a b : Nat} (sub : T ⊆ S)
    (le : a ≤ b) (h : Long E T b) : Long E S a := by
  obtain ⟨x,L,y,w,nd,mem,len⟩ := h
  exact ⟨x,L,y,w,nd,(fun _ h => sub (mem h)),Nat.le_trans le len⟩

/-- Core of the path-extension lemma: a simple path outside `C` whose last vertex
sends an arc into `C` continues once around the whole cycle. -/
theorem splice {S C : List V} {x y z t : V} {L M : List V}
    (p : Walk E x L y) (nd : (L ++ [y]).Nodup)
    (out : Outside S C (L ++ [y])) (exit : E y z)
    (q : Walk E z M t) (simple : (M ++ [t]).Nodup)
    (inside : (M ++ [t]) ⊆ C) (sub : C ⊆ S)
    (size : M.length + 1 = C.length) :
    Long E S (L.length + C.length) := by
  refine ⟨x, L ++ y :: M, t, join E p (.step exit q), ?_, ?_, ?_⟩
  · rw [show (L ++ y :: M) ++ [t] = (L ++ [y]) ++ (M ++ [t]) by simp]
    apply List.pairwise_append.mpr
    refine ⟨nd, simple, ?_⟩
    intro a ha b hb eq
    exact out.2 a ha (eq ▸ inside hb)
  · intro a ha
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with (ha | ha | ha) | ha
    · exact out.1 (by simp [ha])
    · exact out.1 (by simp [ha])
    · exact sub (inside (by simp [ha]))
    · exact sub (inside (by simp [ha]))
  · simp [size]

/-- A nonempty list has a last element. -/
theorem snoc (L : List V) (hn : L ≠ []) : ∃ M t, L = M ++ [t] := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    by_cases h : L = []
    · exact ⟨[],a,by simp [h]⟩
    obtain ⟨M,t,e⟩ := ih h
    exact ⟨a :: M,t,by simp [e]⟩

/-- Split a walk at a prefix of its vertex list. -/
theorem splitWalk {x y : V} {A B : List V} (w : Walk E x (A ++ B) y) :
    ∃ z, Walk E x A z ∧ Walk E z B y := by
  induction A generalizing x with
  | nil => exact ⟨x,.stop x,w⟩
  | cons a A ih =>
    cases w with
    | step e p =>
      obtain ⟨z,q,r⟩ := ih p
      exact ⟨z,.step e q,r⟩

/-- A cycle can be opened at any of its vertices: this gives a simple path through
all vertices of the cycle starting at that vertex. -/
theorem rotate {C : List V} {z : V} (cy : Cycle E C) (hz : z ∈ C) :
    ∃ M t, Walk E z M t ∧ (M ++ [t]).Nodup ∧
      (M ++ [t]) ⊆ C ∧ M.length + 1 = C.length := by
  obtain ⟨nd,_,x,w⟩ := cy
  obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp hz
  subst C
  obtain ⟨u,p,q⟩ := splitWalk E (A := A) w
  have uz : u = z := by cases q; rfl
  subst u
  have loop := join E q p
  obtain ⟨M,t,eq⟩ : ∃ M t, (z :: B) ++ A = M ++ [t] := by
    exact snoc ((z :: B) ++ A) (by simp)
  rw [eq] at loop
  obtain ⟨v,r,s⟩ := splitWalk E (A := M) loop
  have vt : v = t := by cases s; rfl
  subst v
  refine ⟨M,t,r,?_,?_,?_⟩
  · rw [← eq]
    obtain ⟨l,h,cross⟩ := List.pairwise_append.mp nd
    exact List.pairwise_append.mpr ⟨h,l,fun a ha b hb => Ne.symm (cross b hb a ha)⟩
  · rw [← eq]
    intro a ha
    exact List.mem_append.mpr (List.mem_append.mp ha).symm
  · have := congrArg List.length eq
    simp at this ⊢
    omega

/-- Pigeonhole principle: a duplicate-free list contained in another list is no
longer than it. -/
theorem cardLE {A B : List V} (nd : A.Nodup) (inc : A ⊆ B) :
    A.length ≤ B.length := by
  classical
  induction A generalizing B with
  | nil => simp
  | cons x A ih =>
    obtain ⟨fresh,n⟩ := List.nodup_cons.mp nd
    have mem : x ∈ B := inc (by simp)
    have lt := ih (B := B.erase x) n (by
      intro y hy
      have ne : y ≠ x := by intro eq; exact fresh (eq ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (inc (by simp [hy])))
    rw [List.length_erase_of_mem mem] at lt
    have : B.length > 0 := List.length_pos_of_mem mem
    simp; omega

/-- A cycle can be opened so as to END at any prescribed vertex, as a simple path
through all vertices of the cycle. -/
theorem ending {C : List V} (cy : Cycle E C) {x : V} (m : x ∈ C) :
    ∃ z M, Walk E z M x ∧ (M ++ [x]).Nodup ∧
      (M ++ [x]) ⊆ C ∧ C ⊆ M ++ [x] := by
  obtain ⟨nd,_,y,w⟩ := cy
  obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp m
  subst C
  obtain ⟨v,p,q⟩ := splitWalk E (A := A) w
  cases q with
  | @step _ z _ _ e r =>
    refine ⟨z,B ++ A,join E r p,?_,?_,?_⟩
    · obtain ⟨a,b,c⟩ := List.pairwise_append.mp nd
      obtain ⟨xb,b⟩ := List.nodup_cons.mp b
      apply List.pairwise_append.mpr
      refine ⟨List.pairwise_append.mpr ⟨b,a,?_⟩,by simp,?_⟩
      · exact fun u hu t ht => Ne.symm (c t ht u (by simp [hu]))
      intro u hu t ht eq
      have ux : u = x := eq.trans (by simpa using ht)
      rw [ux] at hu
      rcases List.mem_append.mp hu with h|h
      · exact xb h
      · exact c x h x (by simp) rfl
    · intro a ha
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
      first | exact ha.elim (fun h => h.elim (fun b => .inr (.inr b)) .inl) (fun h => .inr (.inl h)) | exact ha.elim (fun h => .inl (.inr h)) (fun h => h.elim .inr (fun b => .inl (.inl b)))
    · intro a ha
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at *
      first | exact ha.elim (fun h => h.elim (fun b => .inr (.inr b)) .inl) (fun h => .inr (.inl h)) | exact ha.elim (fun h => .inl (.inr h)) (fun h => h.elim .inr (fun b => .inl (.inl b)))

/-- Append one fresh out-neighbour to a simple path. -/
theorem push {x y z : V} {L S : List V} (w : Walk E x L y)
    (nd : (L ++ [y]).Nodup) (s : (L ++ [y]) ⊆ S)
    (e : E y z) (zs : z ∈ S) (fresh : z ∉ L ++ [y]) :
    Walk E x (L ++ [y]) z ∧ ((L ++ [y]) ++ [z]).Nodup ∧
      ((L ++ [y]) ++ [z]) ⊆ S := by
  refine ⟨join E w (.step e (.stop z)),List.pairwise_append.mpr ⟨nd,by simp,?_⟩,?_⟩
  · intro a ha b hb eq
    exact fresh ((eq.trans (by simpa using hb : b = z)) ▸ ha)
  · intro a ha
    rcases List.mem_append.mp ha with m|m
    · exact s m
    · exact (show a = z by simpa using m) ▸ zs

end Thomasse
