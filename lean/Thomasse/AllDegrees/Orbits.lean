import Thomasse.AllDegrees.LargeSystem

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- A directed path with both endpoints available, including singleton paths. -/
structure Path (E : V → V → Prop) where
  first : V
  before : List V
  last : V
  walk : Walk E first before last
  simple : (before ++ [last]).Nodup

def Path.vertices (p : Path E) := p.before ++ [p.last]

theorem walkFirst {x y : V} {L : List V} {E : V → V → Prop} (walk : Walk E x L y) :
    x ∈ L ++ [y] := by cases walk <;> simp

theorem mapWalk {E D : V → V → Prop} {x y : V} {L : List V} (walk : Walk E x L y)
    (arc : ∀ u ∈ L, ∀ v, E u v → D u v) : Walk D x L y := by
  induction walk with
  | stop => exact .stop _
  | step e tail ih =>
    exact .step (arc _ List.mem_cons_self _ e)
      (ih fun z hz v ev => arc z (List.mem_cons_of_mem _ hz) v ev)

private theorem predecessor {f : V → V} {x y : V} {L : List V}
    (walk : Walk (fun u v => f u = v) x L y) {z : V}
    (hz : z ∈ L ++ [y]) (ne : z ≠ x) : ∃ u ∈ L, f u = z := by
  induction walk with
  | stop => simp_all
  | @step x t L y edge _ ih =>
    by_cases zt : z = t
    · exact ⟨x,by simp,edge.trans zt.symm⟩
    obtain ⟨v, hv, e⟩ := ih ((List.mem_cons.mp hz).resolve_left ne) zt
    exact ⟨v,List.mem_cons_of_mem _ hv,e⟩

private theorem successor {f : V → V} {x y : V} {L : List V}
    (walk : Walk (fun u v => f u = v) x L y) {v : V} (hv : v ∈ L) :
    f v ∈ L ++ [y] := by
  induction walk with
  | stop => contradiction
  | @step x t L y e w ih =>
    rcases List.mem_cons.mp hv with h|h
    · exact List.mem_cons_of_mem _ ((congrArg f h).symm ▸ (e.symm ▸ walkFirst w))
    · exact List.mem_cons_of_mem _ (ih h)

structure Orbit (f : V → V) (x : V) where
  path : Path (fun a b => f a = b)
  begins : path.first = x
  closes : f path.last = x

/-- Follow a permutation from x inside a finite invariant set. A first
repetition must be x by uniqueness of predecessors. -/
theorem orbitThrough {f : V → V} (inj : ∀ {x y}, f x = f y → x = y)
    (A : List V) (closed : ∀ x ∈ A, f x ∈ A) {x : V} (hx : x ∈ A) :
    ∃ o : Orbit f x, o.path.vertices ⊆ A := by
  classical
  let P := fun n => ∃ L : List V, ∃ y, Walk (fun a b => f a = b) x L y ∧
    (L ++ [y]).Nodup ∧ (L ++ [y]) ⊆ A ∧ L.length = n
  obtain ⟨_, ⟨L,y,walk,nd,sub,rfl⟩, best⟩ := maximum P A.length
    ⟨0,Nat.zero_le _,[],x,.stop _,by simp,by simpa using hx,rfl⟩
  have fy := closed y (sub (by simp))
  have hit : f y ∈ L ++ [y] := by
    apply Classical.byContradiction
    intro fresh
    obtain ⟨next, simple, subset⟩ := push (fun a b => f a = b) walk nd sub rfl fy fresh
    have bound := best (L ++ [y]).length (cardLE nd sub)
      ⟨L ++ [y],f y,next,simple,subset,rfl⟩
    simp at bound
    omega
  have back : f y = x := by
    apply Classical.byContradiction
    intro no
    obtain ⟨v,hv,ev⟩ := predecessor walk hit no
    exact (List.pairwise_append.mp nd).2.2 v hv y (by simp) (inj ev)
  exact ⟨⟨⟨x,L,y,walk,nd⟩,rfl,back⟩,sub⟩

namespace Orbit
variable {f : V → V} {x : V} (o : Orbit f x)

theorem contains : x ∈ o.path.vertices :=
  (congrArg (fun v => v ∈ o.path.vertices) o.begins).mp (walkFirst o.path.walk)

theorem prev {z : V} (hz : z ∈ o.path.vertices) : ∃ u ∈ o.path.vertices, f u = z := by
  by_cases same : z = x
  · exact ⟨o.path.last, by simp [Path.vertices], o.closes.trans same.symm⟩
  obtain ⟨u,hu,h⟩ := predecessor o.path.walk hz (fun h => same (h.trans o.begins))
  exact ⟨u,List.mem_append_left _ hu,h⟩

theorem closed {z : V} (hz : z ∈ o.path.vertices) : f z ∈ o.path.vertices := by
  rcases List.mem_append.mp hz with h|h
  · exact successor o.path.walk h
  · have eq : z = o.path.last := by simpa using h
    rw [eq,o.closes]
    exact o.contains

theorem realCycle {E : V → V → Prop} (real : ∀ u ∈ o.path.vertices, E u (f u)) :
    Cycle E o.path.vertices := by
  refine ⟨o.path.simple, List.ne_nil_of_mem o.contains, o.path.first, ?_⟩
  have walk := mapWalk o.path.walk (D := E) (fun u hu v ev =>
    ev ▸ real u (List.mem_append_left _ hu))
  have arc := real o.path.last (by simp [Path.vertices])
  have closing : E o.path.last o.path.first :=
    (congrArg (E o.path.last) (o.closes.trans o.begins.symm)).mp arc
  exact join E walk (.step closing (.stop _))

end Orbit

private theorem remainingClosed {f : V → V} (inj : ∀ {x y}, f x = f y → x = y)
    {x : V} (o : Orbit f x) (A : List V) (closed : ∀ v ∈ A, f v ∈ A) :
    ∀ v ∈ select A (fun u => u ∉ o.path.vertices),
      f v ∈ select A (fun u => u ∉ o.path.vertices) := by
  intro v hv
  obtain ⟨va,no⟩ := mem_select.mp hv
  refine mem_select.mpr ⟨closed v va,?_⟩
  intro inside
  obtain ⟨t,ht,eq⟩ := o.prev inside
  exact no (inj eq ▸ ht)

/-- A permutation all of whose edges are actual arcs partitions its
finite invariant set into disjoint directed cycles. -/
theorem cyclePartition {f : V → V} (inj : ∀ {x y}, f x = f y → x = y)
    (A : List V) (closed : ∀ v ∈ A, f v ∈ A) (real : ∀ x ∈ A, E x (f x)) :
    ∃ cycles : List (List V), (∀ C ∈ cycles, Cycle E C) ∧ cycles.flatten.Nodup ∧
      ∀ x, x ∈ cycles.flatten ↔ x ∈ A := by
  classical
  suffices go : ∀ n (A : List V), A.length ≤ n → (∀ v ∈ A, f v ∈ A) →
      (∀ x ∈ A, E x (f x)) → ∃ cycles : List (List V),
      (∀ C ∈ cycles, Cycle E C) ∧ cycles.flatten.Nodup ∧
      ∀ x, x ∈ cycles.flatten ↔ x ∈ A from go _ A (Nat.le_refl _) closed real
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A size cl re
    by_cases empty : A = []
    · subst A; exact ⟨[],by simp,by simp,by simp⟩
    obtain ⟨x,t,h⟩ := List.exists_cons_of_ne_nil empty
    have xa : x ∈ A := by simp [h]
    obtain ⟨o,sub⟩ := orbitThrough inj A cl xa
    let rem := select A (fun y => y ∉ o.path.vertices)
    have small : rem.length < n := by
      have pos := List.length_pos_of_mem (mem_select.mpr ⟨xa,o.contains⟩ :
        x ∈ select A (fun y => y ∈ o.path.vertices))
      have sizes := select_split A (fun y => y ∈ o.path.vertices)
      dsimp [rem]
      omega
    obtain ⟨cs,good,nd,covers⟩ := ih _ small rem (Nat.le_refl _)
      (remainingClosed inj o A cl) (fun z hz => re z (mem_select.mp hz).1)
    refine ⟨o.path.vertices :: cs, ?_, ?_, ?_⟩
    · intro C hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact o.realCycle (fun v hv => re v (sub hv))
      · exact good C hc
    · apply List.pairwise_append.mpr
      exact ⟨o.path.simple, nd, fun a ha b hb eq =>
        (mem_select.mp ((covers b).mp hb)).2 (eq ▸ ha)⟩
    · intro v
      simp only [List.flatten_cons,List.mem_append,covers,rem,mem_select]
      by_cases inside : v ∈ o.path.vertices
      · simp [inside, sub inside]
      · simp [inside]

/-- A path and any number of disjoint cycles. Their order is the length of
the indicated support list. -/
structure Packing (E : V → V → Prop) where
  path : Path E
  spares : List (List V)
  cycles : ∀ C ∈ spares, Cycle E C
  simple : (path.vertices ++ spares.flatten).Nodup

def Packing.support (p : Packing E) := p.path.vertices ++ p.spares.flatten

theorem System.packing {W : List V} (c : System E W) :
    ∃ pack : Packing E, pack.path.first = c.start ∧ pack.path.last = c.last ∧
      ∀ x, x ∈ pack.support ↔ x ∈ W := by
  classical
  obtain ⟨o,os⟩ := orbitThrough c.inj W (fun _ h => c.succ_mem h) c.start_mem
  have eq : o.path.last = c.last := c.inj o.closes
  let p : Path E := ⟨o.path.first,o.path.before,o.path.last,mapWalk o.path.walk (by
    intro z hz y edge
    apply edge ▸ c.arc z (os (List.mem_append_left _ hz))
    intro no
    exact (List.pairwise_append.mp o.path.simple).2.2 z hz o.path.last (by simp)
      (no.trans eq.symm)),o.path.simple⟩
  let A := select W (fun z => z ∉ o.path.vertices)
  obtain ⟨cs,cy,nd,mem⟩ := cyclePartition (E := E) c.inj A
    (remainingClosed c.inj o W fun _ h => c.succ_mem h) (by
      intro v hv
      obtain ⟨vw,no⟩ := mem_select.mp hv
      apply c.arc v vw
      intro ve
      exact no ((ve.trans eq.symm) ▸ (by simp [Path.vertices] : o.path.last ∈ o.path.vertices)))
  let pack : Packing E := ⟨p,cs,cy,List.pairwise_append.mpr ⟨o.path.simple,nd,
    fun a ha b hb e => (mem_select.mp ((mem b).mp hb)).2 (e ▸ ha)⟩⟩
  refine ⟨pack,o.begins,eq,?_⟩
  intro v
  change v ∈ o.path.vertices ++ cs.flatten ↔ v ∈ W
  simp only [List.mem_append,mem,A,mem_select]
  by_cases inside : v ∈ o.path.vertices
  · simp [inside, os inside]
  · simp [inside]

/-- The large-system lemma stated directly in simple paths and cycles. -/
theorem largePacking (ori : Oriented E) {T : List V} {d : Nat} (deg : MinOut E T d) :
    ∃ p : Packing E, p.support ⊆ T ∧ 2*d < p.support.length := by
  obtain ⟨W,nd,sub,⟨c⟩,size⟩ := largeSystem ori deg
  obtain ⟨p,_,_,mem⟩ := c.packing
  exact ⟨p, fun x hx => sub ((mem x).mp hx),
    Nat.lt_of_lt_of_le size (cardLE nd fun {x} hx => (mem x).mpr hx)⟩

end Thomasse.AllDegrees
