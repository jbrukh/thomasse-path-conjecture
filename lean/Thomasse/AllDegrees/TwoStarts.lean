import Thomasse.AllDegrees.Support

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem Path.close (p : Path E) (edge : E p.last p.first) : Cycle E p.vertices :=
  ⟨p.simple,List.ne_nil_of_mem (walkFirst p.walk),p.first,join E p.walk (.step edge (.stop _))⟩

namespace Packing
variable (p : Packing E)

/-- Prepend a disjoint path to the existing path, retaining its end. -/
def prepend (q : Path E) (edge : E q.last p.path.first)
    (away : ∀ x ∈ q.vertices, x ∉ p.support) : Packing E where
  path := q.append p.path edge (fun x hx hp => away x hx (p.path_subset hp))
  spares := p.spares
  cycles := p.cycles
  simple := by
    rw [Path.vertices_append,List.append_assoc]
    exact List.pairwise_append.mpr ⟨q.simple,p.simple,
      fun x hx y hy e => away x hx (e ▸ hy)⟩

@[simp] theorem support_prepend (q : Path E) (edge away) :
    (p.prepend q edge away).support = q.vertices ++ p.support := by
  simp [prepend,support,List.append_assoc]

end Packing

/-- A witness for an end w attainable from a set of starts in a legal
system covering exactly W. The vertex order in a support list is irrelevant. -/
def Attainable (E : V → V → Prop) (W : List V) (a : Nat) (starts : V → Prop) (w : V) : Prop :=
  ∃ p : Packing E, (∀ x, x ∈ p.support ↔ x ∈ W) ∧
    p.GirthAtLeast (a+1) ∧ starts p.path.first ∧ p.path.last = w

/-- With a long pinned path, its first vertex and the other first vertex
are both possible starts for a system ending at the same free end. -/
theorem longPinStarts (p : Packing E) (K : Path E) {a : Nat}
    (legal : p.GirthAtLeast (a+1)) (order : a < K.vertices.length)
    (apart : ∀ x ∈ K.vertices, x ∉ p.support)
    (self : E K.last K.first) (cross : E K.last p.path.first) :
    let W := K.vertices ++ p.support
    Attainable E W a (· = K.first) p.path.last ∧
      Attainable E W a (· = p.path.first) p.path.last := by
  dsimp only
  let joined := p.prepend K cross apart
  have cover : joined.support = K.vertices ++ p.support := p.support_prepend ..
  refine ⟨⟨joined,fun _ => cover ▸ Iff.rfl,legal,rfl,rfl⟩,?_⟩
  let closed := p.addCycles [K.vertices] (by simpa using K.close self)
    (by simpa using K.simple) (by
      intro x hx hk
      exact apart x (by simpa using hk) hx)
  refine ⟨closed,?_,?_,rfl,rfl⟩
  · intro x
    simp [closed,or_comm]
  · intro C h
    rcases List.mem_append.mp h with hp|hk
    · exact legal _ hp
    · have eq : C = K.vertices := by simpa using hk
      simpa [eq] using order

/-- The short pinned path is split immediately before the marked vertex.
Both orders of the pieces produce paths on the very same support; the
second start is the marked vertex, which can differ from the free-path root. -/
theorem shortPinStarts (p : Packing E) (K₁ K₂ : Path E) {a : Nat}
    (legal : p.GirthAtLeast (a+1))
    (away₁ : ∀ x ∈ K₁.vertices, x ∉ p.support) (away₂ : ∀ x ∈ K₂.vertices, x ∉ p.support)
    (disjoint : ∀ x ∈ K₁.vertices, x ∉ K₂.vertices)
    (forward : E K₁.last K₂.first) (wrap : E K₂.last K₁.first)
    (from₁ : E K₁.last p.path.first) (from₂ : E K₂.last p.path.first) :
    let W := K₁.vertices ++ K₂.vertices ++ p.support
    Attainable E W a (· = K₁.first) p.path.last ∧
      Attainable E W a (· = K₂.first) p.path.last := by
  dsimp only
  have order (A B : Path E) (awayA : ∀ x ∈ A.vertices, x ∉ p.support)
      (awayB : ∀ x ∈ B.vertices, x ∉ p.support)
      (ab : ∀ x ∈ A.vertices, x ∉ B.vertices) (edge : E A.last B.first)
      (endEdge : E B.last p.path.first) :
      Attainable E (A.vertices ++ B.vertices ++ p.support) a (· = A.first) p.path.last := by
    let tail := p.prepend B endEdge awayB
    let result := tail.prepend A edge (by
      intro x hx hy
      rw [show tail.support = B.vertices ++ p.support from p.support_prepend ..] at hy
      exact (List.mem_append.mp hy).elim (ab x hx) (awayA x hx))
    exact ⟨result,fun _ => by simp [result,tail,List.append_assoc],legal,rfl,rfl⟩
  refine ⟨order K₁ K₂ away₁ away₂ disjoint forward from₂,?_⟩
  obtain ⟨q,covered,rest⟩ := order K₂ K₁ away₂ away₁ (fun x hx hy => disjoint x hy hx) wrap from₁
  exact ⟨q, fun x => (covered x).trans (by simp [or_comm,or_left_comm,or_assoc]),rest⟩

/-- If the system has a sufficiently short free path, replacing it by
one reserved cycle yields a larger legal system and violates the ceiling. -/
theorem ReservedSupport.pathLower {T : List V} {d a : Nat} (s : ReservedSupport E T d a)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    (q : Packing E) (mem : ∀ x, x ∈ q.support ↔ x ∈ s.p.support)
    (legal : q.GirthAtLeast (a+1)) :
    s.p.support.length + a ≤ 2*d + q.path.vertices.length := by
  obtain ⟨C,R,eq⟩ := List.exists_cons_of_ne_nil s.nonempty
  have cf : C ∈ s.F := by simp [eq]
  obtain ⟨cy,order⟩ := s.cycles C cf
  obtain ⟨y,ys,he⟩ := List.exists_cons_of_ne_nil cy.2.1
  obtain ⟨L,z,walk,nd,sub,len⟩ := rotate E cy (by simp [he] : y ∈ C)
  let p : Path E := ⟨y,L,z,walk,nd⟩
  have inc : p.vertices ⊆ s.F.flatten := fun _ hx => List.mem_flatten.mpr ⟨C,cf,sub hx⟩
  let joined : Packing E := ⟨p,q.spares,q.cycles,List.pairwise_append.mpr
    ⟨nd,(List.pairwise_append.mp q.simple).2.1,by
      intro x hx v hv ev
      exact s.avoids v ((mem v).mp (List.mem_append_right _ hv)) (ev ▸ inc hx)⟩⟩
  have bound := cap joined (by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact s.internal (inc h)
    · exact s.sub ((mem x).mp (List.mem_append_right _ h))) legal
  have same := cardLE s.p.simple (B := q.support) (fun {x} h => (mem x).mpr h)
  change (p.vertices ++ q.spares.flatten).length ≤ 2*d at bound
  simp only [Packing.support,List.length_append,Path.vertices,List.length_singleton,p] at bound same ⊢
  omega

end Thomasse.AllDegrees
