import Thomasse.AllDegrees.Edges

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem steps_split (A B : List V) (z : V) :
    steps (A ++ B) z = steps A (B.headD z) ++ steps B z := by
  induction A with
  | nil => rfl
  | cons x A ih => cases A <;> simp_all [steps]

/-- Split at the actual incoming arc of a nonroot head. -/
theorem splitEdge {x z v y : V} {L : List V} (walk : Walk E x L z)
    (edge : (v,y) ∈ steps L z) :
    ∃ A B, L = A ++ v :: B ∧ Walk E x A v ∧ Walk E y B z := by
  induction walk with
  | stop => contradiction
  | @step x u L z ex tail ih =>
    rcases List.mem_cons.mp edge with eq|old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨[],L,rfl,.stop _,(walkHead tail).symm ▸ tail⟩
    · obtain ⟨A,B,h,left,right⟩ := ih old
      exact ⟨x :: A,B,congrArg (List.cons x) h,.step ex left,right⟩

structure Cut (p : Path E) (v y : V) where
  left : Path E
  right : Path E
  first : left.first = p.first
  tail : left.last = v
  head : right.first = y
  last : right.last = p.last
  vertices : p.vertices = left.vertices ++ right.vertices
  edges : p.edges = left.edges ++ (v,y) :: right.edges

theorem cutPath (p : Path E) {v y : V} (ev : (v,y) ∈ p.edges) : Nonempty (Cut p v y) := by
  obtain ⟨A,B,eq,w₁,w₂⟩ := splitEdge p.walk ev
  have vtx : p.vertices = (A ++ [v]) ++ (B ++ [p.last]) := by simp [Path.vertices,eq]
  have nd := List.pairwise_append.mp ((congrArg List.Nodup vtx).mp p.simple)
  let left : Path E := ⟨p.first,A,v,w₁,nd.1⟩
  let right : Path E := ⟨y,B,p.last,w₂,nd.2.1⟩
  refine ⟨⟨left,right,rfl,rfl,rfl,rfl,vtx,?_⟩⟩
  change steps p.before p.last = steps A v ++ (v,y) :: steps B p.last
  rw [eq,steps_join,walkHead w₂]

/-- Opening a directed cycle at a specified edge retains every other
successor. This also specifies the last vertex of the opening. -/
theorem cutCycle {C : List V} (cy : Cycle E C) {v y : V} (ev : (v,y) ∈ cycleEdges C) :
    ∃ q : Path E, q.first = y ∧ q.last = v ∧ q.vertices.Perm C ∧
      (q.edges ++ [(v,y)]).Perm (cycleEdges C) := by
  obtain ⟨simple,ne,x,walk⟩ := cy
  have same : cycleEdges C = steps C x := by cases walk <;> rfl
  obtain ⟨A,B,eq,w₁,w₂⟩ := splitEdge walk (same ▸ ev)
  have perm : ((B ++ A) ++ [v]).Perm C := by
    rw [eq,List.append_assoc]
    exact (List.perm_append_comm (l₁ := B) (l₂ := A ++ [v])).trans (by simp)
  let q : Path E := ⟨y,B++A,v,join E w₂ w₁,perm.nodup_iff.mpr simple⟩
  refine ⟨q,rfl,rfl,perm,?_⟩
  change (steps (B++A) v ++ [(v,y)]).Perm (cycleEdges C)
  rw [same,eq,steps_join,walkHead w₂,steps_split,walkHead w₁]
  rw [List.append_assoc]
  exact (List.perm_append_comm (l₁ := steps B x) (l₂ := steps A v ++ [(v,y)])).trans (by simp)

theorem Packing.next_congr {p q : Packing E} {x : V}
    (same : ∀ y, (x,y) ∈ p.edges ↔ (x,y) ∈ q.edges) : p.next x = q.next x := by
  cases e : p.next x with
  | none =>
    cases g : q.next x with
    | none => rfl
    | some y => have h := p.next_iff.mpr ((same y).mpr (q.next_iff.mp g)); simp_all
  | some y => exact (q.next_iff.mpr ((same y).mp (p.next_iff.mp e))).symm

/-- If a head lies on the free path, redirect its incoming edge from the
free end. The old suffix closes to a spare cycle, the old incoming tail
becomes the new end, and all other assignments are identical. -/
theorem detachSuffix (p : Packing E) {v y : V} (cut : Cut p.path v y) (edge : E p.path.last y) :
    ∃ q : Packing E, q.path = cut.left ∧ q.spares = cut.right.vertices :: p.spares ∧
      q.support = p.support ∧ ∀ x, x ≠ v → x ≠ p.path.last → q.next x = p.next x := by
  have closes : E cut.right.last cut.right.first := by rw [cut.last,cut.head]; exact edge
  let q : Packing E := ⟨cut.left,cut.right.vertices :: p.spares,by
    intro C h
    rcases List.mem_cons.mp h with rfl|h
    · exact cut.right.close closes
    · exact p.cycles C h,by
    simp only [List.flatten_cons,← List.append_assoc,← cut.vertices]
    exact p.simple⟩
  refine ⟨q,rfl,rfl,by simp [q,Packing.support,cut.vertices,List.append_assoc],?_⟩
  intro x xv xw
  apply Packing.next_congr
  intro t
  change (x,t) ∈ cut.left.edges ++ spareEdges (cut.right.vertices :: p.spares) ↔
    (x,t) ∈ p.path.edges ++ spareEdges p.spares
  simp [cut.edges,spareEdges,pathCycleEdges,cut.last,cut.head,xv,xw,or_assoc]

/-- If a head lies on a spare cycle, redirect the specified incoming edge
to open and attach the cycle, releasing the old predecessor. -/
theorem openSpare (p : Packing E) {C : List V} (hc : C ∈ p.spares) {v y : V}
    (incoming : (v,y) ∈ cycleEdges C) (edge : E p.path.last y) :
    ∃ q : Packing E, q.path.first = p.path.first ∧ q.path.last = v ∧
      p.spares.Perm (C :: q.spares) ∧ (q.path.vertices.length = p.path.vertices.length + C.length ∧
        ∃ tail, q.path.vertices = p.path.vertices ++ tail) ∧
      (∀ x, x ∈ q.support ↔ x ∈ p.support) ∧
      ∀ x, x ≠ v → x ≠ p.path.last → q.next x = p.next x := by
  obtain ⟨piece,head,tail,nodes,edges⟩ := cutCycle (p.cycles _ hc) incoming
  obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp hc
  let cs := A ++ B
  have perm : p.spares.Perm (C::cs) := eq ▸ List.perm_middle
  have old := (List.Perm.append_left p.path.vertices perm.flatten).nodup_iff.mp p.simple
  obtain ⟨_,spareNd,apart⟩ := List.pairwise_append.mp old
  have remNd := List.pairwise_append.mp spareNd
  let np := p.path.append piece (head ▸ edge) (by
    intro x hx hm
    exact apart x hx x (List.mem_append_left _ (nodes.mem_iff.mp hm)) rfl)
  have nverts : np.vertices = p.path.vertices ++ piece.vertices := p.path.vertices_append ..
  let q : Packing E := ⟨np,cs,fun D hd => p.cycles D (perm.mem_iff.mpr (List.mem_cons_of_mem _ hd)),
    List.pairwise_append.mpr ⟨np.simple,remNd.2.1,by
      intro a ha b hb h
      rw [nverts] at ha
      rcases List.mem_append.mp ha with old|new
      · exact apart a old b (List.mem_append_right C hb) h
      · exact remNd.2.2 a (nodes.mem_iff.mp new) b hb h⟩⟩
  refine ⟨q,rfl,tail,perm,?_,?_,?_⟩
  · refine ⟨?_,piece.vertices,nverts⟩
    change np.vertices.length = _
    rw [nverts,List.length_append,nodes.length_eq]
  · intro x
    change x ∈ np.vertices ++ cs.flatten ↔ x ∈ p.path.vertices ++ p.spares.flatten
    rw [nverts,(List.Perm.append_left p.path.vertices perm.flatten).mem_iff]
    simp only [List.mem_append,List.flatten_cons,nodes.mem_iff,or_assoc]
  · intro x xv xw
    apply Packing.next_congr
    intro t
    have rest : (x,t) ∈ spareEdges p.spares ↔ (x,t) ∈ cycleEdges C ∨ (x,t) ∈ spareEdges cs := by
      change (_ ∈ p.spares.flatMap cycleEdges) ↔ _
      simp only [List.mem_flatMap,spareEdges]
      simp only [perm.mem_iff,List.mem_cons]
      constructor
      · rintro ⟨D,(rfl|h),pair⟩
        · exact Or.inl pair
        · exact Or.inr ⟨D,h,pair⟩
      · rintro (h|⟨D,hd,h⟩)
        · exact ⟨C,.inl rfl,h⟩
        · exact ⟨D,.inr hd,h⟩
    have changed : (x,t) ∈ piece.edges ↔ (x,t) ∈ cycleEdges C := by
      simpa [xv] using (edges.mem_iff (a := (x,t)))
    change (x,t) ∈ np.edges ++ spareEdges cs ↔ (x,t) ∈ p.path.edges ++ spareEdges p.spares
    simp [np,rest,head,xw,changed,or_assoc]

theorem Packing.endBlank (p : Packing E) : p.next p.path.last = none := by
  cases h : p.next p.path.last with
  | none => rfl
  | some y =>
    have no := (List.nodup_cons.mp (p.edgeTails.nodup_iff.mpr p.simple)).1
    exact False.elim (no (List.mem_map.mpr ⟨_,p.next_iff.mp h,rfl⟩))

theorem Path.rootList (p : Path E) : p.vertices = p.first :: p.edges.map Prod.snd := by
  have h := heads_steps p.before p.last
  rw [walkHead p.walk] at h
  exact h.symm

abbrev OnSupport (E : V → V → Prop) (W : List V) (root : V) (a : Nat) :=
  {p : Packing E // p.path.first = root ∧ (∀ x, x ∈ p.support ↔ x ∈ W) ∧ p.GirthAtLeast (a+1)}

noncomputable def legalEnds (E : V → V → Prop) (W : List V) (root : V) (a : Nat) :
    EndFamily V (OnSupport E W root a) := packingFamily E W root (fun p => p.GirthAtLeast (a+1))

end Thomasse.AllDegrees
