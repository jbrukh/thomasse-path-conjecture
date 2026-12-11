import Thomasse.AllDegrees.CommonRoot

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop} {W : List V} {a : Nat} {α β : V} {Y : V → Prop}

/-- Two fixed roots, a free path, a pinned path and the spare cycles.
The pinned end sends arcs to both starts. -/
structure Pinned (E : V → V → Prop) (W : List V) (a : Nat) (α β : V) where
  H : Packing E
  K : Path E
  apart : ∀ x ∈ K.vertices, x ∉ H.support
  covers : ∀ x, x ∈ K.vertices ++ H.support ↔ x ∈ W
  legal : H.GirthAtLeast (a+1)
  roots : (K.first = α ∧ H.path.first = β) ∨ (K.first = β ∧ H.path.first = α)
  toK : E K.last K.first
  toH : E K.last H.path.first

namespace Pinned
variable (p : Pinned E W a α β)

theorem roots_ne : p.K.first ≠ p.H.path.first := by
  intro eq
  exact p.apart p.K.first (walkFirst p.K.walk) (eq ▸ p.H.path_subset (walkFirst p.H.path.walk))

theorem rootEq (x : V) : x = p.K.first ∨ x = p.H.path.first ↔ x = α ∨ x = β := by
  rcases p.roots with ⟨e,f⟩|⟨e,f⟩ <;> simp [e,f,or_comm]

theorem nodes : (p.K.vertices ++ p.H.support).Nodup :=
  List.pairwise_append.mpr ⟨p.K.simple,p.H.simple,fun x hx _ hy e => p.apart x hx (e ▸ hy)⟩

/-- Either K can be closed, or a cut in K supplies the alternative
entrance from Y. This property is needed only for the two-cut lemma. -/
def certificate (exits : V → Prop) : Prop :=
  a < p.K.vertices.length ∨ (p.K.first = α ∧
    ∃ j γ, (j,γ) ∈ p.K.edges ∧ exits γ ∧ E j β)

def allowed (q : Pinned E W a α β) : Prop :=
  q.K.last = p.K.last ∧ (q.K = p.K ∨ a < q.K.vertices.length)

theorem attainable (A : V → Prop) (ha : A α) (hy : Y β) (cert : p.certificate Y) :
    Attainable E W a A p.H.path.last ∧ Attainable E W a Y p.H.path.last := by
  have lift {X U : List V} {P Q : V → Prop} {w : V} (h : Attainable E X a P w)
      (same : ∀ x, x ∈ X ↔ x ∈ U) (start : ∀ x, P x → Q x) : Attainable E U a Q w := by
    obtain ⟨c,mem,legal,first,last⟩ := h
    exact ⟨c,fun x => (mem x).trans (same x),legal,start _ first,last⟩
  rcases cert with long|⟨root,j,γ,mark,yγ,cross⟩
  · obtain ⟨k,h⟩ := longPinStarts p.H p.K p.legal long p.apart p.toK p.toH
    rcases p.roots with ⟨u,v⟩|⟨u,v⟩
    · exact ⟨lift k p.covers (fun x e => (e.trans u) ▸ ha),
             lift h p.covers (fun x e => (e.trans v) ▸ hy)⟩
    · exact ⟨lift h p.covers (fun x e => (e.trans v) ▸ ha),
             lift k p.covers (fun x e => (e.trans u) ▸ hy)⟩
  · have other : p.H.path.first = β := by
      rcases p.roots with z|z
      · exact z.2
      · exact False.elim (p.roots_ne (root.trans z.2.symm))
    obtain ⟨cut⟩ := cutPath p.K mark
    have belongs₁ : cut.left.vertices ⊆ p.K.vertices := fun _ h => cut.vertices ▸ List.mem_append_left _ h
    have belongs₂ : cut.right.vertices ⊆ p.K.vertices := fun _ h => cut.vertices ▸ List.mem_append_right _ h
    have fields := List.pairwise_append.mp ((congrArg List.Nodup cut.vertices).mp p.K.simple)
    have e : E j γ := steps_valid p.K.walk mark
    obtain ⟨k,h⟩ := shortPinStarts p.H cut.left cut.right p.legal
      (fun x hx => p.apart x (belongs₁ hx)) (fun x hx => p.apart x (belongs₂ hx))
      (fun x hx hm => fields.2.2 x hx x hm rfl)
      (by rw [cut.tail,cut.head]; exact e) (by rw [cut.last,cut.first]; exact p.toK)
      (by rw [cut.tail,other]; exact cross) (by rw [cut.last]; exact p.toH)
    have mem (x) : x ∈ cut.left.vertices ++ cut.right.vertices ++ p.H.support ↔ x ∈ W := by
      rw [← cut.vertices]; exact p.covers x
    exact ⟨lift k mem (fun x e => (e.trans (cut.first.trans root)) ▸ ha),
      lift h mem (fun x e => (e.trans cut.head) ▸ yγ)⟩

def edges := p.K.edges ++ p.H.edges

private theorem shuffle (x y : V) (A B : List V) :
    (x :: y :: (A ++ B)).Perm ((x :: A) ++ (y :: B)) :=
  (List.perm_middle (a := y) (l₁ := A) (l₂ := B)).symm.cons x

theorem edgeHeads : (p.K.first :: p.H.path.first :: p.edges.map Prod.snd).Perm
    (p.K.vertices ++ p.H.support) := by
  rw [edges,List.map_append]
  apply (shuffle ..).trans
  rw [← p.K.rootList]
  exact (List.Perm.refl _).append p.H.edgeHeads

theorem edgeTails : (p.K.last :: p.H.path.last :: p.edges.map Prod.fst).Perm
    (p.K.vertices ++ p.H.support) := by
  rw [edges,List.map_append]
  have k : (p.K.last :: p.K.edges.map Prod.fst).Perm p.K.vertices := by
    simp only [Path.edges,tails_steps,Path.vertices]
    exact List.perm_append_comm (l₁ := [p.K.last]) (l₂ := p.K.before)
  exact (shuffle ..).trans (k.append p.H.edgeTails)

noncomputable def next (x : V) : Option V := by classical exact p.edges.lookup x

theorem next_iff {x y : V} : p.next x = some y ↔ (x,y) ∈ p.edges := by
  classical
  exact lookup_mem (List.nodup_cons.mp (List.nodup_cons.mp (p.edgeTails.nodup_iff.mpr p.nodes)).2).2 x y

theorem blanks {x : V} (xw : x ∈ W) : p.next x = none ↔ x = p.K.last ∨ x = p.H.path.last := by
  have mem := p.edgeTails.mem_iff.mpr ((p.covers x).mpr xw)
  have nd := List.nodup_cons.mp (p.edgeTails.nodup_iff.mpr p.nodes)
  simp only [List.mem_cons] at mem
  constructor
  · intro blank
    rcases mem with h|(h|h)
    · exact .inl h
    · exact .inr h
    obtain ⟨⟨u,v⟩,edge,eq⟩ := List.mem_map.mp h
    have clash := p.next_iff.mpr edge
    change u = x at eq
    rw [eq,blank] at clash
    contradiction
  · intro one
    cases h : p.next x with
    | none => rfl
    | some y =>
      have m : x ∈ p.edges.map Prod.fst := List.mem_map.mpr ⟨_,p.next_iff.mp h,rfl⟩
      rcases one with e|e
      · exact False.elim (nd.1 (List.mem_cons_of_mem _ (e ▸ m)))
      · exact False.elim ((List.nodup_cons.mp nd.2).1 (e ▸ m))

theorem pin_mem : p.K.last ∈ W :=
  (p.covers _).mp (List.mem_append_left _ (by simp [Path.vertices]))
theorem free_mem : p.H.path.last ∈ W :=
  (p.covers _).mp (List.mem_append_right _ (p.H.path_subset (by simp [Path.vertices])))

noncomputable def family (E : V → V → Prop) (W : List V) (a : Nat) (α β : V) :
    EndFamily V (Pinned E W a α β) where
  next p := p.next
  freeEnd p := p.H.path.last
  nonroot y := y ∈ W ∧ ¬ (y = α ∨ y = β)
  image p y := by
    have nd := List.nodup_cons.mp (p.edgeHeads.nodup_iff.mpr p.nodes)
    constructor
    · rintro ⟨x,arc⟩
      have m : y ∈ p.edges.map Prod.snd := List.mem_map.mpr ⟨_,p.next_iff.mp arc,rfl⟩
      refine ⟨(p.covers _).mp (p.edgeHeads.mem_iff.mp
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))),?_⟩
      intro z
      rcases (p.rootEq y).mpr z with e|e
      · exact nd.1 (List.mem_cons_of_mem _ (e ▸ m))
      · exact (List.nodup_cons.mp nd.2).1 (e ▸ m)
    · rintro ⟨yw,ne⟩
      have m := p.edgeHeads.mem_iff.mpr ((p.covers y).mpr yw)
      simp only [List.mem_cons] at m
      have mh := (m.resolve_left (fun e => ne ((p.rootEq y).mp (.inl e)))).resolve_left
        (fun e => ne ((p.rootEq y).mp (.inr e)))
      obtain ⟨⟨x,z⟩,arc,rfl⟩ := List.mem_map.mp mh
      exact ⟨x,p.next_iff.mpr arc⟩
  unique p x t y h g := predecessorUnique p.edges
    (List.nodup_cons.mp (List.nodup_cons.mp (p.edgeHeads.nodup_iff.mpr p.nodes)).2).2
    (p.next_iff.mp h) (p.next_iff.mp g)

theorem next_congr {q : Pinned E W a α β} {x : V}
    (same : ∀ y, (x,y) ∈ p.edges ↔ (x,y) ∈ q.edges) : p.next x = q.next x := by
  cases e : p.next x with
  | none =>
    cases g : q.next x with
    | none => rfl
    | some y => have h := p.next_iff.mpr ((same y).mpr (q.next_iff.mp g)); simp_all
  | some y => exact (q.next_iff.mpr ((same y).mp (p.next_iff.mp e))).symm

/-- Replace the free packing without disturbing the pin. -/
def withFree (q : Packing E) (root : q.path.first = p.H.path.first)
    (same : ∀ x, x ∈ q.support ↔ x ∈ p.H.support) (legal : q.GirthAtLeast (a+1)) :
    Pinned E W a α β where
  H := q
  K := p.K
  apart x hx hm := p.apart x hx ((same x).mp hm)
  covers x := List.mem_append.trans ((or_congr Iff.rfl (same x)).trans (List.mem_append.symm.trans (p.covers x)))
  legal := legal
  roots := by rw [root]; exact p.roots
  toK := p.toK
  toH := root ▸ p.toH

theorem withFree_fixed (q : Packing E) (root same legal) {x : V} (agree : q.next x = p.H.next x) :
    (p.withFree q root same legal).next x = p.next x := by
  apply next_congr
  intro y
  have h : (x,y) ∈ q.edges ↔ (x,y) ∈ p.H.edges := by rw [← q.next_iff,← p.H.next_iff,agree]
  exact List.mem_append.trans ((or_congr Iff.rfl h).trans List.mem_append.symm)

end Pinned
end Thomasse.AllDegrees
