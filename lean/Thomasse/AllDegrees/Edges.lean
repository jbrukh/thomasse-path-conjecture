import Thomasse.AllDegrees.TwoStarts

/-! The actual successor assignments of paths and cycle covers. Edges are
listed in traversal order. Closing a path adds exactly its last-to-first
pair, while joining two paths adds exactly the single connecting pair. -/
namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- Consecutive pairs of an open walk with the terminal vertex listed separately. -/
def steps : List V → V → List (V × V)
  | [], _ => []
  | x :: xs, last => (x,xs.headD last) :: steps xs last

@[simp] theorem tails_steps (xs : List V) (y : V) : (steps xs y).map Prod.fst = xs := by
  induction xs <;> simp_all [steps]

theorem heads_steps (xs : List V) (last : V) :
    xs.headD last :: (steps xs last).map Prod.snd = xs ++ [last] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [steps] using congrArg (List.cons x) ih

theorem walkHead {x y : V} {xs : List V} (w : Walk E x xs y) : xs.headD y = x := by
  cases w <;> rfl

theorem steps_valid {x y : V} {xs : List V} (w : Walk E x xs y) {u v : V}
    (pair : (u,v) ∈ steps xs y) : E u v := by
  induction w with
  | stop => contradiction
  | @step x z L y e tail ih =>
    rcases List.mem_cons.mp pair with h|h
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact (walkHead tail).symm ▸ e
    · exact ih h

/-- Rebuild a walk from all of its consecutive arcs. -/
theorem walkOfSteps (xs : List V) (y : V)
    (valid : ∀ e ∈ steps xs y, E e.1 e.2) : Walk E (xs.headD y) xs y := by
  induction xs with
  | nil => exact .stop _
  | cons x xs ih =>
    exact .step (valid _ List.mem_cons_self) (ih fun e h => valid e (List.mem_cons_of_mem _ h))

theorem steps_join (L M : List V) (x y : V) :
    steps (L ++ x :: M) y = steps L x ++ (x,M.headD y) :: steps M y := by
  induction L with
  | nil => rfl
  | cons a L ih => cases L <;> simp_all [steps]

def Path.edges (p : Path E) := steps p.before p.last

@[simp] theorem Path.edges_append (p q : Path E) (arc : E p.last q.first) (away) :
    (p.append q arc away).edges = p.edges ++ (p.last,q.first) :: q.edges := by
  simp only [Path.edges,Path.append,steps_join,walkHead q.walk]

/-- A directed cycle contributes a final successor carrying the last
vertex back to the first. The empty list contributes no assignments. -/
def cycleEdges : List V → List (V × V)
  | [] => []
  | a :: L => steps (a :: L) a

@[simp] theorem tails_cycleEdges (C : List V) : (cycleEdges C).map Prod.fst = C := by
  cases C <;> simp [cycleEdges]

theorem heads_cycleEdges (C : List V) : ((cycleEdges C).map Prod.snd).Perm C := by
  cases C with
  | nil => rfl
  | cons a L =>
    have h := heads_steps (a::L) a
    change a :: (cycleEdges (a::L)).map Prod.snd = a :: (L ++ [a]) at h
    rw [(List.cons.inj h).2]
    exact List.perm_append_comm

theorem cycleEdges_valid {C : List V} (cy : Cycle E C) {u v : V}
    (pair : (u,v) ∈ cycleEdges C) : E u v := by
  obtain ⟨_,_,x,walk⟩ := cy
  cases walk with
  | stop => contradiction
  | step edge w => exact steps_valid (.step edge w) pair

theorem pathCycleEdges (p : Path E) :
    cycleEdges p.vertices = p.edges ++ [(p.last,p.first)] := by
  have loop : ∀ (A : List V) (x : V),
      steps (A ++ [x]) (A.headD x) = steps A x ++ [(x,A.headD x)] := by
    intro A x
    rw [show A ++ [x] = A ++ x :: [] by rfl,steps_join]
    rfl
  cases hb : p.before with
  | nil =>
    have back : p.last = p.first := by simpa only [hb,List.headD_nil] using walkHead p.walk
    simp [Path.vertices,Path.edges,hb,cycleEdges,steps,back]
  | cons b L =>
    have root : b = p.first := by simpa only [hb,List.headD_cons] using walkHead p.walk
    simp only [Path.vertices,Path.edges,hb,List.cons_append,cycleEdges,← root]
    exact loop (b :: L) p.last

/-- Restrict the assignments in a union of vertex-disjoint spare cycles. -/
def spareEdges (cs : List (List V)) := cs.flatMap cycleEdges

@[simp] theorem tails_spareEdges (cs : List (List V)) :
    (spareEdges cs).map Prod.fst = cs.flatten := by
  induction cs with
  | nil => rfl
  | cons C cs ih => simp_all [spareEdges]

theorem heads_spareEdges (cs : List (List V)) :
    ((spareEdges cs).map Prod.snd).Perm cs.flatten := by
  induction cs with
  | nil => rfl
  | cons C cs ih => simpa [spareEdges] using (heads_cycleEdges C).append ih

def Packing.edges (p : Packing E) := p.path.edges ++ spareEdges p.spares

/-- Edges have all vertices as tails except the end; as heads, all vertices
except the root. These statements count multiplicity. -/
theorem Packing.edgeTails (p : Packing E) : (p.path.last :: p.edges.map Prod.fst).Perm p.support := by
  simp only [Packing.edges,Path.edges,List.map_append,tails_steps,tails_spareEdges,
    Packing.support,Path.vertices]
  exact (List.perm_middle (l₁ := p.path.before) (l₂ := p.spares.flatten)).symm.trans
    (by simp [List.append_assoc])

theorem Packing.edgeHeads (p : Packing E) : (p.path.first :: p.edges.map Prod.snd).Perm p.support := by
  have first := heads_steps p.path.before p.path.last
  rw [walkHead p.path.walk] at first
  simp only [Packing.edges,Path.edges,List.map_append]
  change ((p.path.first :: (steps p.path.before p.path.last).map Prod.snd) ++
    (spareEdges p.spares).map Prod.snd).Perm _
  rw [first]
  exact (List.Perm.refl _).append (heads_spareEdges _)

theorem lookup_mem [DecidableEq V] {L : List (V × V)}
    (nd : (L.map Prod.fst).Nodup) (x y : V) : L.lookup x = some y ↔ (x,y) ∈ L := by
  induction L with
  | nil => simp
  | cons e L ih =>
    obtain ⟨u,v⟩ := e
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases h : x = u
    · subst x
      have no : (u,y) ∉ L := fun m => fresh (List.mem_map.mpr ⟨_,m,rfl⟩)
      simp [no,eq_comm]
    · have no : (x == u) = false := by simpa using h
      simp [List.lookup_cons,no,h,ih tail]

noncomputable def Packing.next (p : Packing E) (x : V) : Option V := by
  classical exact p.edges.lookup x

theorem Packing.next_iff (p : Packing E) {x y : V} : p.next x = some y ↔ (x,y) ∈ p.edges := by
  classical exact lookup_mem (List.nodup_cons.mp (p.edgeTails.nodup_iff.mpr p.simple)).2 x y

theorem predecessorUnique {x t y : V} (L : List (V × V)) (distinct : (L.map Prod.snd).Nodup)
    (one : (x,y) ∈ L) (two : (t,y) ∈ L) : x = t := by
  induction L with
  | nil => contradiction
  | cons e tail ih =>
    obtain ⟨ne,ndt⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp one with rfl|inTail
    · rcases List.mem_cons.mp two with eq|two
      · exact (congrArg Prod.fst eq).symm
      · exact False.elim (ne (List.mem_map.mpr ⟨_,two,rfl⟩))
    · rcases List.mem_cons.mp two with eq|next
      · have same : e.2 = y := (congrArg Prod.snd eq).symm
        exact False.elim (ne (List.mem_map.mpr ⟨(x,y),inTail,same.symm⟩))
      · exact ih ndt inTail next

/-- The graph-theoretic one-path family with an arbitrary restriction on
legal systems. Witnesses span exactly W and have the prescribed start. -/
noncomputable def packingFamily (E : V → V → Prop) (W : List V) (s : V) (admissible : Packing E → Prop) :
    EndFamily V {p : Packing E // p.path.first = s ∧ (∀ x, x ∈ p.support ↔ x ∈ W) ∧ admissible p} where
  next p := p.val.next
  freeEnd p := p.val.path.last
  nonroot x := x ∈ W ∧ x ≠ s
  image p x := by
    have perm := p.val.edgeHeads
    have nd := List.nodup_cons.mp (perm.nodup_iff.mpr p.val.simple)
    constructor
    · rintro ⟨t,arc⟩
      have m : x ∈ p.val.edges.map Prod.snd := List.mem_map.mpr ⟨_,p.val.next_iff.mp arc,rfl⟩
      exact ⟨(p.property.2.1 x).mp (perm.mem_iff.mp (List.mem_cons_of_mem _ m)),
        fun eq => nd.1 ((eq.trans p.property.1.symm) ▸ m)⟩
    · rintro ⟨xw,ne⟩
      have old := perm.mem_iff.mpr ((p.property.2.1 x).mpr xw)
      obtain ⟨⟨t,v⟩,arc,rfl⟩ := List.mem_map.mp ((List.mem_cons.mp old).resolve_left
        (fun e => ne (e.trans p.property.1)))
      exact ⟨t,p.val.next_iff.mpr arc⟩
  unique p x t y h g := by
    have nd := (List.nodup_cons.mp (p.val.edgeHeads.nodup_iff.mpr p.val.simple)).2
    have a := p.val.next_iff.mp h
    have b := p.val.next_iff.mp g
    exact predecessorUnique _ nd a b

end Thomasse.AllDegrees
