import Thomasse.AllDegrees.Rows

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem getAtIndex [DecidableEq V] {L : List V} {v : V} (mem : v ∈ L) :
    L[L.idxOf v]? = some v := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    by_cases eq : v = x
    · simp [eq]
    · have tail := (List.mem_cons.mp mem).resolve_left eq
      have diff : (x == v) = false := by simpa using Ne.symm eq
      simpa [List.idxOf_cons,diff] using ih tail

theorem stepAt {L : List V} {last u v : V} {i : Nat}
    (left : (L ++ [last])[i]? = some u) (right : (L ++ [last])[i+1]? = some v) :
    (u,v) ∈ steps L last := by
  induction L generalizing i with
  | nil => cases i <;> simp_all
  | cons x L ih =>
    cases i with
    | zero =>
      have xu : x = u := by simpa using left
      have hv : L.headD last = v := by cases L <;> simpa using right
      exact List.mem_cons.mpr (.inl (Prod.ext xu.symm hv.symm))
    | succ i =>
      exact List.mem_cons_of_mem _ (ih (by simpa using left) (by simpa using right))

theorem beforeLastTwo (p : Path E) (ori : Oriented E) {y : V} (arc : E p.last y)
    (onPath : y ∈ p.vertices) [DecidableEq V] : p.vertices.idxOf y + 3 ≤ p.vertices.length := by
  have ny : y ≠ p.last := fun e => ori p.last y arc (e ▸ arc)
  by_cases empty : p.before = []
  · have eq : y = p.last := by simpa [Path.vertices,empty] using onPath
    contradiction
  obtain ⟨L,v,eq⟩ := snoc p.before empty
  have pair : (v,p.last) ∈ p.edges := by
    change (v,p.last) ∈ steps p.before p.last
    rw [eq,steps_join]
    simp
  have back := steps_valid p.walk pair
  have yv : y ≠ v := fun h => ori p.last y arc (h ▸ back)
  have verts : p.vertices = L ++ [v,p.last] := by simp [Path.vertices,eq]
  have inside : y ∈ L := by simpa [verts,ny,yv] using onPath
  have less := List.idxOf_lt_length inside
  simp [verts,List.idxOf_append,inside]
  omega

noncomputable def position (P : List V) (v : V) : Nat := by
  classical exact P.idxOf v + 1

noncomputable def positions (P H : List V) : List Nat := by
  classical exact H.map (fun v => P.idxOf v + 1)

@[simp] theorem positions_length (P H : List V) : (positions P H).length = H.length := by
  classical simp [positions]

theorem positions_nodup {P H : List V} (nd : H.Nodup) (sub : H ⊆ P) :
    (positions P H).Nodup := by
  classical
  apply List.pairwise_map.mpr (nd.imp_of_mem ?_)
  intro a b ha hb ne eq
  have same : P.idxOf a = P.idxOf b := by omega
  have h := getAtIndex (sub ha)
  rw [same,getAtIndex (sub hb)] at h
  exact ne (Option.some.inj h.symm)

/-- Count the extra heads by the one-based positions that they actually
occupy on the free path. Earlier vertices of adjacent pairs belong to Z. -/
theorem markedPath {W : List V} (nd : W.Nodup) (ori : Oriented E) {root : V} {a : Nat}
    (ref c : OnSupport E W root a) (R : V → Prop)
    (fixed : (legalEnds E W root a).Agrees ref c R)
    (Q := (legalEnds E W root a).InImage ref R)
    (window : ∀ y ∈ W, E c.val.path.last y → ¬ Q y →
      ∃ B L : List V, c.val.path.vertices = B ++ y :: L ∧ (y :: L).length ≤ a)
    (imageQ : ∀ y, Q y ↔ (legalEnds E W root a).InImage ref R y := by intros; rfl) :
    let P := c.val.path.vertices
    let H := select W (fun v => E c.val.path.last v ∧ ¬ Q v)
    let X := positions P H
    X.Nodup ∧ (∀ j ∈ X, 0 < j ∧ P.length < j+a ∧ j+2 ≤ P.length) ∧
      ∀ j ∈ overlaps X, ∃ u ∈ H, ¬ R u ∧ ¬ Q u ∧ position P u = j := by
  classical
  dsimp only
  let P := c.val.path.vertices
  let H := select W (fun v => E c.val.path.last v ∧ ¬ Q v)
  have found {v : V} (h : v ∈ H) := window v (mem_select.mp h).1 (mem_select.mp h).2.1 (mem_select.mp h).2.2
  have located : H ⊆ P := by
    intro v hv
    obtain ⟨B,L,eq,_⟩ := found hv
    change v ∈ c.val.path.vertices
    rw [eq]; simp
  refine ⟨positions_nodup (select_nodup nd _) located,?_,?_⟩
  · intro j hj
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hj
    obtain ⟨B,L,eq,small⟩ := found hv
    have simple : (B ++ v :: L).Nodup := (congrArg List.Nodup eq).mp c.val.path.simple
    have fresh : v ∉ B := fun h => (List.pairwise_append.mp simple).2.2 v h v (by simp) rfl
    have last := beforeLastTwo c.val.path ori (mem_select.mp hv).2.1 (located hv)
    change 0 < P.idxOf v + 1 ∧ P.length < P.idxOf v + 1 + a ∧ P.idxOf v + 1 + 2 ≤ P.length
    have size : P.length = B.length + (L.length+1) := by simp [P,eq]
    have idx : P.idxOf v = B.length := by simp [P,eq,List.idxOf_append,fresh]
    change P.idxOf v + 3 ≤ P.length at last
    simp only [List.length_cons] at small
    omega
  · intro j hj
    obtain ⟨one,two⟩ := mem_select.mp hj
    obtain ⟨u,hu,uj⟩ := List.mem_map.mp one
    obtain ⟨v,hv,vj⟩ := List.mem_map.mp two
    change P.idxOf u + 1 = j at uj
    change P.idxOf v + 1 = j+1 at vj
    have consecutive : P.idxOf u + 1 = P.idxOf v := by omega
    have pair := stepAt (getAtIndex (located hu)) (consecutive ▸ getAtIndex (located hv))
    have edge : c.val.next u = some v := c.val.next_iff.mpr (List.mem_append_left _ pair)
    have outside := (legalEnds E W root a).overlapOutside ref fixed
      (fun h => (mem_select.mp hu).2.2 ((imageQ u).mpr h))
      (fun h => (mem_select.mp hv).2.2 ((imageQ v).mpr h)) edge
    exact ⟨u,hu,outside.1,(mem_select.mp hu).2.2,uj⟩

end Thomasse.AllDegrees
