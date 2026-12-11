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

end Thomasse.AllDegrees
