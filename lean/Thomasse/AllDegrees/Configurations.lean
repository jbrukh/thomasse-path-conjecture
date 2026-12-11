import Thomasse.AllDegrees.Endpoints
import Thomasse.PathExtension
import Thomasse.Reduction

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

/-- A path and any number of disjoint cycles. Their order is the length of
the indicated support list. -/
structure Packing (E : V → V → Prop) where
  path : Path E
  spares : List (List V)
  cycles : ∀ C ∈ spares, Cycle E C
  simple : (path.vertices ++ spares.flatten).Nodup

def Packing.support (p : Packing E) := p.path.vertices ++ p.spares.flatten

theorem leastValue {P : Nat → Prop} (existsValue : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, P k → n ≤ k := by
  obtain ⟨n,hn⟩ := existsValue
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ k, k < n ∧ P k
    · obtain ⟨k,lt,hk⟩ := earlier
      exact ih k lt hk
    · exact ⟨n,hn,fun k hk => Nat.le_of_not_gt (fun lt => earlier ⟨k,lt,hk⟩)⟩

theorem cycleLength {C : List V} (ori : Oriented E) (cy : Cycle E C) : 3 ≤ C.length := by
  obtain ⟨_, ne, x, w⟩ := cy
  match C with
  | [] => contradiction
  | [a] => cases w with | step edge tail => cases tail; exact False.elim (ori _ _ edge edge)
  | [a,b] =>
    cases w with | step e1 t => cases t with | step e2 t => cases t; exact False.elim (ori _ _ e1 e2)
  | _ :: _ :: _ :: _ => simp

namespace Path
variable (p : Path E)
theorem isLong {T : List V} {d : Nat} (sub : p.vertices ⊆ T)
    (size : d < p.vertices.length) : Long E T d := by
  refine ⟨p.first,p.before,p.last,p.walk,p.simple,sub,?_⟩
  simp [vertices] at size
  omega

def append (q : Path E) (edge : E p.last q.first)
    (disjoint : ∀ x ∈ p.vertices, x ∉ q.vertices) : Path E where
  first := p.first
  before := p.before ++ p.last :: q.before
  last := q.last
  walk := join E p.walk (.step edge q.walk)
  simple := by
    rw [show (p.before ++ p.last :: q.before) ++ [q.last] = p.vertices ++ q.vertices by simp [vertices]]
    exact List.pairwise_append.mpr ⟨p.simple,q.simple,fun x hx y hy eq => disjoint x hx (eq ▸ hy)⟩

@[simp] theorem vertices_append {q : Path E} (edge : E p.last q.first) (h) :
    (p.append q edge h).vertices = p.vertices ++ q.vertices := by simp [vertices,append]

def one (E : V → V → Prop) (x : V) : Path E := ⟨x,[],x,.stop x,by simp⟩

end Path

namespace Packing
variable (p : Packing E)

def GirthAtLeast (a : Nat) : Prop := ∀ C ∈ p.spares, a ≤ C.length

theorem path_subset : p.path.vertices ⊆ p.support := List.subset_append_left _ _

theorem cycle_subset {C : List V} (hc : C ∈ p.spares) : C ⊆ p.support :=
  fun _ hv => List.mem_append_right _ (List.mem_flatten.mpr ⟨C,hc,hv⟩)

theorem freshExtension {y : V} (fresh : y ∉ p.support) (edge : E p.path.last y) :
    ∃ t : Packing E, t.spares = p.spares ∧ t.path.vertices = p.path.vertices ++ [y] ∧
      t.support.length = p.support.length + 1 ∧ ∀ v, v ∈ t.support ↔ v = y ∨ v ∈ p.support := by
  let q := Path.one E y
  have apart : ∀ v ∈ p.path.vertices, v ∉ q.vertices := by
    intro v hv hy
    exact fresh ((by simpa [q,Path.one,Path.vertices] using hy : v = y) ▸ p.path_subset hv)
  let newPath := p.path.append q edge apart
  have verts : newPath.vertices = p.path.vertices ++ [y] := p.path.vertices_append edge apart
  obtain ⟨_,cycles,cross⟩ := List.pairwise_append.mp p.simple
  let t : Packing E := ⟨newPath,p.spares,p.cycles,List.pairwise_append.mpr ⟨newPath.simple,cycles,by
    intro a ha b hb eq
    rw [verts] at ha
    rcases List.mem_append.mp ha with old|add
    · exact cross a old b hb eq
    · have ey : b = y := eq.symm.trans (by simpa using add)
      exact fresh (List.mem_append_right _ (ey ▸ hb))⟩⟩
  refine ⟨t,rfl,verts,?_,?_⟩
  · change (newPath.vertices ++ p.spares.flatten).length = (p.path.vertices ++ p.spares.flatten).length + 1
    rw [verts]; simp; omega
  · intro v
    change v ∈ newPath.vertices ++ p.spares.flatten ↔ v = y ∨ v ∈ p.path.vertices ++ p.spares.flatten
    rw [verts]
    simp [or_left_comm,or_assoc,or_comm]

end Packing

end Thomasse.AllDegrees
