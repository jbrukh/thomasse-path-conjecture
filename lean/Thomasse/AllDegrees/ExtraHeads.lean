import Thomasse.AllDegrees.Prefix

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem Path.rootList (p : Path E) : p.vertices = p.first :: p.edges.map Prod.snd := by
  have h := heads_steps p.before p.last
  rw [walkHead p.walk] at h
  exact h.symm

abbrev OnSupport (E : V → V → Prop) (W : List V) (root : V) (a : Nat) :=
  {p : Packing E // p.path.first = root ∧ (∀ x, x ∈ p.support ↔ x ∈ W) ∧ p.GirthAtLeast (a+1)}

noncomputable def legalEnds (E : V → V → Prop) (W : List V) (root : V) (a : Nat) :
    EndFamily V (OnSupport E W root a) := packingFamily E W root (fun p => p.GirthAtLeast (a+1))

end Thomasse.AllDegrees
