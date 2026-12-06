import Thomasse.AllDegrees.CycleCuts

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem countMembers {U S : List V} (nu : U.Nodup) (ns : S.Nodup) (inside : S ⊆ U) :
    (select U (fun x => x ∈ S)).length = S.length :=
  Nat.le_antisymm (cardLE (select_nodup nu _) (fun _ h => (mem_select.mp h).2))
    (cardLE ns fun _ h => mem_select.mpr ⟨inside h,h⟩)

namespace ReturnData
variable {T : List V} {d a : Nat} (r : ReturnData E T d a)

noncomputable def surplus := r.entries.length+a-d
noncomputable def targets (v : V) := select r.entries (E v)
noncomputable def misses (v : V) := select r.U (fun y => y ∉ r.entries ∧ ¬ E v y)

theorem surplusBounds (ori : Oriented E) (deg : MinOut E T d) (strong : Strong E T)
    (smaller : ∀ e, 0 < e → e < d → ∀ S, MinOut E S e → Long E S (2*e))
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    2 ≤ r.surplus ∧ r.entries.length + 2 ≤ r.exits.length + r.surplus := by
  have low := r.entrySize strong deg smaller cap
  have exits := r.exitSize ori deg
  have size := r.spareOrder
  change r.U.length+a+r.b = 2*d at size
  have f := r.j_lower
  have g := r.j_upper
  unfold surplus
  omega

theorem rowSurplus {C : List V} (hc : C ∈ r.chosen.spares) {v β : V}
    (assigned : (v,β) ∈ cycleEdges C) (exit : β ∈ r.exits) (ori : Oriented E) (deg : MinOut E T d)
    (pos : 2 ≤ r.surplus)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    r.surplus + (r.misses v).length ≤ (r.targets v).length := by
  have inside := r.predecessorDegree hc assigned exit ori deg cap
  have size := r.spareOrder
  change r.U.length + a + r.b = 2*d at size
  have und := (List.pairwise_append.mp r.chosen.simple).2.1
  have and := select_union_size (W := r.U) (fun x => x ∈ r.entries) (E v)
  dsimp only at and
  have Acard : (select r.U (fun x => x ∈ r.entries)).length = r.entries.length := countMembers und (select_nodup r.s.p.simple _) (r.entries_spare cap)
  rw [Acard] at and
  have common : (select r.U (fun x => x ∈ r.entries ∧ E v x)).length = (r.targets v).length := by
    apply Nat.le_antisymm
    · apply cardLE (select_nodup und _)
      intro x hx
      exact mem_select.mpr (mem_select.mp hx).2
    · apply cardLE (select_nodup (select_nodup r.s.p.simple _) _)
      intro x hx
      obtain ⟨xa,edge⟩ := mem_select.mp hx
      exact mem_select.mpr ⟨r.entries_spare cap xa,xa,edge⟩
  rw [common] at and
  change r.U.length + (r.targets v).length =
    r.entries.length + (select r.U (E v)).length + (r.misses v).length at and
  unfold surplus at pos ⊢
  omega

end ReturnData
end Thomasse.AllDegrees
