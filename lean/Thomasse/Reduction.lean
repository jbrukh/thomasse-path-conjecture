import Thomasse.Counting

namespace Thomasse
universe u
variable {V : Type u} (E : V → V → Prop)

/-- Every graph of minimum out-degree `d` contains a strongly connected induced
subgraph of minimum out-degree `d` (a sink strong component). -/
theorem sink {S : List V} {d : Nat} (deg : MinOut E S d) :
    ∃ T, T ⊆ S ∧ Strong E T ∧ MinOut E T d := by
  classical
  suffices h : ∀ n, S.length ≤ n → ∃ T, T ⊆ S ∧ Strong E T ∧ MinOut E T d from
    h _ (Nat.le_refl _)
  intro n
  induction n generalizing S with
  | zero =>
    intro h
    exact False.elim (deg.1 (List.length_eq_zero_iff.mp (by omega)))
  | succ n ih =>
    intro h
    by_cases st : Strong E S
    · exact ⟨S,fun _ a => a,st,deg⟩
    unfold Strong at st
    simp only [Classical.not_forall, not_exists, not_and] at st
    obtain ⟨x,hx,y,hy,no⟩ := st
    let R := fun z => ∃ L, Walk E x L z ∧ L ⊆ S
    let T := S.filter (fun z => decide (R z))
    have mem (z) : z ∈ T ↔ z ∈ S ∧ R z := by simp [T]
    have small : T.length < S.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨y,hy,by
        simp only [decide_eq_true_eq]
        rintro ⟨L,w,s⟩; exact no L w s⟩
    have dt : MinOut E T d := by
      constructor
      · exact List.ne_nil_of_mem ((mem x).mpr ⟨hx,[],.stop x,by simp⟩)
      intro z hz
      obtain ⟨zs,L,w,s⟩ := (mem z).mp hz
      obtain ⟨A,nd,l,a⟩ := deg.2 z zs
      refine ⟨A,nd,l,?_⟩
      intro v hv
      obtain ⟨vs,e⟩ := a v hv
      refine ⟨(mem v).mpr ⟨vs,L ++ [z],join E w (.step e (.stop v)),?_⟩,e⟩
      intro u hu
      rcases List.mem_append.mp hu with hu|hu
      · exact s hu
      · simpa using (show u = z by simpa using hu) ▸ zs
    obtain ⟨U,sub,a,b⟩ := ih dt (by omega)
    exact ⟨U,fun z hz => ((mem z).mp (sub hz)).1,a,b⟩

end Thomasse
