import Thomasse.Counting
import Thomasse.PathExtension

/-!
# Reduction to a strong counterexample with a longest cycle

If `S` has minimum out-degree `d` but no path of length `2d`, then a sink strong
component `T` of `S` is again such a graph, and a longest cycle `C` of `T` satisfies
`d + 1 ≤ |C| < 2d` (`reductionProof`).
-/
namespace Thomasse
universe u
variable {V : Type u} (E : V → V → Prop)

/-- Statement of the sink/longest-cycle reduction: for `d ≥ d₀`, a counterexample
`S` contains a strongly connected counterexample `T` together with a longest cycle
`C` of `T` satisfying `d + 1 ≤ |C| < 2d`. -/
def Reduction (d₀ : Nat) : Prop :=
  ∀ d ≥ d₀, ∀ S, MinOut E S d → ¬ Long E S (2*d) →
    ∃ T C, T ⊆ S ∧ Strong E T ∧ MinOut E T d ∧ Longest E T C ∧
      d + 1 ≤ C.length ∧ C.length < 2*d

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

/-- A longest cycle in any nonempty oriented graph of minimum out-degree
at least `d > 0` has at least `d+2` vertices, without a path-length hypothesis. -/
theorem Longest.orderLowerBound (ori : Oriented E) {T C : List V} {d : Nat}
    (pos : 0 < d) (dt : MinOut E T d) (lc : Longest E T C) : d + 2 ≤ C.length := by
  obtain ⟨v,L,hv⟩ := List.exists_cons_of_ne_nil dt.1
  have start : Long E T 0 := ⟨v,[],v,.stop v,by simp,by simp [hv],by simp⟩
  obtain ⟨m,⟨x,P,y,walk,nd,inside,length⟩,maximal⟩ :=
    maximum (Long E T) T.length ⟨0,Nat.zero_le _,start⟩
  have trap : ¬ ∃ z ∈ T, E y z ∧ z ∉ P ++ [y] := by
    rintro ⟨z,hz,edge,fresh⟩
    obtain ⟨next,clean,sub⟩ := push E walk nd inside edge hz fresh
    have room := cardLE clean sub
    have longer : Long E T (m+1) := ⟨x,_,z,next,clean,sub,by simp; omega⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at room
    have := maximal (m+1) (by omega) longer
    omega
  obtain ⟨D,cy,sub,size⟩ := trappedOriented E ori pos dt walk nd inside trap
  exact Nat.le_trans size (lc.2.2 D cy (fun _ h => inside (sub h)))

/-- The sink/longest-cycle reduction holds in every oriented graph.  The lower
bound on `|C|` comes from closing a longest path; the upper bound holds because a
cycle on at least `2d` vertices either has an exit or spans an oriented graph of
minimum out-degree `d`, which has more than `2d` vertices. -/
theorem reductionProof (ori : Oriented E) (D₀ : Nat) : Reduction E D₀ := by
  intro d _ S deg no
  obtain ⟨T,ts,st,dt⟩ := sink E deg
  have bad : ¬ Long E T (2*d) := fun p => no (mono E ts (by omega) p)
  obtain ⟨a,A,ha⟩ := List.exists_cons_of_ne_nil dt.1
  have start : Long E T 0 := ⟨a,[],a,.stop a,by simp,by simp [ha],by simp⟩
  have pos : d > 0 := by
    by_cases e : d = 0
    · exact False.elim (bad (by simpa [e] using start))
    omega
  obtain ⟨m,⟨x,L,y,w,n,s,l⟩,mx⟩ := maximum (Long E T) (2*d) ⟨0,by omega,start⟩
  have short : L.length < 2*d := by
    apply Classical.byContradiction
    intro h
    exact bad ⟨x,L,y,w,n,s,by omega⟩
  have trap : ¬ ∃ z ∈ T, E y z ∧ z ∉ L ++ [y] := by
    rintro ⟨z,zt,e,f⟩
    obtain ⟨q,u,v⟩ := push E w n s e zt f
    have := mx (m+1) (by omega) ⟨x,_,z,q,u,v,by simp; omega⟩
    omega
  obtain ⟨B,cy,sub,size⟩ := trapped E ori pos dt w n s trap
  have bt : B ⊆ T := fun _ h => s (sub h)
  let P := fun k => ∃ C, Cycle E C ∧ C ⊆ T ∧ C.length = k
  obtain ⟨k,⟨C,cc,ct,eq⟩,best⟩ :=
    maximum P T.length ⟨B.length,cardLE cy.1 bt,B,cy,bt,rfl⟩
  subst k
  have lb := best B.length (cardLE cy.1 bt) ⟨B,cy,bt,rfl⟩
  refine ⟨T,C,ts,st,dt,⟨cc,ct,fun F c t => best _ (cardLE c.1 t) ⟨F,c,t,rfl⟩⟩,
    by omega,?_⟩
  apply Classical.byContradiction
  intro large
  have closed : MinOut E C d := by
    refine ⟨cc.2.1,?_⟩
    intro u uc
    obtain ⟨R,nr,lr,ar⟩ := dt.2 u (ct uc)
    refine ⟨R,nr,lr,?_⟩
    intro v vr
    obtain ⟨vt,e⟩ := ar v vr
    refine ⟨?_,e⟩
    apply Classical.byContradiction
    intro fresh
    obtain ⟨b,M,p,nd,i,j⟩ := ending E cc uc
    obtain ⟨q,f,g⟩ := push E p nd (S := T) (fun _ h => ct (i h)) e vt
      (fun h => fresh (i h))
    have le := cardLE cc.1 j
    exact bad ⟨b,_,v,q,f,g,by omega⟩
  have big := orderBound E ori closed
  obtain ⟨z,Z,hz⟩ := List.exists_cons_of_ne_nil cc.2.1
  obtain ⟨M,t,q,f,g,j⟩ := rotate E cc (z := z) (by simp [hz])
  exact bad ⟨z,M,t,q,f,fun _ h => ct (g h),by omega⟩

end Thomasse
