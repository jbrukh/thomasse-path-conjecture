import Thomasse.AllDegrees.Systems

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- If all outneighbors of reachable ends are in Q, and Q has fewer elements
than R, the orientation bound forces more than 2d vertices. -/
private theorem enoughVertices {W : List V} (nd : W.Nodup) (ori : Oriented E)
    (R Q : V → Prop) (d : Nat)
    (smaller : (select W Q).length < (select W R).length)
    (deg : ∀ w ∈ W, R w → d ≤ (select W (E w)).length)
    (internal : ∀ w ∈ W, R w → ∀ y ∈ W, E w y → Q y) : 2*d < W.length := by
  classical
  let I := select W (fun w => R w ∧ Q w)
  let rest := select (select W R) (fun w => ¬ Q w)
  let D := select (select W Q) (fun w => ¬ R w)
  have partition : I.length + rest.length = (select W R).length := by
    have same : select (select W R) Q = I := by
      simp [I,select,List.filter_filter,Bool.and_comm]
    simpa [rest,same] using select_split (select W R) Q
  have partitionQ : I.length + D.length = (select W Q).length := by
    have same : select (select W Q) R = I := by
      simp [I,select,List.filter_filter]
    simpa [D,same] using select_split (select W Q) R
  have nonempty : 0 < rest.length := by omega
  obtain ⟨x,tail,eq⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp nonempty)
  obtain ⟨xr,off⟩ := mem_select.mp (show x ∈ rest by simp [eq])
  let S := x::I
  have fresh : x ∉ I := fun h => off (mem_select.mp h).2.2
  have simple : S.Nodup := List.nodup_cons.mpr ⟨fresh,select_nodup nd _⟩
  obtain ⟨w,ws,low⟩ := sparseRow ori simple (by simp [S])
  have wr : w ∈ W ∧ R w := by
    rcases List.mem_cons.mp ws with rfl|h
    · exact mem_select.mp xr
    exact ⟨(mem_select.mp h).1,(mem_select.mp h).2.1⟩
  have lower := deg w wr.1 wr.2
  have upper := cardLE (select_nodup nd (E w)) (B := select S (E w) ++ D) (by
    intro y hy
    obtain ⟨yw,hit⟩ := mem_select.mp hy
    have q := internal w wr.1 wr.2 y yw hit
    by_cases r : R y
    · exact List.mem_append_left _ (mem_select.mpr
        ⟨List.mem_cons_of_mem _ (mem_select.mpr ⟨yw,r,q⟩),hit⟩)
    exact List.mem_append_right _ (mem_select.mpr ⟨mem_select.mpr ⟨yw,q⟩,r⟩))
  have limit := cardLE (List.pairwise_append.mpr
    (show (select W R).Nodup ∧ D.Nodup ∧ _ from
      ⟨select_nodup nd _,select_nodup (select_nodup nd _) _,fun u hu v hv e =>
        (mem_select.mp hv).2 (e ▸ (mem_select.mp hu).2)⟩)) (B := W) (by
        intro v hv
        rcases List.mem_append.mp hv with h|h
        · exact (mem_select.mp h).1
        exact (mem_select.mp (mem_select.mp h).1).1)
  rw [List.length_append] at upper limit
  change 2*(select S (E w)).length < I.length+1 at low
  omega

/-- Unconditional large-system lemma. In every finite nonempty oriented
graph of minimum outdegree d, one broken permutation covers at least 2d+1
distinct vertices. Its remaining components can be directed cycles. -/
theorem largeSystem (ori : Oriented E) {T : List V} {d : Nat} (deg : MinOut E T d) :
    ∃ W, W.Nodup ∧ W ⊆ T ∧ Nonempty (System E W) ∧ 2*d < W.length := by
  classical
  obtain ⟨W,nd,sub,⟨base⟩,best⟩ := maximumSystem E deg.1
  refine ⟨W,nd,sub,⟨base⟩,?_⟩
  let F := System.fixedStart E W base.start
  let ref : {c : System E W // c.start = base.start} := ⟨base,rfl⟩
  let R := F.Ends ref (fun _ => True)
  let Q := F.InImage ref R
  have smaller : (select W Q).length < (select W R).length := by
    have same := F.pairSize ref (fun _ => True) nd (fun c => c.val.last_mem)
      (fun c => by change c.val.next c.val.last = none; simp [System.next]) (by
        intro x xw _ ne
        exact ⟨_,base.succ_mem xw,base.next_some.mpr ⟨xw,ne,rfl⟩⟩)
    exact Nat.le_of_eq same
  have confined := confinedOnMaximum deg nd sub best
  have row (x : V) (_ : x ∈ W) (rx : R x) : d ≤ (select W (E x)).length := by
    obtain ⟨c,_,eq⟩ := rx
    exact eq ▸ confined c.val
  apply Classical.byContradiction
  intro small
  apply small
  apply enoughVertices nd ori R Q d smaller row
  intro w _ rw y yw arc
  apply Classical.byContradiction
  intro extra
  obtain ⟨c,reach,endEq⟩ := rw
  have fixed := F.unchanged ref (fun _ => True) reach
  change c.val.last = w at endEq
  subst w
  by_cases root : y = base.start
  · have back : E c.val.last c.val.start := (root.trans c.property.symm) ▸ arc
    have inside : MinOut E W d := by
      refine ⟨List.ne_nil_of_mem base.last_mem, ?_⟩
      intro v vw
      exact ⟨select W (E v), select_nodup nd _, confined (c.val.openAt back v vw),
        fun _ mem => mem_select.mp mem⟩
    exact small (orderBound E ori inside)
  · obtain ⟨v,ev⟩ := c.val.onto y
    have vw := c.val.pre_mem yw ev
    have vne : v ≠ c.val.last := fun e => root (ev.symm.trans ((congrArg c.val.succ e).trans c.property))
    have assigned := c.val.next_some.mpr ⟨vw,vne,ev⟩
    have edge : E c.val.last (c.val.succ v) := ev ▸ arc
    let c' : {a : System E W // a.start = base.start} :=
      ⟨c.val.switch v vw edge, (c.val.switch_start vw edge).trans c.property⟩
    have mobile : R v := ⟨c',.step reach trivial (fun _ tv tw =>
      c.val.switch_fixed vw edge tw tv),rfl⟩
    exact extra ((F.imageInvariant ref fixed y).mp ⟨v,mobile,assigned⟩)

end Thomasse.AllDegrees
