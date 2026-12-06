import Thomasse.AllDegrees.Systems

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- If all outneighbors of mobile tails are in Q, and Q has fewer elements
than R, the orientation bound forces more than 2d vertices. -/
private theorem enoughVertices {W : List V} (nd : W.Nodup) (ori : Oriented E)
    (R Q : V → Prop) (d : Nat) (inhabitedRow : ∃ x ∈ W, R x)
    (smaller : (select W Q).length < (select W R).length)
    (deg : ∀ w ∈ W, R w → d ≤ (select W (E w)).length)
    (internal : ∀ w ∈ W, R w → ∀ y ∈ W, E w y → Q y) : 2*d < W.length := by
  classical
  let I := select W (fun w => R w ∧ Q w)
  let rest := select (select W R) (fun w => ¬ Q w)
  have same : select (select W R) Q = I := by
    simp [I, select, List.filter_filter, Bool.and_comm]
  have partition : I.length + rest.length = (select W R).length := by
    simpa [rest,same] using select_split (select W R) Q
  have disjoint := cardLE (A := rest) (B := select W (fun w => ¬ Q w))
    (select_nodup (select_nodup nd _) _) (by
      intro x hx
      obtain ⟨xr, xq⟩ := mem_select.mp hx
      exact mem_select.mpr ⟨(mem_select.mp xr).1,xq⟩)
  have whole := select_split W Q
  have empty (x : V) (xw : x ∈ W) (rx : R x) :
      select W (fun y => E x y ∧ ¬ Q y) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨yw, arc, no⟩ := mem_select.mp hy
    exact no (internal x xw rx y yw arc)
  obtain ⟨all,one⟩ := extraHeadBound ori W nd R Q d deg
  by_cases none : I = []
  · obtain ⟨x, xw, rx⟩ := inhabitedRow
    have h := all x xw rx
    dsimp only at h
    rw [empty x xw rx] at h
    simp only [none, List.length_nil] at partition h
    omega
  · obtain ⟨x, xi, h⟩ := one none
    obtain ⟨xw,rx,_⟩ := mem_select.mp xi
    dsimp only at h
    rw [empty x xw rx] at h
    change 2*d + I.length + 1 ≤ 2*([] : List V).length + 2*(select W Q).length at h
    simp only [List.length_nil] at h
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
  let R := F.Mobile ref (fun _ => True)
  let Q := F.InImage ref R
  have good : F.Qualifies ref (fun _ => True) R := F.mobileQualifies ref _ trivial
  have smaller : (select W Q).length < (select W R).length := by
    let L := (select W R).erase base.last
    have member : base.last ∈ select W R := mem_select.mpr ⟨base.last_mem,good.1⟩
    have size := cardLE (select_nodup nd Q) (B := L.map base.succ) (by
      intro y hy
      obtain ⟨v,vr,eq⟩ := (mem_select.mp hy).2
      obtain ⟨vw,vne,image⟩ := base.next_some.mp eq
      exact List.mem_map.mpr ⟨v,(List.mem_erase_of_ne vne).mpr (mem_select.mpr ⟨vw,vr⟩),image⟩)
    simp only [L,List.length_map,List.length_erase_of_mem member] at size
    have pos := List.length_pos_of_mem member
    omega
  have confined := confinedOnMaximum deg nd sub best
  have row (x : V) (_ : x ∈ W) (rx : R x) : d ≤ (select W (E x)).length := by
    obtain ⟨_,c,eq,_⟩ := good.2 x rx
    exact eq ▸ confined c.val
  apply Classical.byContradiction
  intro small
  apply small
  apply enoughVertices nd ori R Q d ⟨base.last,base.last_mem,good.1⟩ smaller row
  intro w _ rw y yw arc
  apply Classical.byContradiction
  intro extra
  obtain ⟨_,c,endEq,fixed⟩ := good.2 w rw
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
    have mobile : R v := by
      apply F.release ref (fun _ => True) trivial (c := c') trivial
      intro t nt tv
      have tw : t ≠ c.val.last := fun e => nt (e ▸ rw)
      exact (c.val.switch_fixed vw edge tw tv).trans (fixed t nt)
    exact extra ((F.imageInvariant ref fixed y).mp ⟨v,mobile,assigned⟩)

end Thomasse.AllDegrees
