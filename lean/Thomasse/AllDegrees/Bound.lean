import Thomasse.AllDegrees.MarkedPath

namespace Thomasse.AllDegrees
universe u v
variable {V : Type u} {C : Type v} {E : V → V → Prop}

/-- Mark outneighbors outside B and also the successors of the marked
vertices in R. The extra marks are in B. A mark at the penultimate
position costs a missing arc into B, accounted for by the slack e. -/
theorem pathMarks (p : Path E) (ori : Oriented E) (Z : List V) (nd : Z.Nodup)
    (R B : V → Prop) {a e : Nat} (a2 : 2 ≤ a)
    (hit : ∀ y ∈ Z, E p.last y ∧ ¬ B y)
    (window : ∀ y ∈ Z, ∃ A L : List V, p.vertices = A ++ y::L ∧ (y::L).length ≤ a)
    (follow : ∀ x y, R x → (x,y) ∈ p.edges → B y)
    (strict : e = 0 → ∀ y, B y → E p.last y) :
    Z.length + (select Z R).length + 2 ≤ a + e := by
  classical
  let P := p.vertices
  have located : Z ⊆ P := by
    intro y hy
    obtain ⟨A,L,h,_⟩ := window y hy
    simp [P,h]
  have limits (x) (hx : x ∈ Z) : P.length-a ≤ P.idxOf x ∧ P.idxOf x+3 ≤ P.length := by
    obtain ⟨A,L,eq,small⟩ := window x hx
    have simple := (congrArg List.Nodup eq).mp p.simple
    have fresh : x ∉ A := fun h => (List.pairwise_append.mp simple).2.2 x h x (by simp) rfl
    have size : P.length = A.length + (x::L).length := by rw [show P = _ from eq,List.length_append]
    have idx : P.idxOf x = A.length := by simp [P,eq,List.idxOf_append,fresh]
    exact ⟨by omega,beforeLastTwo p ori (hit x hx).1 (located hx)⟩
  have distinct (x y) (hx : x ∈ Z) (hy : y ∈ Z) (eq : P.idxOf x = P.idxOf y) : x = y := by
    have h := getAtIndex (located hx)
    rw [eq,getAtIndex (located hy)] at h
    exact Option.some.inj h.symm
  let X := Z.map P.idxOf
  let Y := (select Z R).map (fun y => P.idxOf y + 1)
  have simple : (X ++ Y).Nodup := by
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr (nd.imp_of_mem ?_),
      List.pairwise_map.mpr ((select_nodup nd R).imp_of_mem ?_),?_⟩
    · intro x y hx hy ne eq
      exact ne (distinct _ _ hx hy eq)
    · intro x y hx hy ne eq
      exact ne (distinct _ _ (mem_select.mp hx).1 (mem_select.mp hy).1 (Nat.succ.inj eq))
    · intro i hi j hj eq
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hi
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
      obtain ⟨xz,xr⟩ := mem_select.mp hx
      have pair := stepAt (getAtIndex (located xz)) (eq ▸ getAtIndex (located hy))
      exact (hit _ hy).2 (follow x y xr pair)
  have bounds : X ++ Y ⊆ List.range' (P.length-a) (a+e-2) := by
    intro i hi
    suffices P.length-a ≤ i ∧ i+3 ≤ P.length+e from
      List.mem_range'.mpr ⟨i-(P.length-a),by omega,by rw [Nat.one_mul]; omega⟩
    rcases List.mem_append.mp hi with h|h
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      obtain ⟨lo,up⟩ := limits x hx
      exact ⟨lo,by omega⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨xz,xr⟩ := mem_select.mp hx
    obtain ⟨lo,up⟩ := limits x xz
    refine ⟨by omega,?_⟩
    by_cases small : P.idxOf x + 4 ≤ P.length + e
    · exact small
    have idx : P.idxOf x+1 < P.length := by omega
    have nxt := List.getElem?_eq_getElem idx
    have followed := follow _ _ xr (stepAt (getAtIndex (located xz)) nxt)
    have last : P[P.idxOf x+1+1]? = some p.last := by
      rw [show P.idxOf x+1+1=p.before.length by
        simp only [P,Path.vertices,List.length_append,List.length_singleton] at small up ⊢
        omega]
      simp [P,Path.vertices]
    exact False.elim (ori _ _ (steps_valid p.walk (stepAt nxt last))
      (strict (by omega) _ followed))
  have count := cardLE simple bounds
  simp only [X,Y,List.length_append,List.length_map,List.length_range'] at count
  omega

/-- Average on the intersection. If the estimate is tight then every
vertex in B must be an outneighbor. -/
theorem chooseEnd {W : List V} (nd : W.Nodup) (ori : Oriented E)
    (R B : V → Prop) {x : V} (rx : R x) (inside : ∀ y, B y → y ∈ W) :
    ∃ w, R w ∧ ∃ e : Nat,
      2*(select (select W B) (E w)).length +
        (select W (fun y => R y ∧ B y)).length + e ≤ 2*(select W B).length ∧
      (e = 0 → ∀ y, B y → E w y) := by
  classical
  let I := select W (fun y => R y ∧ B y)
  let D := select W B
  have dn : D.Nodup := select_nodup nd _
  by_cases empty : I = []
  · have bound := cardLE (select_nodup dn (E x)) (B := D) (fun _ h => (mem_select.mp h).1)
    change (select W (fun y => R y ∧ B y)) = [] at empty
    rw [empty,List.length_nil]
    by_cases all : ∀ y, B y → E x y
    · exact ⟨x,rx,0,by change 2*(select D (E x)).length + 0 + 0 ≤ 2*D.length; omega,fun _ => all⟩
    have missing : ∃ y, B y ∧ ¬ E x y := by
      apply Classical.byContradiction
      intro h
      exact all fun y hy => Classical.byContradiction fun g => h ⟨y,hy,g⟩
    obtain ⟨y,hy,no⟩ := missing
    have fresh : y ∉ select D (E x) := fun h => no (mem_select.mp h).2
    have lower := cardLE (List.nodup_cons.mpr ⟨fresh,select_nodup dn _⟩) (B := D) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact mem_select.mpr ⟨inside _ hy,hy⟩
      exact (mem_select.mp h).1)
    rw [List.length_cons] at lower
    exact ⟨x,rx,1,by change 2*(select D (E x)).length + 0 + 1 ≤ 2*D.length; omega,by simp⟩
  obtain ⟨w,wi,low⟩ := sparseRow ori (select_nodup nd _) empty
  change 2*(select I (E w)).length < I.length at low
  have eq : select D R = I := by simp [D,I,select,List.filter_filter,Bool.and_comm]
  have split := select_split D R
  rw [eq] at split
  have bound := cardLE (select_nodup dn (E w)) (B := select I (E w) ++ select D (fun y => ¬ R y))
    (by
      intro y hy
      obtain ⟨yd,edge⟩ := mem_select.mp hy
      by_cases ry : R y
      · exact List.mem_append_left _ (mem_select.mpr ⟨eq ▸ mem_select.mpr ⟨yd,ry⟩,edge⟩)
      exact List.mem_append_right _ (mem_select.mpr ⟨yd,ry⟩))
  rw [List.length_append] at bound
  refine ⟨w,(mem_select.mp wi).2.1,1,?_,by simp⟩
  change 2*(select D (E w)).length + I.length + 1 ≤ 2*D.length
  omega

/-- The same count works for one or two paths. In the two-path case
P is the joined path used only to count positions. -/
theorem degreeBound {W : List V} (nd : W.Nodup) (ori : Oriented E) {a : Nat} (a2 : 2 ≤ a)
    (F : EndFamily V C) (ref : C) (ok : C → Prop) (roots : List V) (P : C → Path E)
    (endW : ∀ c, F.freeEnd c ∈ W) (blank : ∀ c, F.next c (F.freeEnd c) = none)
    (last : ∀ c, (P c).last = F.freeEnd c)
    (window : ∀ c, F.Reach ref ok c → ∀ y ∈ W, E (F.freeEnd c) y →
      ¬ F.InImage ref (F.Ends ref ok) y → y ∉ roots →
      ∃ A L : List V, (P c).vertices = A ++ y::L ∧ (y::L).length ≤ a)
    (follow : ∀ c, F.Reach ref ok c → ∀ x y, F.Ends ref ok x → (x,y) ∈ (P c).edges →
      y ∈ W ∧ F.next c x = some y) :
    ∃ c, F.Reach ref ok c ∧
      2*(select W (E (F.freeEnd c))).length+3 ≤ W.length+a+roots.length := by
  let R := F.Ends ref ok
  let Q := F.InImage ref R
  let B := fun y => Q y ∨ y ∈ roots
  let D := select W B
  let I := select W (fun y => R y ∧ B y)
  let N := select W (fun y => ¬ R y ∧ ¬ B y)
  have count := F.headCount ref ok nd roots endW blank
  change D.length + 1 ≤ (select W R).length + roots.length at count
  have iden := select_union_size (W := W) R B
  change W.length + I.length = (select W R).length + D.length + N.length at iden
  have start : R (F.freeEnd ref) := ⟨ref,.start,rfl⟩
  obtain ⟨w,⟨c,reach,rfl⟩,e,low,strict⟩ := chooseEnd nd ori R (fun y => y ∈ D) start
    (fun _ h => (mem_select.mp h).1)
  have same : select W (fun y => y ∈ D) = D := by
    classical
    unfold D select
    apply List.filter_congr
    intro y hy
    simp [hy]
  have inter : select W (fun y => R y ∧ y ∈ D) = I := by
    classical
    unfold I D select
    apply List.filter_congr
    intro y hy
    simp [hy]
  rw [same,inter] at low
  let w := F.freeEnd c
  let Z := select W (fun y => E w y ∧ ¬ B y)
  have nz : Z.Nodup := select_nodup nd _
  have marks := pathMarks (P c) ori Z nz R (fun y => y ∈ D) (e := e) a2 (by
    intro y hy
    obtain ⟨_,hit,off⟩ := mem_select.mp hy
    rw [last]
    exact ⟨hit,fun h => off (mem_select.mp h).2⟩) (by
      intro y hy
      obtain ⟨yw,hit,off⟩ := mem_select.mp hy
      exact window c reach y yw hit (fun h => off (.inl h)) (fun h => off (.inr h))) (by
        intro x y rx edge
        obtain ⟨yw,used⟩ := follow c reach x y rx edge
        exact mem_select.mpr ⟨yw,.inl ((F.imageInvariant ref
          (F.unchanged ref ok reach) y).mp ⟨x,rx,used⟩)⟩) (by rw [last]; exact strict)
  have outside := cardLE (select_nodup nz (fun y => ¬ R y)) (B := N) (by
    intro y hy
    obtain ⟨yz,off⟩ := mem_select.mp hy
    exact mem_select.mpr ⟨(mem_select.mp yz).1,off,(mem_select.mp yz).2.2⟩)
  have split := select_split Z R
  have total := cardLE (select_nodup nd (E w)) (B := select D (E w) ++ Z) (by
    intro y hy
    obtain ⟨yw,hit⟩ := mem_select.mp hy
    by_cases yb : B y
    · exact List.mem_append_left _ (mem_select.mpr ⟨mem_select.mpr ⟨yw,yb⟩,hit⟩)
    exact List.mem_append_right _ (mem_select.mpr ⟨yw,hit,yb⟩))
  rw [List.length_append] at total
  refine ⟨c,reach,?_⟩
  change 2*(select D (E w)).length + I.length + e ≤ 2*D.length at low
  change 2*(select W (E w)).length+3 ≤ _
  omega

end Thomasse.AllDegrees
