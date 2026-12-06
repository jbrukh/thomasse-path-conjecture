import Thomasse.AllDegrees.Predecessors

namespace Thomasse.AllDegrees
universe u v
variable {V : Type u} {C : Type v} {E : V → V → Prop}

/-- Read an overlap of position marks as a pair of actual consecutive
vertices, with the unique assignment supplied by the path. -/
theorem positionPair (p : Path E) (M : List V) (sub : M ⊆ p.vertices) {j : Nat}
    (inPair : j ∈ overlaps (positions p.vertices M)) :
    ∃ x ∈ M, ∃ y ∈ M, (x,y) ∈ p.edges ∧ position p.vertices x = j := by
  classical
  obtain ⟨one,two⟩ := mem_select.mp inPair
  obtain ⟨x,hx,qx⟩ := List.mem_map.mp one
  obtain ⟨y,hy,qy⟩ := List.mem_map.mp two
  change p.vertices.idxOf x + 1 = j at qx
  change p.vertices.idxOf y + 1 = j+1 at qy
  have eq : p.vertices.idxOf x + 1 = p.vertices.idxOf y := by omega
  exact ⟨x,hx,y,hy,stepAt (getAtIndex (sub hx)) (eq ▸ getAtIndex (sub hy)),qx⟩

/-- Translate a bound on the order of the suffix at a mark into a bound
on the doubled number of marked outneighbors of the free end. -/
theorem freeCount (p : Path E) (M : List V) (nd : M.Nodup) (ori : Oriented E)
    (a : Nat) (head : ∀ x ∈ M, E p.last x)
    (suffix : ∀ x ∈ M, ∃ A B : List V, p.vertices = A ++ x :: B ∧ (x :: B).length ≤ a) :
    2*M.length ≤ min p.vertices.length a - 1 + (overlaps (positions p.vertices M)).length := by
  classical
  have sub : M ⊆ p.vertices := by
    intro x hx
    obtain ⟨A,B,eq,_⟩ := suffix x hx
    simp [eq]
  have bounds (j) (hj : j ∈ positions p.vertices M) :
      0 < j ∧ p.vertices.length < j+a ∧ j+2 ≤ p.vertices.length := by
    obtain ⟨x,hx,h⟩ := List.mem_map.mp hj
    change p.vertices.idxOf x + 1 = j at h
    have endBound := beforeLastTwo p ori (head x hx) (sub hx)
    obtain ⟨A,B,eq,len⟩ := suffix x hx
    have no : x ∉ A := fun m =>
      (List.pairwise_append.mp ((congrArg List.Nodup eq).mp p.simple)).2.2 x m x (by simp) rfl
    have size : p.vertices.length = A.length + (B.length+1) := by simp [eq]
    have idx : p.vertices.idxOf x = A.length := by simp [eq,List.idxOf_append,no]
    simp only [List.length_cons] at len
    omega
  simpa only [positions_length] using freeWindow _ (positions_nodup nd sub) _ a bounds

/-- Inject the overlapping positions into any list Z containing the earlier
vertex of each consecutive marked pair. -/
theorem chargeOverlaps (p : Path E) (M Z : List V) (nd : M.Nodup) (sub : M ⊆ p.vertices)
    (charge : ∀ x ∈ M, ∀ y ∈ M, (x,y) ∈ p.edges → x ∈ Z) :
    (overlaps (positions p.vertices M)).length ≤ Z.length := by
  classical
  have inc : overlaps (positions p.vertices M) ⊆ positions p.vertices Z := by
    intro j hj
    obtain ⟨x,xm,y,ym,pair,eq⟩ := positionPair p M sub hj
    exact List.mem_map.mpr ⟨x,charge x xm y ym pair,eq⟩
  simpa using cardLE (select_nodup (positions_nodup nd sub) _) inc

/-- A common starting vertex for a legal system is impossible on a support
of size at most 2d-a-1 when every attainable end has internal degree d. -/
theorem singleStartImpossible {W : List V} (nd : W.Nodup) (ori : Oriented E)
    {a d : Nat} (a3 : 3 ≤ a) (size : W.length+a+1 ≤ 2*d) {root : V}
    (ref : OnSupport E W root a)
    (degree : ∀ c : OnSupport E W root a, d ≤ (select W (E c.val.path.last)).length) : False := by
  classical
  let F := legalEnds E W root a
  let R := F.Mobile ref (fun _ => True)
  let Q := F.InImage ref R
  let Z := select W (fun w => ¬ R w ∧ ¬ Q w)
  let H := fun w => select W (fun y => E w y ∧ ¬ Q y)
  have good : F.Qualifies ref (fun _ => True) R := F.mobileQualifies ref _ trivial
  have row := orientationRows nd ori R Q d 1 (by
    intro w _ rw
    obtain ⟨_,c,e,_⟩ := good.2 w rw
    change c.val.path.last = w at e
    exact e ▸ degree c) (oneBlank nd ref R good.1)
  have winner : ∃ w, R w ∧ 2*d+Z.length+1 ≤ 2*(H w).length+W.length := by
    by_cases empty : select W (fun w => R w ∧ Q w) = []
    · exact ⟨ref.val.path.last,good.1,row.1 empty _ ((ref.property.2.1 _).mp
        (ref.val.path_subset (by simp [Path.vertices]))) good.1⟩
    · obtain ⟨w,mem,bound⟩ := row.2 empty
      change 2*d+Z.length+1+1 ≤ 2*(H w).length+W.length at bound
      exact ⟨w,(mem_select.mp mem).2.1,by omega⟩
  obtain ⟨w,wr,lower⟩ := winner
  obtain ⟨_,c,endEq,fixed⟩ := good.2 w wr
  change c.val.path.last = w at endEq
  subst w
  let M := select (H c.val.path.last) (fun y => y ≠ root)
  have ndm : M.Nodup := select_nodup (select_nodup nd _) _
  have constraints {y} (hy : y ∈ M) : y ∈ W ∧ E c.val.path.last y ∧ ¬ Q y ∧ y ≠ root := by
    obtain ⟨hm,ne⟩ := mem_select.mp hy
    obtain ⟨yw,arc,nq⟩ := mem_select.mp hm
    exact ⟨yw,arc,nq,ne⟩
  have window (y) (hy : y ∈ M) :
      ∃ A B : List V, c.val.path.vertices = A ++ y :: B ∧ (y :: B).length ≤ a := by
    obtain ⟨yw,edge,extra,ne⟩ := constraints hy
    obtain ⟨v,old⟩ := (F.image c y).mpr ⟨yw,ne⟩
    have outside : ¬ R v := fun rv => extra ((F.imageInvariant ref fixed y).mp ⟨v,rv,old⟩)
    have release (p : Packing E) (rootEq : p.path.first = c.val.path.first) (last : p.path.last = v)
        (legal : p.GirthAtLeast (a+1)) (cover : ∀ x, x ∈ p.support ↔ x ∈ c.val.support)
        (agree : ∀ x, x ≠ v → x ≠ c.val.path.last → p.next x = c.val.next x) : False := by
      let new : OnSupport E W root a := ⟨p,rootEq.trans c.property.1,
        fun x => (cover x).trans (c.property.2.1 x),legal⟩
      have eq : F.freeEnd new = v := last
      apply outside
      rw [← eq]
      apply F.release ref (fun _ => True) trivial (c := new) trivial
      intro x nx ne
      exact (agree x (fun same => ne (same.trans eq.symm)) (fun same => nx (same ▸ wr))).trans (fixed x nx)
    rcases List.mem_append.mp (c.val.next_iff.mp old) with path|spare
    · obtain ⟨cut⟩ := cutPath c.val.path path
      have vertices : cut.right.vertices = y :: cut.right.edges.map Prod.snd := by
        rw [cut.right.rootList,cut.head]
      refine ⟨cut.left.vertices,cut.right.edges.map Prod.snd,cut.vertices.trans
        (congrArg (List.append cut.left.vertices) vertices),?_⟩
      rw [← vertices]
      apply Nat.le_of_not_gt
      intro long
      obtain ⟨new,lp,cs,cover,agree⟩ := detachSuffix c.val cut edge
      exact release new (lp ▸ cut.first) (lp ▸ cut.tail) (by
        intro D h; rw [cs] at h
        exact (List.mem_cons.mp h).elim (fun e => e ▸ long) (c.property.2.2 _))
        (fun x => cover ▸ Iff.rfl) agree
    · obtain ⟨C,hc,arc⟩ := List.mem_flatMap.mp spare
      obtain ⟨new,rootEq,last,cs,_,cover,agree⟩ := openSpare c.val hc arc edge
      exact False.elim (release new rootEq last
        (fun D h => c.property.2.2 _ (cs.mem_iff.mpr (List.mem_cons_of_mem _ h))) cover agree)
  have located : M ⊆ c.val.path.vertices := by
    intro y hy
    obtain ⟨A,B,h,_⟩ := window y hy
    simp [h]
  have cn := freeCount c.val.path M ndm ori a (fun _ h => (constraints h).2.1) window
  have ch := chargeOverlaps c.val.path M Z ndm located (by
    intro x hx y hy pair
    have old : c.val.next x = some y := c.val.next_iff.mpr (List.mem_append_left _ pair)
    exact mem_select.mpr ⟨(constraints hx).1,
      F.overlapOutside ref fixed (constraints hx).2.2.1 (constraints hy).2.2.1 old⟩)
  have rem := cardLE (select_nodup nd (fun y => E c.val.path.last y ∧ ¬ Q y)) (B := M ++ [root]) (by
    intro y h
    by_cases eq : y = root
    · exact List.mem_append_right _ (by simp [eq])
    · exact List.mem_append_left _ (mem_select.mpr ⟨h,eq⟩))
  change (H c.val.path.last).length ≤ (M ++ [root]).length at rem
  simp only [List.length_append,List.length_singleton] at rem
  omega

end Thomasse.AllDegrees
