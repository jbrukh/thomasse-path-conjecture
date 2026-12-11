import Thomasse.AllDegrees.Bound

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- The start costs one exceptional vertex only if an end can hit it. -/
theorem fixedStartBound {W : List V} (nd : W.Nodup) (ori : Oriented E)
    {a : Nat} (a2 : 2 ≤ a) {root : V} (ref : OnSupport E W root a)
    (roots : List V) (hits : ∀ c : OnSupport E W root a, E c.val.path.last root → root ∈ roots) :
    ∃ c : OnSupport E W root a, (legalEnds E W root a).Reach ref (fun _ => True) c ∧
      2*(select W (E c.val.path.last)).length + 3 ≤ W.length + a + roots.length := by
  let F := legalEnds E W root a
  let ok := fun _ : OnSupport E W root a => True
  let R := F.Ends ref ok
  have endW (c : OnSupport E W root a) : F.freeEnd c ∈ W :=
    (c.property.2.1 _).mp (c.val.path_subset (by simp [Path.vertices] : c.val.path.last ∈ c.val.path.vertices))
  have window (c : OnSupport E W root a) (reach : F.Reach ref ok c) (y) (yw : y ∈ W)
      (edge : E c.val.path.last y) (extra : ¬ F.InImage ref R y) (off : y ∉ roots) :
      ∃ A B : List V, c.val.path.vertices = A ++ y :: B ∧ (y :: B).length ≤ a := by
    have ne : y ≠ root := fun e => off (e.symm ▸ hits c (e ▸ edge))
    have fixed := F.unchanged ref ok reach
    obtain ⟨v,old⟩ := (F.image c y).mpr ⟨yw,ne⟩
    have outside : ¬ R v := fun rv => extra ((F.imageInvariant ref fixed y).mp ⟨v,rv,old⟩)
    have release (p : Packing E) (rootEq : p.path.first = c.val.path.first) (last : p.path.last = v)
        (legal : p.GirthAtLeast (a+1)) (cover : ∀ x, x ∈ p.support ↔ x ∈ c.val.support)
        (agree : ∀ x, x ≠ v → x ≠ c.val.path.last → p.next x = c.val.next x) : False := by
      let new : OnSupport E W root a := ⟨p,rootEq.trans c.property.1,
        fun x => (cover x).trans (c.property.2.1 x),legal⟩
      have eq : F.freeEnd new = v := last
      apply outside
      exact ⟨new,.step reach trivial (fun x hx hw =>
        agree x (fun e => hx (e.trans eq.symm)) hw),eq⟩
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
  obtain ⟨c,h,b⟩ := degreeBound nd ori a2 F ref ok roots (fun c => c.val.path) endW
    (fun c => c.val.endBlank) (fun _ => rfl) window (by
      intro c _ x y _ arc
      have edge : (x,y) ∈ c.val.edges := List.mem_append_left _ arc
      exact ⟨(c.property.2.1 _).mp (c.val.edgeHeads.mem_iff.mp
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,edge,rfl⟩))),c.val.next_iff.mpr edge⟩)
  exact ⟨c,h,b⟩

theorem onePathBound {W : List V} (nd : W.Nodup) (ori : Oriented E)
    {a : Nat} (a3 : 3 ≤ a) {root : V} (ref : OnSupport E W root a) :
    ∃ c : OnSupport E W root a, (legalEnds E W root a).Reach ref (fun _ => True) c ∧
      2*(select W (E c.val.path.last)).length + 2 ≤ W.length + a := by
  obtain ⟨c,h,b⟩ := fixedStartBound nd ori (by omega) ref [root] (by simp)
  refine ⟨c,h,?_⟩
  change 2*(select W (E c.val.path.last)).length + 3 ≤ W.length+a+1 at b
  omega

theorem singleStartImpossible {W : List V} (nd : W.Nodup) (ori : Oriented E)
    {a d : Nat} (a3 : 3 ≤ a) (size : W.length+a ≤ 2*d) {root : V}
    (ref : OnSupport E W root a)
    (degree : ∀ c : OnSupport E W root a, d ≤ (select W (E c.val.path.last)).length) : False := by
  obtain ⟨c,_,bound⟩ := onePathBound nd ori a3 ref
  have lower := degree c
  omega

end Thomasse.AllDegrees
