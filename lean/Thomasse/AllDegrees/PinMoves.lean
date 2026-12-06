import Thomasse.AllDegrees.Pinned

namespace Thomasse.AllDegrees.Pinned
universe u
variable {V : Type u} {E : V → V → Prop} {W : List V} {a : Nat} {α β : V} {Y : V → Prop}
variable (p : Pinned E W a α β Y)

private def freePart (path : Path E) (inside : path.vertices ⊆ p.K.vertices) : Packing E where
  path := path
  spares := p.H.spares
  cycles := p.H.cycles
  simple := List.pairwise_append.mpr ⟨path.simple,(List.pairwise_append.mp p.H.simple).2.1,
    fun x hx _ hy eq => p.apart x (inside hx) (List.mem_append_right _ (eq ▸ hy))⟩

private theorem reverseRoots :
    (p.H.path.first = α ∧ p.K.first = β) ∨ (p.H.path.first = β ∧ p.K.first = α) :=
  p.roots.elim (fun h => .inr ⟨h.2,h.1⟩) (fun h => .inl ⟨h.2,h.1⟩)

/-- If the long free path hits both roots, it can become the pin. -/
theorem exchangePin (long : a < p.H.path.vertices.length) (back : E p.H.path.last p.H.path.first)
    (across : E p.H.path.last p.K.first) :
    ∃ q : Pinned E W a α β Y, q.H.path.last = p.K.last ∧ ∀ x, q.next x = p.next x := by
  let h := p.freePart p.K fun _ h => h
  let q : Pinned E W a α β Y := {
    H := h, K := p.H.path, legal := p.legal, roots := p.reverseRoots, toK := back, toH := across,
    pin := .inl long
    apart := by
      intro x xp xh
      rcases List.mem_append.mp xh with pin|spare
      · exact p.apart x pin (p.H.path_subset xp)
      · exact (List.pairwise_append.mp p.H.simple).2.2 x xp x spare rfl
    covers := by
      intro x
      apply Iff.trans _ (p.covers x)
      simp [h,freePart,Packing.support,or_left_comm] }
  refine ⟨q,rfl,?_⟩
  intro x
  apply next_congr
  intro y
  simp [q,h,edges,freePart,Packing.edges,or_left_comm]

/-- Transferring a suffix of the pin to the free end exchanges the two
roots. If the new pinned path is long, the old short-pin certificate is
unnecessary. The released predecessor is the new free end. -/
theorem transferSuffix {v y : V} (c : Cut p.K v y) (hit : E p.H.path.last y)
    (long : a < p.H.path.vertices.length+c.right.vertices.length) :
    ∃ q : Pinned E W a α β Y, q.H.path.last = v ∧
      ∀ x, x ≠ v → x ≠ p.H.path.last → q.next x = p.next x := by
  have left : c.left.vertices ⊆ p.K.vertices := fun _ h => c.vertices ▸ List.mem_append_left _ h
  have right : c.right.vertices ⊆ p.K.vertices := fun _ h => c.vertices ▸ List.mem_append_right _ h
  have parts := List.pairwise_append.mp ((congrArg List.Nodup c.vertices).mp p.K.simple)
  let k := p.H.path.append c.right ((congrArg (E p.H.path.last) c.head).mpr hit)
    (fun x hx hm => p.apart x (right hm) (p.H.path_subset hx))
  let h := p.freePart c.left left
  have kn : k.vertices = p.H.path.vertices ++ c.right.vertices := p.H.path.vertices_append ..
  let q : Pinned E W a α β Y := {
    H := h, K := k, legal := p.legal
    roots := by change (_ ∧ c.left.first = _) ∨ (_ ∧ c.left.first = _); rw [c.first]; exact p.reverseRoots
    toK := by change E c.right.last p.H.path.first; rw [c.last]; exact p.toH
    toH := by change E c.right.last c.left.first; rw [c.last,c.first]; exact p.toK
    pin := .inl (by rw [kn,List.length_append]; exact long)
    apart := by
      intro x xk xh
      rw [kn] at xk
      rcases List.mem_append.mp xk with xp|xr <;> rcases List.mem_append.mp xh with xl|xs
      · exact p.apart x (left xl) (p.H.path_subset xp)
      · exact (List.pairwise_append.mp p.H.simple).2.2 x xp x xs rfl
      · exact parts.2.2 x xl x xr rfl
      · exact p.apart x (right xr) (List.mem_append_right _ xs)
    covers := by
      intro x
      apply Iff.trans _ (p.covers x)
      simp [kn,c.vertices,h,freePart,Packing.support,or_comm,or_left_comm,or_assoc] }
  refine ⟨q,c.tail,?_⟩
  intro x xv xw
  apply next_congr
  intro z
  simp [q,h,k,edges,freePart,Packing.edges,c.edges,c.head,xv,xw,or_assoc,or_comm,or_left_comm]

/-- Every extra, nonroot head is in a short suffix of the free path or in
a suffix of the pin whose transfer would still leave a short pin. -/
theorem nonrootWindow (ref : Pinned E W a α β Y)
    (witness : (family E W a α β Y).Mobile ref (fun _ => True) p.H.path.last)
    (fixed : (family E W a α β Y).Agrees ref p ((family E W a α β Y).Mobile ref (fun _ => True)))
    {y : V} (yw : y ∈ W) (hit : E p.H.path.last y) (nonroot : ¬ (y = α ∨ y = β))
    (extra : ¬ (family E W a α β Y).InImage ref ((family E W a α β Y).Mobile ref (fun _ => True)) y) :
    (∃ A B : List V, p.H.path.vertices = A ++ y :: B ∧ (y::B).length ≤ a) ∨
    (∃ A B : List V, p.K.vertices = A ++ y :: B ∧ p.H.path.vertices.length+(y::B).length ≤ a) := by
  let F := family E W a α β Y
  let R := F.Mobile ref (fun _ => True)
  obtain ⟨v,old⟩ := (F.image p y).mpr ⟨yw,nonroot⟩
  have external : ¬ R v := fun rv => extra ((F.imageInvariant ref fixed y).mp ⟨v,rv,old⟩)
  have release (q : Pinned E W a α β Y) (last : q.H.path.last = v)
      (agree : ∀ x, x ≠ v → x ≠ p.H.path.last → q.next x = p.next x) : False := by
    apply external
    rw [← last]
    apply F.release ref (fun _ => True) trivial (c := q) trivial
    intro x nx ne
    exact (agree x (fun eq => ne (eq.trans last.symm)) (fun eq => nx (eq ▸ witness))).trans (fixed x nx)
  rcases List.mem_append.mp (p.next_iff.mp old) with pinned|free
  · obtain ⟨c⟩ := cutPath p.K pinned
    have rs : c.right.vertices = y :: c.right.edges.map Prod.snd := by rw [c.right.rootList,c.head]
    refine .inr ⟨c.left.vertices,c.right.edges.map Prod.snd,c.vertices.trans
      (congrArg (List.append c.left.vertices) rs),?_⟩
    rw [← rs]
    apply Nat.le_of_not_gt
    intro long
    obtain ⟨q,last,agree⟩ := p.transferSuffix c hit long
    exact release q last agree
  · rcases List.mem_append.mp free with path|spare
    · obtain ⟨c⟩ := cutPath p.H.path path
      have rs : c.right.vertices = y :: c.right.edges.map Prod.snd := by rw [c.right.rootList,c.head]
      refine .inl ⟨c.left.vertices,c.right.edges.map Prod.snd,c.vertices.trans
        (congrArg (List.append c.left.vertices) rs),?_⟩
      rw [← rs]
      apply Nat.le_of_not_gt
      intro long
      obtain ⟨h,lp,cs,cover,agree⟩ := detachSuffix p.H c hit
      have legal : h.GirthAtLeast (a+1) := by
        intro D hd
        rw [cs] at hd
        exact (List.mem_cons.mp hd).elim (fun e => e ▸ long) (p.legal _)
      let q := p.withFree h (lp ▸ c.first) (fun x => cover ▸ Iff.rfl) legal
      exact release q (lp ▸ c.tail) (fun x xv xw => p.withFree_fixed h _ _ _ (agree x xv xw))
    · obtain ⟨C,hc,arc⟩ := List.mem_flatMap.mp spare
      obtain ⟨h,root,last,cs,_,mem,agree⟩ := openSpare p.H hc arc hit
      let q := p.withFree h root mem (fun D hd => p.legal _ (cs.mem_iff.mpr (List.mem_cons_of_mem _ hd)))
      exact False.elim (release q last (fun x xv xw => p.withFree_fixed h _ _ _ (agree x xv xw)))

end Thomasse.AllDegrees.Pinned
