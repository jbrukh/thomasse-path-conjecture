import Thomasse.AllDegrees.Prefix

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem Path.rootList (p : Path E) : p.vertices = p.first :: p.edges.map Prod.snd := by
  have h := heads_steps p.before p.last
  rw [walkHead p.walk] at h
  exact h.symm

/-- A repeated description of the same simple list fixes the position of the
last vertex of its left piece. -/
theorem prefixOrder {W A B U D : List V} {v : V} (nd : W.Nodup)
    (protectedPrefix : W = A ++ B) (cut : W = U ++ v :: D) (protectedEnd : v ∈ A) :
    U.length + 1 ≤ A.length := by
  classical
  have parts := List.pairwise_append.mp ((congrArg List.Nodup cut).mp nd)
  have fresh : v ∉ U := fun h => parts.2.2 v h v (by simp) rfl
  have eq₁ : W.idxOf v = A.idxOf v := by rw [protectedPrefix,List.idxOf_append,if_pos protectedEnd]
  have eq₂ : W.idxOf v = U.length := by simp [cut,List.idxOf_append,fresh]
  have lo := List.idxOf_lt_length protectedEnd
  omega

abbrev OnSupport (E : V → V → Prop) (W : List V) (root : V) (a : Nat) :=
  {p : Packing E // p.path.first = root ∧ (∀ x, x ∈ p.support ↔ x ∈ W) ∧ p.GirthAtLeast (a+1)}

noncomputable def legalEnds (E : V → V → Prop) (W : List V) (root : V) (a : Nat) :
    EndFamily V (OnSupport E W root a) := packingFamily E W root (fun p => p.GirthAtLeast (a+1))

/-- Every extra head in a witness begins a suffix of the free path of order
at most a. The only protected tails are the prescribed initial walk. -/
theorem extraSuffix {T : List V} {d a : Nat} (s : ReservedSupport E T d a)
    (ori : Oriented E) (deg : MinOut E T d)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    {root : V} (ref c : OnSupport E s.p.support root a) (A : List V) {t : V}
    (prefixWalk : Walk (fun x y => ref.val.next x = some y) ref.val.path.first A t)
    (initial : ref.val.path.last ∉ A)
    (short : A ≠ [] → 2*d + A.length < s.p.support.length + a)
    (mobileEnd : (legalEnds E s.p.support root a).Mobile ref (fun v => v ∉ A) c.val.path.last)
    (fixed : (legalEnds E s.p.support root a).Agrees ref c
      ((legalEnds E s.p.support root a).Mobile ref (fun v => v ∉ A)))
    {y : V} (yw : y ∈ s.p.support) (arc : E c.val.path.last y)
    (extra : ¬ (legalEnds E s.p.support root a).InImage ref
      ((legalEnds E s.p.support root a).Mobile ref (fun v => v ∉ A)) y) :
    ∃ B L : List V, c.val.path.vertices = B ++ y :: L ∧ (y :: L).length ≤ a := by
  classical
  let F := legalEnds E s.p.support root a
  let R := F.Mobile ref (fun v => v ∉ A)
  have good := F.mobileQualifies ref (fun v => v ∉ A) initial
  have pref := fixedPrefix ref.val c.val (c.property.1.trans ref.property.1.symm) prefixWalk
    (fun v hv => fixed v (fun rv => (good.2 v rv).1 hv))
  obtain ⟨tail,first⟩ := pref
  by_cases atRoot : y = root
  · have eq : y = c.val.path.first := atRoot.trans c.property.1.symm
    have close := c.val.path.close (eq ▸ arc)
    refine ⟨[],c.val.path.edges.map Prod.snd,by simpa [eq] using c.val.path.rootList,?_⟩
    rw [eq,← c.val.path.rootList]
    apply Nat.le_of_not_gt
    intro long
    let cycles := c.val.path.vertices :: c.val.spares
    exact s.noCover ori deg cycles c.val.simple (by
      intro C hc
      exact (List.mem_cons.mp hc).elim (fun e => e ▸ close) (c.val.cycles C)) (by
      intro C hc
      exact (List.mem_cons.mp hc).elim (fun e => e ▸ long) (c.property.2.2 C)) c.property.2.1
  obtain ⟨v,old⟩ := (F.image c y).mpr ⟨yw,atRoot⟩
  have outside : ¬ R v := fun rv => extra ((F.imageInvariant ref fixed y).mp ⟨v,rv,old⟩)
  have release (q : Packing E) (source : q.path.first = c.val.path.first)
      (last : q.path.last = v) (legal : q.GirthAtLeast (a+1))
      (mem : ∀ x, x ∈ q.support ↔ x ∈ c.val.support)
      (agree : ∀ x, x ≠ v → x ≠ c.val.path.last → q.next x = c.val.next x)
      (eligible : v ∉ A) : False := by
    let next : OnSupport E s.p.support root a :=
      ⟨q,source.trans c.property.1,fun x => (mem x).trans (c.property.2.1 x),legal⟩
    have lastEq : F.freeEnd next = v := last
    apply outside
    rw [← lastEq]
    apply F.release ref (fun x => x ∉ A) initial (c := next) (lastEq ▸ eligible)
    intro x nx ne
    have xv : x ≠ v := fun eq => ne (eq.trans lastEq.symm)
    have xw : x ≠ c.val.path.last := fun eq => nx (eq ▸ mobileEnd)
    exact (agree x xv xw).trans (fixed x nx)
  rcases List.mem_append.mp (c.val.next_iff.mp old) with path|spare
  · obtain ⟨cut⟩ := cutPath c.val.path path
    have suffix : cut.right.vertices = y :: cut.right.edges.map Prod.snd := by
      rw [cut.right.rootList,cut.head]
    refine ⟨cut.left.vertices,cut.right.edges.map Prod.snd,cut.vertices.trans
      (congrArg (List.append cut.left.vertices) suffix),?_⟩
    rw [← suffix]
    apply Nat.le_of_not_gt
    intro long
    obtain ⟨q,lp,cs,supp,agree⟩ := detachSuffix c.val cut arc
    have legal : q.GirthAtLeast (a+1) := by
      intro C hc
      rw [cs] at hc
      exact (List.mem_cons.mp hc).elim (fun e => e ▸ long) (c.property.2.2 C)
    by_cases protectedV : v ∈ A
    · have cutEq : c.val.path.vertices = cut.left.before ++ v :: cut.right.vertices := by
        rw [cut.vertices]; simp [Path.vertices,cut.tail]
      have bound := prefixOrder c.val.path.simple first cutEq protectedV
      have required := s.pathLower cap q (fun x => supp ▸ c.property.2.1 x) legal
      rw [lp] at required
      simp only [Path.vertices,List.length_append,List.length_singleton] at required
      have small := short (List.ne_nil_of_mem protectedV)
      omega
    · exact release q (lp ▸ cut.first) (lp ▸ cut.tail) legal (fun x => supp ▸ Iff.rfl) agree protectedV
  · obtain ⟨C,hc,incoming⟩ := List.mem_flatMap.mp spare
    have vc : v ∈ C := tails_cycleEdges C ▸ (List.mem_map.mpr ⟨(v,y),incoming,rfl⟩)
    obtain ⟨q,source,last,cs,_,mem,agree⟩ := openSpare c.val hc incoming arc
    apply False.elim
    apply release q source last (fun D h => c.property.2.2 D (cs.mem_iff.mpr (List.mem_cons_of_mem _ h))) mem agree
    intro protectedV
    have onPath : v ∈ c.val.path.vertices := first ▸ List.mem_append_left _ protectedV
    exact (List.pairwise_append.mp c.val.simple).2.2 v onPath v
      (List.mem_flatten.mpr ⟨C,hc,vc⟩) rfl

end Thomasse.AllDegrees
