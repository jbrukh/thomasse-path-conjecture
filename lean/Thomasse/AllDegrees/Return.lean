import Thomasse.AllDegrees.MarkedPath

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- Each vertex of an initial walk is either its root or has its predecessor
in the list of tails of that walk. -/
theorem prefixHeads {next : V → Option V} {r t : V} {A : List V}
    (w : Walk (fun u v => next u = some v) r A t) {v : V} (hv : v ∈ A ++ [t]) :
    v = r ∨ ∃ u ∈ A, next u = some v := by
  induction w with
  | stop => exact .inl (by simpa using hv)
  | @step x z L y arc tail ih =>
    rcases List.mem_cons.mp hv with eq|mem
    · exact .inl eq
    rcases ih mem with eq|⟨u,hm,h⟩
    · exact .inr ⟨x,by simp,eq ▸ arc⟩
    · exact .inr ⟨u,List.mem_cons_of_mem _ hm,h⟩

theorem pathSuffix (p : Path E) {B : List V} {y : V} {L : List V}
    (eq : p.vertices = B ++ y :: L) :
    ∃ piece : Path E, piece.first = y ∧ piece.last = p.last ∧ piece.vertices = y :: L := by
  induction B generalizing p with
  | nil =>
    have h := p.rootList.symm.trans eq
    exact ⟨p,(List.cons.inj h).1,rfl,eq⟩
  | cons b B ih =>
    obtain ⟨x,A,z,w,nd⟩ := p
    cases w with
    | stop =>
      have h := congrArg List.length eq
      simp [Path.vertices] at h
    | @step x u A z edge w =>
      have e := (List.cons.inj eq).2
      exact ih ⟨u,A,z,w,(List.nodup_cons.mp nd).2⟩ e

/-- The simultaneous objects used after the fixed-prefix argument. J is
the short suffix cycle, P is the whole chosen path and U is the union of
its long spare cycles. -/
structure ReturnData (E : V → V → Prop) (T : List V) (d a : Nat) where
  s : ReservedSupport E T d a
  F : List V
  one : s.F = [F]
  chosen : Packing E
  same : ∀ x, x ∈ chosen.support ↔ x ∈ s.p.support
  legal : chosen.GirthAtLeast (a+1)
  k : Nat
  b : Nat
  k_large : 2 ≤ k
  k_eq : k + 2*d = s.p.support.length + a
  b_pos : 0 < b
  pathOrder : chosen.path.vertices.length = k+b
  J : Path E
  suffix : ∃ B : List V, chosen.path.vertices = B ++ J.vertices
  endEq : J.last = chosen.path.last
  closes : E J.last J.first
  j_lower : b+2 ≤ J.vertices.length
  j_upper : J.vertices.length ≤ a
  allHeads : ∀ y ∈ chosen.path.vertices, E chosen.path.last y → y ∈ J.vertices
  spareOrder : chosen.spares.flatten.length + a + b = 2*d

private theorem firstHead {P : List V} (H : V → Prop)
    (existsHead : ∃ y ∈ P, H y) [DecidableEq V] :
    ∃ y ∈ P, H y ∧ ∀ v ∈ P, H v → P.idxOf y ≤ P.idxOf v := by
  obtain ⟨w,wp,hw⟩ := existsHead
  obtain ⟨_,⟨y,yp,hy,rfl⟩,best⟩ := leastValue
    (P := fun n => ∃ v ∈ P, H v ∧ P.idxOf v = n) ⟨_,w,wp,hw,rfl⟩
  exact ⟨y,yp,hy,fun v hv ev => best _ ⟨v,hv,ev,rfl⟩⟩

private theorem returnFromReference {T : List V} {d a : Nat} (s : ReservedSupport E T d a)
    (p : Packing E) (covers : ∀ x, x ∈ p.support ↔ x ∈ s.p.support)
    (legal : p.GirthAtLeast (a+1)) (plen : d+2 ≤ p.path.vertices.length)
    (ori : Oriented E) (deg : MinOut E T d) (a3 : 3 ≤ a) (smallA : a+2 ≤ d)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    Nonempty (ReturnData E T d a) := by
  classical
  let W := s.p.support
  let k := W.length + a - 2*d
  have kMax : k ≤ a := by have h := s.cap; dsimp [k,W]; omega
  let ref : OnSupport E W p.path.first a := ⟨p,rfl,covers,legal⟩
  let F := legalEnds E W p.path.first a
  let A := p.path.before.take (k-1)
  have alen : A.length = k-1 := by
    simp only [A,List.length_take]
    simp [Path.vertices] at plen
    omega
  have pnd := List.pairwise_append.mp p.path.simple
  have initial : p.path.last ∉ A := fun m => pnd.2.2 _ (List.take_subset _ _ m) _ (by simp) rfl
  obtain ⟨t,walk,_⟩ := splitWalk _ (A := A) (B := p.path.before.drop (k-1)) (by
    simpa [A] using p.pathAssignments)
  let R := F.Mobile ref (fun v => v ∉ A)
  let Q := F.InImage ref R
  let I := select W (fun w => R w ∧ Q w)
  let Z := select W (fun w => ¬ R w ∧ ¬ Q w)
  let H := fun w => select W (fun y => E w y ∧ ¬ Q y)
  have good : F.Qualifies ref (fun v => v ∉ A) R := F.mobileQualifies ref _ initial
  have orient := orientationRows s.p.simple ori R Q d 1 (by
    intro w ww rw
    obtain ⟨_,c,endEq,_⟩ := good.2 w rw
    change c.val.path.last = w at endEq
    obtain ⟨L,nd,num,heads⟩ := deg.2 w (s.sub ww)
    apply Nat.le_trans num (cardLE nd ?_)
    intro y hy
    obtain ⟨yt,e⟩ := heads y hy
    exact mem_select.mpr ⟨s.confined c.val c.property.2.1 c.property.2.2 y yt (endEq ▸ e),e⟩)
    (oneBlank s.p.simple ref R good.1)
  have rootNotQ : ¬ Q p.path.first := by
    rintro ⟨u,_,arc⟩
    exact ((F.image ref _).mp ⟨u,arc⟩).2 rfl
  have frozen (v : V) (m : v ∈ A ++ [t]) : ¬ Q v := by
    rcases prefixHeads walk m with rfl|⟨u,ua,edge⟩
    · exact rootNotQ
    rintro ⟨x,rx,ed⟩
    exact (good.2 x rx).1 ((F.unique ref u x v edge ed) ▸ ua)
  have selectWitness : ∃ c : OnSupport E W p.path.first a,
      R c.val.path.last ∧ F.Agrees ref c R ∧
      2*d+Z.length+1 ≤ 2*(H c.val.path.last).length+W.length ∧
      (c = ref ∨ Q c.val.path.last) := by
    by_cases empty : I = []
    · exact ⟨ref,good.1,fun _ _ => rfl,orient.1 empty _ ((covers _).mp
        (p.path_subset (by simp [ref,Path.vertices]))) good.1,Or.inl rfl⟩
    · obtain ⟨w,wi,lower⟩ := orient.2 empty
      obtain ⟨_,hr,hq⟩ := mem_select.mp wi
      obtain ⟨_,c,h,fixed⟩ := good.2 w hr
      change c.val.path.last = w at h
      subst w
      change 2*d+Z.length+1+1 ≤ 2*(H c.val.path.last).length+W.length at lower
      exact ⟨c,hr,fixed,by omega,Or.inr hq⟩
  obtain ⟨c,hr,fixed,lower,choice⟩ := selectWitness
  let P := c.val.path.vertices
  let X := positions P (H c.val.path.last)
  have protectedPrefix := fixedPrefix p c.val c.property.1 walk
    (fun v m => fixed v (fun rv => (good.2 v rv).1 m))
  obtain ⟨tail,pm⟩ := protectedPrefix
  have memA (v : V) (hv : v ∈ A) : v ∈ Z := by
    have m : v ∈ P := by change v ∈ c.val.path.vertices; rw [pm]; exact List.mem_append_left _ hv
    exact mem_select.mpr ⟨(c.property.2.1 _).mp (c.val.path_subset m),
      fun rv => (good.2 v rv).1 hv, frozen v (List.mem_append_left _ hv)⟩
  have suffix (y : V) (yw : y ∈ W) (edge : E c.val.path.last y) (extra : ¬ Q y) :=
    extraSuffix s ori deg cap ref c A walk initial (by
      intro ne
      have positive := List.length_pos_iff.mpr ne
      dsimp [k,W] at alen
      omega) hr fixed yw edge extra
  obtain ⟨ndx,bounds,hits⟩ := markedPath s.p.simple ori ref c R fixed Q suffix (fun _ => Iff.rfl)
  have overlapBound : (overlaps X).length ≤ Z.length := by
    have inc : overlaps X ⊆ positions P Z := by
      intro j hj
      obtain ⟨v,hv,nr,nq,eq⟩ := hits j hj
      exact List.mem_map.mpr ⟨v,mem_select.mpr ⟨(mem_select.mp hv).1,nr,nq⟩,eq⟩
    simpa using cardLE (select_nodup ndx _) inc
  have win := freeWindow X ndx P.length a bounds
  have count : X.length = (H c.val.path.last).length := positions_length ..
  have kGood : 2 ≤ k := by dsimp [k]; omega
  have kExact : k+2*d = W.length+a := by dsimp [k] at *; omega
  have pLong : k < P.length := by
    rcases choice with eq|inQ
    · subst c; change k < p.path.vertices.length; omega
    · have no : c.val.path.last ∉ A ++ [t] := fun m => frozen _ m inQ
      have endMem : c.val.path.last ∈ A ++ t :: tail :=
        pm ▸ (by simp [Path.vertices] : c.val.path.last ∈ c.val.path.vertices)
      have endTail : c.val.path.last ∈ tail := by
        rw [List.mem_append,List.mem_singleton] at no
        simp only [List.mem_append,List.mem_cons] at endMem
        rcases endMem with z|(z|z)
        · exact False.elim (no (.inl z))
        · exact False.elim (no (.inr z))
        · exact z
      have length : P.length = A.length + (tail.length+1) := by simp [P,pm]
      have z := List.length_pos_of_mem endTail
      omega
  have beyond : (select (overlaps X) (fun j => k ≤ j)).length + (k-1) ≤ Z.length := by
    let rest := select Z (fun v => v ∉ A)
    have inc : select (overlaps X) (fun j => k ≤ j) ⊆ positions P rest := by
      intro j jm
      obtain ⟨hj,large⟩ := mem_select.mp jm
      obtain ⟨v,hv,nr,nq,eq⟩ := hits j hj
      have inside : v ∈ Z := mem_select.mpr ⟨(mem_select.mp hv).1,nr,nq⟩
      refine List.mem_map.mpr ⟨v,mem_select.mpr ⟨inside,?_⟩,eq⟩
      intro va
      have small := List.idxOf_lt_length va
      change P.idxOf v + 1 = j at eq
      simp [P,pm,List.idxOf_append,va] at eq
      omega
    have size := cardLE (select_nodup (select_nodup ndx _) _) inc
    rw [positions_length] at size
    change (select (overlaps X) (fun j => k ≤ j)).length ≤ rest.length at size
    have none : (A ++ rest).Nodup := List.pairwise_append.mpr
      ⟨(List.take_sublist ..).nodup pnd.1,select_nodup (select_nodup s.p.simple _) _,
        fun x hx y hy e => (mem_select.mp hy).2 (e ▸ hx)⟩
    have limit := cardLE none (B := Z) (List.append_subset.mpr ⟨fun _ h => memA _ h,fun _ h => (mem_select.mp h).1⟩)
    simp only [List.length_append] at limit
    omega
  obtain ⟨j,jx,jlow,_⟩ := earlyOverlap X ndx P.length a k Z.length bounds (by omega) beyond (by omega)
  obtain ⟨v,hv,vj⟩ := List.mem_map.mp jx
  change P.idxOf v + 1 = j at vj
  obtain ⟨B,L,veq,_⟩ := suffix v (mem_select.mp hv).1 (mem_select.mp hv).2.1 (mem_select.mp hv).2.2
  have vp : v ∈ P := by change v ∈ c.val.path.vertices; simp [veq]
  obtain ⟨y,yp,ye,earliest⟩ := firstHead (P := c.val.path.vertices) (E c.val.path.last) ⟨v,vp,(mem_select.mp hv).2.1⟩
  have first := earliest v vp (mem_select.mp hv).2.1
  have early : P.idxOf y + 1 < k := by change P.idxOf y ≤ P.idxOf v at first; omega
  have ya : y ∈ A := by
    apply Classical.byContradiction
    intro no
    change P.idxOf y + 1 < k at early
    simp [P,pm,List.idxOf_append,no] at early
    omega
  obtain ⟨B,L,eq,short⟩ := suffix y ((c.property.2.1 _).mp (c.val.path_subset yp)) ye
    (frozen _ (List.mem_append_left _ ya))
  obtain ⟨piece,ys,endEq,list⟩ := pathSuffix c.val.path eq
  have noY : y ∉ B := by
    have nd := List.pairwise_append.mp ((congrArg List.Nodup eq).mp c.val.path.simple)
    exact fun h => nd.2.2 y h y (by simp) rfl
  have idx : P.idxOf y = B.length := by simp [P,eq,List.idxOf_append,noY]
  have bound : P.length = B.length + piece.vertices.length := by simp [P,eq,list]
  let b := P.length - k
  have one := s.uniqueReserve (by change 2*d < W.length + a; omega)
  obtain ⟨cycle,rest,feq⟩ := List.exists_cons_of_ne_nil s.nonempty
  have singleton : s.F = [cycle] := by
    rw [feq] at one ⊢
    have len : rest.length + 1 = 1 := one
    have nil : rest = [] := List.length_eq_zero_iff.mp (by omega)
    rw [nil]
  have equalLength : c.val.support.length = W.length :=
    Nat.le_antisymm (cardLE c.val.simple (fun {x} h => (c.property.2.1 x).mp h))
      (cardLE s.p.simple fun {x} h => (c.property.2.1 x).mpr h)
  refine ⟨⟨s,cycle,singleton,c.val,c.property.2.1,c.property.2.2,k,b,kGood,kExact,by dsimp [b]; omega,
    by change P.length = _; dsimp [b]; omega,piece,⟨B,eq.trans (congrArg (List.append B) list.symm)⟩,
    endEq,by rw [endEq,ys]; exact ye,by dsimp [b]; omega,list ▸ short,?_,?_⟩⟩
  · intro u up hit
    have best := earliest u up hit
    change P.idxOf y ≤ P.idxOf u at best
    rw [eq] at up
    rcases List.mem_append.mp up with ub|ul
    · have small := List.idxOf_lt_length ub
      have equal : P.idxOf u = B.idxOf u := by simp [P,eq,List.idxOf_append,ub]
      omega
    · exact list ▸ ul
  · rw [Packing.support,List.length_append] at equalLength
    change P.length + c.val.spares.flatten.length = W.length at equalLength
    dsimp [b]; omega

theorem buildReturn {T : List V} {d a : Nat} (s : ReservedSupport E T d a)
    (pos : 0 < d) (ori : Oriented E) (deg : MinOut E T d) (a3 : 3 ≤ a) (smallA : a+2 ≤ d)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    Nonempty (ReturnData E T d a) := by
  classical
  obtain ⟨p,covers,legal,plen⟩ := s.referencePath pos ori deg
  exact returnFromReference s p covers legal plen ori deg a3 smallA cap

/-- Sections 3–4. Use the reference path from Lemma 7 to fix the prefix
and construct the return in Lemma 9. -/
theorem counterexampleReturn {T : List V} {d : Nat} (pos : 0 < d) (ori : Oriented E)
    (deg : MinOut E T d) (strong : Strong E T) (ceiling : ¬ Long E T (2*d)) :
    ∃ a, 3 ≤ a ∧ a+2 ≤ d ∧
      (∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) ∧
      Nonempty (ReturnData E T d a) := by
  obtain ⟨a,large,cap⟩ := selectThreshold ori deg ceiling
  obtain ⟨s⟩ := reserveCycles large cap
  obtain ⟨p,covers,legal,plen,lo,hi⟩ := s.referenceBounds pos ori deg strong ceiling
  exact ⟨a,lo,hi,cap,returnFromReference s p covers legal plen ori deg lo hi cap⟩

end Thomasse.AllDegrees
