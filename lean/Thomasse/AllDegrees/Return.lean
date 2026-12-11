import Thomasse.AllDegrees.Large

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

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
  reserved : F ∈ s.F
  chosen : Packing E
  same : ∀ x, x ∈ chosen.support ↔ x ∈ s.p.support
  legal : chosen.GirthAtLeast (a+1)
  k : Nat
  b : Nat
  k_large : 2 ≤ k
  k_eq : k + 2*d = s.p.support.length + a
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


/-- Open one cycle of order a as a path, leaving the long cycles intact. -/
theorem ReservedSupport.cycleCap {T : List V} {d a : Nat} (s : ReservedSupport E T d a)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    (D : List (List V)) (cy : ∀ C ∈ D, Cycle E C) (nd : D.flatten.Nodup)
    (inside : D.flatten ⊆ s.p.support) (long : ∀ C ∈ D, a+1 ≤ C.length) :
    D.flatten.length + a ≤ 2*d := by
  obtain ⟨C,R,eq⟩ := List.exists_cons_of_ne_nil s.nonempty
  have cf : C ∈ s.F := by simp [eq]
  obtain ⟨cycle,order⟩ := s.cycles C cf
  obtain ⟨y,ys,he⟩ := List.exists_cons_of_ne_nil cycle.2.1
  obtain ⟨L,z,walk,n,sub,len⟩ := rotate E cycle (by simp [he] : y ∈ C)
  let p : Path E := ⟨y,L,z,walk,n⟩
  have inc : p.vertices ⊆ s.F.flatten := fun _ hx => List.mem_flatten.mpr ⟨C,cf,sub hx⟩
  let q : Packing E := ⟨p,D,cy,List.pairwise_append.mpr ⟨n,nd,fun x hx v hv e =>
    s.avoids v (inside hv) (e ▸ inc hx)⟩⟩
  have bound := cap q (List.append_subset.mpr
    ⟨fun _ h => s.internal (inc h),fun _ h => s.sub (inside h)⟩) long
  simp only [q,Packing.support,p,Path.vertices,List.length_append,List.length_singleton] at bound
  omega

/-- The cycle bound leaves at least |W| - (2d-a) vertices on the path. -/
theorem ReservedSupport.pathLower {T : List V} {d a : Nat} (s : ReservedSupport E T d a)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    (q : Packing E) (mem : ∀ x, x ∈ q.support ↔ x ∈ s.p.support)
    (legal : q.GirthAtLeast (a+1)) :
    s.p.support.length + a ≤ 2*d + q.path.vertices.length := by
  have bound := s.cycleCap cap q.spares q.cycles (List.pairwise_append.mp q.simple).2.1
    (fun {x} h => (mem x).mp (List.mem_append_right _ h)) legal
  have same : s.p.support.length ≤ q.support.length :=
    cardLE s.p.simple (B := q.support) fun {x} h => (mem x).mpr h
  rw [show q.support = q.path.vertices ++ q.spares.flatten from rfl,List.length_append] at same
  omega

/-- Keep all but the last vertex of a prefix outside the rearranged
support. The local degree bound forces a return into these fixed vertices. -/
theorem buildReturn {T : List V} {d a : Nat} (s : ReservedSupport E T d a)
    (ori : Oriented E) (deg : MinOut E T d) (a3 : 3 ≤ a)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    Nonempty (ReturnData E T d a) := by
  classical
  let W := s.p.support
  -- Trim just enough vertices from the path to leave at most 2*d-a+1.
  let k := W.length+a-2*d
  have plen : k ≤ s.p.path.vertices.length := by
    have h := s.pathLower cap s.p (fun _ => Iff.rfl) s.legal
    change W.length+a ≤ _ at h
    dsimp [k]
    omega
  let A := s.p.path.before.take (k-1)
  let D := s.p.path.before.drop (k-1)
  have al : A.length = k-1 := by
    simp only [A,List.length_take]
    simp only [Path.vertices,List.length_append,List.length_singleton] at plen
    omega
  have ad : s.p.path.before = A ++ D := (List.take_append_drop _ _).symm
  obtain ⟨t,initial,tail⟩ := splitWalk E (A := A) (B := D) (ad ▸ s.p.path.walk)
  let S := (D ++ [s.p.path.last]) ++ s.p.spares.flatten
  have ws : W = A ++ S := by simp [W,S,Packing.support,Path.vertices,ad]
  have parts := List.pairwise_append.mp ((congrArg List.Nodup ws).mp s.p.simple)
  let q : Packing E := ⟨⟨t,D,s.p.path.last,tail,(List.pairwise_append.mp parts.2.1).1⟩,
    s.p.spares,s.p.cycles,parts.2.1⟩
  let short : OnSupport E S t a := ⟨q,rfl,fun _ => Iff.rfl,s.legal⟩
  obtain ⟨u,_,low⟩ := onePathBound parts.2.1 ori a3 short
  have sl : W.length = A.length+S.length := by rw [ws,List.length_append]
  have few : (select S (E u.val.path.last)).length < d := by dsimp [k] at al; omega
  have simple : (A ++ u.val.support).Nodup := List.pairwise_append.mpr
    ⟨parts.1,u.val.simple,fun x hx y hy => parts.2.2 x hx y ((u.property.2.1 y).mp hy)⟩
  have walk : Walk E s.p.path.first (A ++ u.val.path.before) u.val.path.last :=
    join E initial ((congrArg (fun v => Walk E v u.val.path.before u.val.path.last) u.property.1).mp u.val.path.walk)
  let P := A ++ u.val.path.vertices
  have ps : (P ++ u.val.spares.flatten).Nodup := by
    simpa only [P,Packing.support,List.append_assoc] using simple
  let path : Path E := ⟨_,_,_,walk,by
    rw [List.append_assoc]
    exact (List.pairwise_append.mp ps).1⟩
  have pm : path.vertices = P := List.append_assoc ..
  let chosen : Packing E := ⟨path,u.val.spares,u.val.cycles,by rw [pm]; exact ps⟩
  have shape : chosen.support = A ++ u.val.support := by
    change path.vertices ++ u.val.spares.flatten = _
    rw [pm]
    exact List.append_assoc ..
  have same (v) : v ∈ chosen.support ↔ v ∈ W := by
    rw [shape,ws,List.mem_append,List.mem_append,u.property.2.1 v]
  have legal : chosen.GirthAtLeast (a+1) := u.property.2.2
  have back : ∃ v ∈ A, E path.last v := by
    apply Classical.byContradiction
    intro no
    have endW := (same path.last).mp (chosen.path_subset (by simp [chosen,Path.vertices]))
    obtain ⟨L,n,h,out⟩ := deg.2 _ (s.sub endW)
    apply Nat.not_le_of_lt few
    refine Nat.le_trans h (cardLE n ?_)
    intro y hy
    obtain ⟨yt,edge⟩ := out y hy
    have yw := s.confined chosen same legal y yt edge
    change y ∈ W at yw
    rw [ws] at yw
    exact mem_select.mpr ⟨(List.mem_append.mp yw).resolve_left (fun m => no ⟨y,m,edge⟩),edge⟩
  obtain ⟨v,va,ve⟩ := back
  -- The forced return certifies that at least one vertex was trimmed.
  have kGood : 2 ≤ k := by have lt := List.idxOf_lt_length va; omega
  have kExact : k+2*d = W.length+a := by dsimp [k] at kGood ⊢; omega
  have vp : v ∈ path.vertices := pm ▸ List.mem_append_left _ va
  obtain ⟨y,yp,ye,earliest⟩ := firstHead (P := path.vertices) (E path.last) ⟨v,vp,ve⟩
  have early : path.vertices.idxOf y + 1 < k := by
    have h := earliest v vp ve
    have lt := List.idxOf_lt_length va
    have vpos : path.vertices.idxOf v = A.idxOf v := by simp [pm,P,List.idxOf_append,va]
    rw [vpos] at h
    omega
  obtain ⟨B,L,eq⟩ := List.mem_iff_append.mp yp
  obtain ⟨piece,ys,endEq,list⟩ := pathSuffix path eq
  have noY : y ∉ B := by
    have nd := List.pairwise_append.mp ((congrArg List.Nodup eq).mp path.simple)
    exact fun h => nd.2.2 y h y (by simp) rfl
  have idx : path.vertices.idxOf y = B.length := by simp [eq,List.idxOf_append,noY]
  have bound : path.vertices.length = B.length + piece.vertices.length := by simp [eq,list]
  have equal : chosen.support.length = W.length :=
    Nat.le_antisymm (cardLE chosen.simple (fun {x} h => (same x).mp h))
      (cardLE s.p.simple fun {x} h => (same x).mpr h)
  change (path.vertices ++ chosen.spares.flatten).length = W.length at equal
  rw [List.length_append] at equal
  let b := path.vertices.length-k
  have enough : k ≤ path.vertices.length := by
    have h := s.pathLower cap chosen same legal
    change W.length + a ≤ 2*d + path.vertices.length at h
    omega
  have sub : piece.vertices ⊆ path.vertices := by rw [eq,list]; exact List.subset_append_right _ _
  have closes : E piece.last piece.first := by rw [endEq,ys]; exact ye
  have upper : piece.vertices.length ≤ a := by
    apply Nat.le_of_not_gt
    intro long
    have blocks := List.pairwise_append.mp chosen.simple
    have lim := s.cycleCap cap (piece.vertices :: chosen.spares)
      (fun C hc => (List.mem_cons.mp hc).elim (fun e => e ▸ piece.close closes) (chosen.cycles _))
      (List.pairwise_append.mpr ⟨piece.simple,blocks.2.1,fun x hx => blocks.2.2 x (sub hx)⟩)
      (fun x hx => (same x).mp (List.mem_append.mpr ((List.mem_append.mp hx).imp
        (fun h => sub h) id))) (fun C hc => (List.mem_cons.mp hc).elim (fun e => e ▸ long) (legal _))
    rw [List.flatten_cons,List.length_append] at lim
    omega
  obtain ⟨cycle,rest,feq⟩ := List.exists_cons_of_ne_nil s.nonempty
  refine ⟨⟨s,cycle,by simp [feq],chosen,same,legal,k,b,kGood,kExact,
    by change path.vertices.length = _; dsimp [b]; omega,piece,
    ⟨B,eq.trans (congrArg (List.append B) list.symm)⟩,endEq,closes,
    by dsimp [b]; omega,upper,?_,?_⟩⟩
  · intro z zp hit
    have best := earliest z zp hit
    change z ∈ path.vertices at zp
    rw [eq] at zp
    rcases List.mem_append.mp zp with zb|zl
    · have small := List.idxOf_lt_length zb
      have sameIndex : path.vertices.idxOf z = B.idxOf z := by simp [eq,List.idxOf_append,zb]
      omega
    · exact list ▸ zl
  · dsimp only [b]
    omega

end Thomasse.AllDegrees
