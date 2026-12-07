import Thomasse.AllDegrees.Switches
import Thomasse.AllDegrees.Positions

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem Packing.endBlank (p : Packing E) : p.next p.path.last = none := by
  cases h : p.next p.path.last with
  | none => rfl
  | some y =>
    have no := (List.nodup_cons.mp (p.edgeTails.nodup_iff.mpr p.simple)).1
    exact False.elim (no (List.mem_map.mpr ⟨_,p.next_iff.mp h,rfl⟩))

theorem Packing.pathAssignments (p : Packing E) :
    Walk (fun x y => p.next x = some y) p.path.first p.path.before p.path.last := by
  have w := walkOfSteps (E := fun x y => p.next x = some y) p.path.before p.path.last (by
    intro e he
    obtain ⟨x,y⟩ := e
    exact p.next_iff.mpr (List.mem_append_left _ he))
  rwa [walkHead p.path.walk] at w

/-- A walk in a partial function must be a prefix of the walk ending
at a blank, if both start at the same vertex. -/
theorem walkPrefix {next : V → Option V} {x t w : V} {A B : List V}
    (whole : Walk (fun u v => next u = some v) x A w)
    (part : Walk (fun u v => next u = some v) x B t)
    (endBlank : next w = none) : ∃ tail, A ++ [w] = B ++ t :: tail := by
  induction part generalizing A with
  | stop =>
    cases whole with
    | stop => exact ⟨[],rfl⟩
    | step _ _ => exact ⟨_,rfl⟩
  | @step x z B t arc path ih =>
    cases whole with
    | stop => simp_all
    | step e rem =>
      have eq := Option.some.inj (e.symm.trans arc)
      subst z
      obtain ⟨L,h⟩ := ih rem
      exact ⟨L,congrArg (List.cons x) h⟩

/-- Agreement on the tails of a specified initial walk forces that
entire initial segment, including its last head, on the witness path. -/
theorem fixedPrefix (ref p : Packing E) (same : p.path.first = ref.path.first)
    {A : List V} {t : V} (prefixWalk : Walk (fun u v => ref.next u = some v) ref.path.first A t)
    (fixed : ∀ v ∈ A, p.next v = ref.next v) : ∃ tail, p.path.vertices = A ++ t :: tail := by
  apply walkPrefix p.pathAssignments _ p.endBlank
  exact same ▸ mapWalk prefixWalk (fun u hu v h => (fixed u hu).trans h)

/-- Each vertex in a directed cycle cover on W can be exposed as the
end of a system on exactly W. -/
theorem coverEnds (F : List (List V)) (cy : ∀ C ∈ F, Cycle E C) (nd : F.flatten.Nodup)
    {a : Nat} (legal : ∀ C ∈ F, a+1 ≤ C.length) {x : V} (inF : x ∈ F.flatten) :
    ∃ p : Packing E, p.path.last = x ∧ p.GirthAtLeast (a+1) ∧
      ∀ t, t ∈ p.support ↔ t ∈ F.flatten := by
  obtain ⟨C,hc,xc⟩ := List.mem_flatten.mp inF
  obtain ⟨first,L,walk,simple,sub,all⟩ := ending E (cy C hc) xc
  let path : Path E := ⟨first,L,x,walk,simple⟩
  obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp hc
  let cs := A ++ B
  have perm : F.Perm (C :: cs) := eq ▸ List.perm_middle
  have parts := List.pairwise_append.mp (perm.flatten.nodup_iff.mp nd)
  have inc : cs ⊆ F := fun _ h => perm.mem_iff.mpr (List.mem_cons_of_mem _ h)
  let p : Packing E := ⟨path,cs,fun C h => cy C (inc h),List.pairwise_append.mpr
    ⟨simple,parts.2.1,fun v hv y hy => parts.2.2 v (sub hv) y hy⟩⟩
  refine ⟨p,rfl,fun C h => legal C (inc h),?_⟩
  intro v
  change v ∈ path.vertices ++ cs.flatten ↔ v ∈ F.flatten
  rw [perm.flatten.mem_iff]
  simp only [List.flatten_cons,List.mem_append]
  exact or_congr ⟨fun h => sub h,fun h => all h⟩ Iff.rfl

/-- A closed all-long cover on the confined support is impossible by
summing outdegrees. Its exposed ends may have different starts. -/
theorem ReservedSupport.noCover {T : List V} {d a : Nat} (s : ReservedSupport E T d a)
    (ori : Oriented E) (deg : MinOut E T d) (F : List (List V)) (nd : F.flatten.Nodup)
    (cy : ∀ C ∈ F, Cycle E C) (legal : ∀ C ∈ F, a+1 ≤ C.length)
    (spans : ∀ x, x ∈ F.flatten ↔ x ∈ s.p.support) : False := by
  have minDeg : MinOut E s.p.support d := by
    refine ⟨List.ne_nil_of_mem (s.p.path_subset (walkFirst s.p.path.walk)),?_⟩
    intro x hx
    obtain ⟨p,endEq,girth,mem⟩ := coverEnds F cy nd legal ((spans x).mpr hx)
    obtain ⟨L,ns,large,out⟩ := deg.2 x (s.sub hx)
    refine ⟨L,ns,large,?_⟩
    intro y hy
    obtain ⟨yt,arc⟩ := out y hy
    exact ⟨s.confined p (fun t => (mem t).trans (spans t)) girth y yt (endEq ▸ arc),arc⟩
  have large := orderBound E ori minDeg
  have small := s.cap
  omega

/-- The end of a longest path on the confined support closes a cycle
of order at least d+2 inside that path. -/
private theorem ReservedSupport.referenceCycle {T : List V} {d a : Nat} (s : ReservedSupport E T d a)
    (pos : 0 < d) (ori : Oriented E) (deg : MinOut E T d) :
    ∃ p : Packing E, (∀ x, x ∈ p.support ↔ x ∈ s.p.support) ∧ p.GirthAtLeast (a+1) ∧
      ∃ D, Cycle E D ∧ D ⊆ p.path.vertices ∧ d+2 ≤ D.length := by
  let ok := fun p : Packing E => (∀ x, x ∈ p.support ↔ x ∈ s.p.support) ∧ p.GirthAtLeast (a+1)
  let sizes := fun k => ∃ p, ok p ∧ p.path.vertices.length = k
  have bound (p : Packing E) (good : ok p) : p.path.vertices.length ≤ s.p.support.length :=
    cardLE p.path.simple (fun {x} h => (good.1 x).mp (p.path_subset h))
  have existsP : ok s.p := ⟨fun _ => Iff.rfl,s.legal⟩
  obtain ⟨_,⟨p,okp,rfl⟩,best⟩ := maximum sizes s.p.support.length
    ⟨_,bound _ existsP,s.p,existsP,rfl⟩
  have trapped : ¬ ∃ y ∈ T, E p.path.last y ∧ y ∉ p.path.vertices := by
    rintro ⟨y,yt,arc,no⟩
    have onW := s.confined p okp.1 okp.2 y yt arc
    have yp := (okp.1 y).mpr onW
    obtain ⟨C,hc,yc⟩ := List.mem_flatten.mp ((List.mem_append.mp yp).resolve_left no)
    have heads := (heads_cycleEdges C).mem_iff.mpr yc
    obtain ⟨⟨v,y'⟩,incoming,rfl⟩ := List.mem_map.mp heads
    obtain ⟨q,_,_,cs,⟨gain,_⟩,mem,_⟩ := openSpare p hc incoming arc
    have okq : ok q := ⟨fun x => (mem x).trans (okp.1 x),
      fun D h => okp.2 D (cs.mem_iff.mpr (List.mem_cons_of_mem _ h))⟩
    have longest := best q.path.vertices.length (bound q okq) ⟨q,okq,rfl⟩
    have nonempty := List.length_pos_of_mem yc
    omega
  obtain ⟨C,cy,sub,size⟩ := trappedOriented E ori pos deg p.path.walk p.path.simple
    (fun x h => s.sub ((okp.1 x).mp (p.path_subset h))) trapped
  exact ⟨p,okp.1,okp.2,C,cy,sub,size⟩

theorem ReservedSupport.referencePath {T : List V} {d a : Nat} (s : ReservedSupport E T d a)
    (pos : 0 < d) (ori : Oriented E) (deg : MinOut E T d) :
    ∃ p : Packing E, (∀ x, x ∈ p.support ↔ x ∈ s.p.support) ∧ p.GirthAtLeast (a+1) ∧
      d+2 ≤ p.path.vertices.length := by
  obtain ⟨p,same,legal,_,cy,inside,size⟩ := s.referenceCycle pos ori deg
  exact ⟨p,same,legal,Nat.le_trans size (cardLE cy.1 inside)⟩

/-- Lemma 7. Join the cycle closed by the reference path to any reserved
order-a cycle. The path ceiling gives the threshold bound on that same support. -/
theorem ReservedSupport.referenceBounds {T : List V} {d a : Nat} (s : ReservedSupport E T d a)
    (pos : 0 < d) (ori : Oriented E) (deg : MinOut E T d) (strong : Strong E T)
    (ceiling : ¬ Long E T (2*d)) :
    ∃ p : Packing E, (∀ x, x ∈ p.support ↔ x ∈ s.p.support) ∧ p.GirthAtLeast (a+1) ∧
      d+2 ≤ p.path.vertices.length ∧ 3 ≤ a ∧ a+2 ≤ d := by
  obtain ⟨p,same,legal,D,dc,ds,dsize⟩ := s.referenceCycle pos ori deg
  obtain ⟨C,rest,eq⟩ := List.exists_cons_of_ne_nil s.nonempty
  have hc : C ∈ s.F := by simp [eq]
  have inF : C ⊆ s.F.flatten := fun _ h => List.mem_flatten.mpr ⟨C,hc,h⟩
  obtain ⟨cc,clen⟩ := s.cycles C hc
  have inW : D ⊆ s.p.support := fun x h => (same x).mp (p.path_subset (ds h))
  have out : Outside T C D := ⟨fun _ h => s.sub (inW h),fun x hx ci => s.avoids x (inW hx) (inF ci)⟩
  have joined := twoCyclePath strong cc (fun _ h => s.internal (inF h)) dc out
  have short : D.length + C.length - 1 < 2*d :=
    Nat.lt_of_not_ge (fun le => ceiling (mono E (fun _ h => h) le joined))
  have lower := cycleLength ori cc
  exact ⟨p,same,legal,Nat.le_trans dsize (cardLE dc.1 ds),by omega,by omega⟩

end Thomasse.AllDegrees
