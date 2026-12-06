import Thomasse.AllDegrees.Orbits
import Thomasse.Reduction

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem leastValue {P : Nat → Prop} (existsValue : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, P k → n ≤ k := by
  obtain ⟨n,hn⟩ := existsValue
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ k, k < n ∧ P k
    · obtain ⟨k,lt,hk⟩ := earlier
      exact ih k lt hk
    · exact ⟨n,hn,fun k hk => Nat.le_of_not_gt (fun lt => earlier ⟨k,lt,hk⟩)⟩

theorem cycleLength {C : List V} (ori : Oriented E) (cy : Cycle E C) : 3 ≤ C.length := by
  obtain ⟨_, ne, x, w⟩ := cy
  match C with
  | [] => contradiction
  | [a] => cases w with | step edge tail => cases tail; exact False.elim (ori _ _ edge edge)
  | [a,b] =>
    cases w with | step e1 t => cases t with | step e2 t => cases t; exact False.elim (ori _ _ e1 e2)
  | _ :: _ :: _ :: _ => simp

theorem twoCyclePath {T C D : List V} (strong : Strong E T)
    (cc : Cycle E C) (cs : C ⊆ T) (dc : Cycle E D) (outside : Outside T C D) :
    Long E T (D.length + C.length - 1) := by
  obtain ⟨a,as',ha⟩ := List.exists_cons_of_ne_nil dc.2.1
  obtain ⟨b,bs,hb⟩ := List.exists_cons_of_ne_nil cc.2.1
  have ad : a ∈ D := by simp [ha]
  have bc : b ∈ C := by simp [hb]
  obtain ⟨L,walk,ls⟩ := strong a (outside.1 ad) b (cs bc)
  obtain ⟨x,M,w,nd,sub,covers⟩ := ending E dc ad
  exact linkCycles E dc outside cc cs walk ls bc ⟨x,M,w,nd,
    ⟨fun _ h => outside.1 (sub h),fun v h => outside.2 v (sub h)⟩,initialSelf sub covers⟩

namespace Path
variable (p : Path E)
theorem isLong {T : List V} {d : Nat} (sub : p.vertices ⊆ T)
    (size : d < p.vertices.length) : Long E T d := by
  refine ⟨p.first,p.before,p.last,p.walk,p.simple,sub,?_⟩
  simp [vertices] at size
  omega

def append (q : Path E) (edge : E p.last q.first)
    (disjoint : ∀ x ∈ p.vertices, x ∉ q.vertices) : Path E where
  first := p.first
  before := p.before ++ p.last :: q.before
  last := q.last
  walk := join E p.walk (.step edge q.walk)
  simple := by
    rw [show (p.before ++ p.last :: q.before) ++ [q.last] = p.vertices ++ q.vertices by simp [vertices]]
    exact List.pairwise_append.mpr ⟨p.simple,q.simple,fun x hx y hy eq => disjoint x hx (eq ▸ hy)⟩

@[simp] theorem vertices_append {q : Path E} (edge : E p.last q.first) (h) :
    (p.append q edge h).vertices = p.vertices ++ q.vertices := by simp [vertices,append]

def one (E : V → V → Prop) (x : V) : Path E := ⟨x,[],x,.stop x,by simp⟩

end Path

namespace Packing
variable (p : Packing E)

def GirthAtLeast (a : Nat) : Prop := ∀ C ∈ p.spares, a ≤ C.length

theorem path_subset : p.path.vertices ⊆ p.support := List.subset_append_left _ _

theorem cycle_subset {C : List V} (hc : C ∈ p.spares) : C ⊆ p.support :=
  fun _ hv => List.mem_append_right _ (List.mem_flatten.mpr ⟨C,hc,hv⟩)

theorem freshExtension {y : V} (fresh : y ∉ p.support) (edge : E p.path.last y) :
    ∃ t : Packing E, t.spares = p.spares ∧ t.path.vertices = p.path.vertices ++ [y] ∧
      t.support.length = p.support.length + 1 ∧ ∀ v, v ∈ t.support ↔ v = y ∨ v ∈ p.support := by
  let q := Path.one E y
  have apart : ∀ v ∈ p.path.vertices, v ∉ q.vertices := by
    intro v hv hy
    exact fresh ((by simpa [q,Path.one,Path.vertices] using hy : v = y) ▸ p.path_subset hv)
  let newPath := p.path.append q edge apart
  have verts : newPath.vertices = p.path.vertices ++ [y] := p.path.vertices_append edge apart
  obtain ⟨_,cycles,cross⟩ := List.pairwise_append.mp p.simple
  let t : Packing E := ⟨newPath,p.spares,p.cycles,List.pairwise_append.mpr ⟨newPath.simple,cycles,by
    intro a ha b hb eq
    rw [verts] at ha
    rcases List.mem_append.mp ha with old|add
    · exact cross a old b hb eq
    · have ey : b = y := eq.symm.trans (by simpa using add)
      exact fresh (List.mem_append_right _ (ey ▸ hb))⟩⟩
  refine ⟨t,rfl,verts,?_,?_⟩
  · change (newPath.vertices ++ p.spares.flatten).length = (p.path.vertices ++ p.spares.flatten).length + 1
    rw [verts]; simp; omega
  · intro v
    change v ∈ newPath.vertices ++ p.spares.flatten ↔ v = y ∨ v ∈ p.path.vertices ++ p.spares.flatten
    rw [verts]
    simp [or_left_comm,or_assoc,or_comm]

/-- Open an entire spare cycle at a head of the free end. The support
is preserved and the number of cycles drops by one. -/
theorem absorb {C : List V} (hc : C ∈ p.spares) {y : V} (hy : y ∈ C) (edge : E p.path.last y) :
    ∃ t : Packing E, t.spares ⊆ p.spares ∧ t.spares.length + 1 = p.spares.length ∧
      t.support.length = p.support.length ∧ p.spares.Perm (C :: t.spares) ∧
      ∀ x, x ∈ t.support ↔ x ∈ p.support := by
  obtain ⟨B,D,eq⟩ := List.mem_iff_append.mp hc
  let rest := B ++ D
  have perm : p.spares.Perm (C :: rest) := eq ▸ List.perm_middle
  have permv := List.Perm.append_left p.path.vertices perm.flatten
  have parts := List.pairwise_append.mp (permv.nodup_iff.mp p.simple)
  have spareParts := List.pairwise_append.mp parts.2.1
  obtain ⟨M,z,walk,simple,inside,size⟩ := rotate E (p.cycles _ hc) hy
  let q : Path E := ⟨y,M,z,walk,simple⟩
  have all : C ⊆ q.vertices := by
    intro v hv
    apply Classical.byContradiction
    intro missing
    have bound := cardLE (List.nodup_cons.mpr ⟨missing,q.simple⟩) (B := C) (List.cons_subset.mpr ⟨hv,inside⟩)
    simp [q,Path.vertices,size] at bound
    omega
  have apart : ∀ x ∈ p.path.vertices, x ∉ q.vertices := fun x hx hr =>
    parts.2.2 x hx x (List.mem_append_left _ (inside hr)) rfl
  let np := p.path.append q edge apart
  have verts : np.vertices = p.path.vertices ++ q.vertices := p.path.vertices_append edge apart
  have subset : rest ⊆ p.spares := fun _ h => perm.mem_iff.mpr (List.mem_cons_of_mem _ h)
  let t : Packing E := ⟨np,rest,fun X hx => p.cycles X (subset hx),List.pairwise_append.mpr
    ⟨np.simple,spareParts.2.1,by
      intro a ha b hb e
      rw [verts] at ha
      rcases List.mem_append.mp ha with old|new
      · exact parts.2.2 a old b (List.mem_append_right C hb) e
      · exact spareParts.2.2 a (inside new) b hb e⟩⟩
  have covers (x : V) : x ∈ t.support ↔ x ∈ p.support := by
    change x ∈ np.vertices ++ rest.flatten ↔ x ∈ p.path.vertices ++ p.spares.flatten
    rw [verts,permv.mem_iff]
    have same : x ∈ q.vertices ↔ x ∈ C := ⟨fun h => inside h,fun h => all h⟩
    simp [same,or_assoc]
  refine ⟨t,subset,perm.length_eq.symm,?_,perm,covers⟩
  exact Nat.le_antisymm (cardLE t.simple (fun {x} h => (covers x).mp h))
    (cardLE p.simple (fun {x} h => (covers x).mpr h))

end Packing

/-- In a counterexample, some system larger than 2d has all cycles of
order at least a, and each system larger than 2d has a cycle of order at
most a. The sharp bounds on this critical threshold imply d ≥ 5. -/
theorem criticalThreshold {T : List V} {d : Nat} (pos : 0 < d) (ori : Oriented E)
    (deg : MinOut E T d) (strong : Strong E T) (ceiling : ¬ Long E T (2*d)) :
    ∃ a, 3 ≤ a ∧ a+2 ≤ d ∧
      (∃ p : Packing E, p.support ⊆ T ∧ 2*d < p.support.length ∧ p.GirthAtLeast a) ∧
      ∀ p : Packing E, p.support ⊆ T → p.GirthAtLeast (a+1) → p.support.length ≤ 2*d := by
  classical
  let P := fun a => ∃ p : Packing E, p.support ⊆ T ∧ 2*d < p.support.length ∧ p.GirthAtLeast a
  have hasCycle (p : Packing E) (sub : p.support ⊆ T) (size : 2*d < p.support.length) :
      ∃ C, C ∈ p.spares := by
    cases he : p.spares with
    | nil =>
      exact False.elim (ceiling (p.path.isLong (fun _ h => sub (p.path_subset h))
        (by simpa [Packing.support,he] using size)))
    | cons C cs => exact ⟨C,by simp [he]⟩
  obtain ⟨p,sub,big⟩ := largePacking ori deg
  have p3 : P 3 := ⟨p,sub,big,fun C hc => cycleLength ori (p.cycles C hc)⟩
  have bound (a) (good : P a) : a ≤ T.length := by
    obtain ⟨z,zt,large,girth⟩ := good
    obtain ⟨C,hc⟩ := hasCycle z zt large
    exact Nat.le_trans (girth C hc) (cardLE (z.cycles C hc).1 (fun _ h => zt (z.cycle_subset hc h)))
  obtain ⟨a,good,top⟩ := maximum P T.length ⟨3,bound _ p3,p3⟩
  have a3 := top 3 (bound _ p3) p3
  refine ⟨a,a3,?_,good,?_⟩
  · let family := fun z : Packing E => z.support ⊆ T ∧ 2*d < z.support.length ∧ z.GirthAtLeast a
    obtain ⟨z,hz⟩ := good
    obtain ⟨n,⟨z,hz,ze⟩,fewest⟩ := leastValue (P := fun n => ∃ z, family z ∧ z.spares.length = n)
      ⟨_,z,hz,rfl⟩
    let lengths := fun k => ∃ z, family z ∧ z.spares.length = n ∧ z.path.vertices.length = k
    obtain ⟨_, ⟨t,ht,tn,rfl⟩,best⟩ := maximum lengths T.length
      ⟨_,cardLE z.path.simple (fun _ h => hz.1 (z.path_subset h)),z,hz,ze,rfl⟩
    have trapped : ¬ ∃ y ∈ T, E t.path.last y ∧ y ∉ t.path.vertices := by
      rintro ⟨y,yt,edge,out⟩
      by_cases old : y ∈ t.support
      · obtain ⟨C,hc,hy⟩ := List.mem_flatten.mp ((List.mem_append.mp old).resolve_left out)
        obtain ⟨s,ss,fewer,order,_,mem⟩ := t.absorb hc hy edge
        have fs : family s := ⟨fun x h => ht.1 ((mem x).mp h),order ▸ ht.2.1,
          fun C h => ht.2.2 C (ss h)⟩
        have impossible := fewest _ ⟨s,fs,rfl⟩
        omega
      · obtain ⟨s,ss,verts,order,mem⟩ := t.freshExtension old edge
        have fs : family s := ⟨fun x h => ((mem x).mp h).elim (fun e => e ▸ yt) (fun u => ht.1 u),
          by have h := ht.2.1; omega, fun C hc => ht.2.2 C (ss ▸ hc)⟩
        have impossible := best _ (cardLE s.path.simple (fun _ h => fs.1 (s.path_subset h)))
          ⟨s,fs,ss ▸ tn,rfl⟩
        change s.path.vertices.length ≤ t.path.vertices.length at impossible
        rw [verts] at impossible
        simp at impossible
        omega
    obtain ⟨D,dc,ds,dsize⟩ := trappedOriented E ori pos deg t.path.walk t.path.simple
      (fun _ h => ht.1 (t.path_subset h)) trapped
    obtain ⟨C,hc⟩ := hasCycle t ht.1 ht.2.1
    have cs : C ⊆ T := fun _ h => ht.1 (t.cycle_subset hc h)
    have out : Outside T C D := ⟨fun _ h => ht.1 (t.path_subset (ds h)), by
      intro x hx ci
      exact (List.pairwise_append.mp t.simple).2.2 x (ds hx) x (List.mem_flatten.mpr ⟨C,hc,ci⟩) rfl⟩
    have path := twoCyclePath strong (t.cycles C hc) cs dc out
    have short : D.length + C.length - 1 < 2*d := by
      apply Nat.lt_of_not_ge
      intro le
      exact ceiling (mono E (fun _ h => h) le path)
    have ac := ht.2.2 C hc
    omega
  · intro p sub gir
    apply Nat.le_of_not_gt
    intro big
    have larger : P (a+1) := ⟨p,sub,big,gir⟩
    have e := top _ (bound _ larger) larger
    omega

/-- Exact all-orders path theorem for each positive degree at most four. -/
theorem throughFour (ori : Oriented E) {T : List V} {d : Nat}
    (pos : 0 < d) (small : d ≤ 4) (deg : MinOut E T d) : Long E T (2*d) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨S,sub,strong,ds⟩ := sink E deg
  have ceiling : ¬ Long E S (2*d) := fun path => no (mono E sub (Nat.le_refl _) path)
  obtain ⟨a,lo,hi,_⟩ := criticalThreshold pos ori ds strong ceiling
  omega

end Thomasse.AllDegrees
