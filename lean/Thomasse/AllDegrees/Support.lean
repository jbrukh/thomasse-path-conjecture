import Thomasse.AllDegrees.Configurations

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- Partition a list without changing its multiset. -/
theorem selectPartition (L : List V) (P : V → Prop) :
    L.Perm (select L P ++ select L (fun x => ¬ P x)) := by
  classical
  induction L with
  | nil => exact .nil
  | cons a L ih =>
    by_cases h : P a
    · simpa [select,h] using ih.cons a
    · simpa [select,h] using List.perm_cons_append_cons a ih

namespace Packing
variable (p : Packing E)

/-- Adjoin disjoint cycles to the support without changing the path. -/
def addCycles (F : List (List V)) (cycles : ∀ C ∈ F, Cycle E C)
    (nd : F.flatten.Nodup) (apart : ∀ x ∈ p.support, x ∉ F.flatten) : Packing E where
  path := p.path
  spares := p.spares ++ F
  cycles C hc := (List.mem_append.mp hc).elim (p.cycles C) (cycles C)
  simple := by
    rw [List.flatten_append,← List.append_assoc]
    exact List.pairwise_append.mpr ⟨p.simple,nd,fun x hx y hy e => apart x hx (e ▸ hy)⟩

@[simp] theorem support_addCycles (F : List (List V)) (cy nd apart) :
    (p.addCycles F cy nd apart).support = p.support ++ F.flatten := by
  simp [support,addCycles,List.append_assoc]

end Packing

/-- Append a path disjoint from the entire packing, preserving its spare cycles. -/
def Packing.postpend (p : Packing E) (q : Path E) (edge : E p.path.last q.first)
    (apart : ∀ x ∈ q.vertices, x ∉ p.support) : Packing E where
  path := p.path.append q edge (fun x hx h => apart x h (p.path_subset hx))
  spares := p.spares
  cycles := p.cycles
  simple := by
    rw [Path.vertices_append]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨p.path.simple,q.simple,fun x hx y hy eq => apart y hy (eq ▸ p.path_subset hx)⟩,
      (List.pairwise_append.mp p.simple).2.1,?_⟩
    intro x hx y hy eq
    rcases List.mem_append.mp hx with h|h
    · exact (List.pairwise_append.mp p.simple).2.2 x h y hy eq
    · exact apart x h (List.mem_append_right _ (eq ▸ hy))

theorem Packing.support_postpend (p : Packing E) (q : Path E) (edge apart) :
    (p.postpend q edge apart).support.Perm (p.support ++ q.vertices) := by
  simp only [Packing.postpend,Packing.support,Path.vertices_append,List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

/-- The second extremal choice. W is the support of p. The reserved
cycles F all have order a. Every legal packing on W, for any start,
has all the heads of its free end in W. -/
structure ReservedSupport (E : V → V → Prop) (T : List V) (d a : Nat) where
  F : List (List V)
  cycles : ∀ C ∈ F, Cycle E C ∧ C.length = a
  distinct : F.flatten.Nodup
  internal : F.flatten ⊆ T
  nonempty : F ≠ []
  p : Packing E
  sub : p.support ⊆ T
  legal : p.GirthAtLeast (a+1)
  avoids : ∀ x ∈ p.support, x ∉ F.flatten
  large : 2*d < p.support.length + F.flatten.length
  cap : p.support.length ≤ 2*d
  confined : ∀ q : Packing E, (∀ x, x ∈ q.support ↔ x ∈ p.support) →
    q.GirthAtLeast (a+1) → ∀ y ∈ T, E q.path.last y → y ∈ p.support

/-- Derive the reserved support from the critical threshold. -/
theorem reserveCycles {T : List V} {d a : Nat}
    (large : ∃ z : Packing E, z.support ⊆ T ∧ 2*d < z.support.length ∧ z.GirthAtLeast a)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    Nonempty (ReservedSupport E T d a) := by
  classical
  obtain ⟨z,hz⟩ := large
  let F := select z.spares (fun C => C.length = a)
  let left := select z.spares (fun C => ¬ C.length = a)
  have perm : z.spares.Perm (left ++ F) :=
    (selectPartition z.spares (fun C => C.length = a)).trans List.perm_append_comm
  have equalSupport := List.Perm.append_left z.path.vertices perm.flatten
  have rearranged := equalSupport.nodup_iff.mp z.simple
  rw [List.flatten_append,← List.append_assoc] at rearranged
  obtain ⟨public,fnodup,apart⟩ := List.pairwise_append.mp rearranged
  let first : Packing E := ⟨z.path,left,fun C c => z.cycles C (mem_select.mp c).1,public⟩
  have rearr : z.support.Perm (first.support ++ F.flatten) := by
    simpa [Packing.support,first,List.append_assoc] using equalSupport
  have subsetF : F.flatten ⊆ T := fun x hx => hz.1 (rearr.mem_iff.mpr (List.mem_append_right _ hx))
  have uniform (C) (hc : C ∈ F) : Cycle E C ∧ C.length = a :=
    ⟨z.cycles _ (mem_select.mp hc).1,(mem_select.mp hc).2⟩
  let candidate := fun (q : Packing E) (D : List (List V)) =>
    q.support ⊆ T ∧ q.GirthAtLeast (a+1) ∧
    (∀ C ∈ D, Cycle E C ∧ C.length = a) ∧ D.flatten.Nodup ∧ D.flatten ⊆ T ∧
    (∀ x ∈ q.support, x ∉ D.flatten) ∧ 2*d < q.support.length+D.flatten.length
  have ok : candidate first F := by
    refine ⟨fun x hx => hz.1 (rearr.mem_iff.mpr (List.mem_append_left _ hx)),?_,uniform,
      fnodup,subsetF,fun x hx hF => apart x hx x hF rfl,?_⟩
    · intro C hc
      obtain ⟨old, ne⟩ := mem_select.mp hc
      have lo := hz.2.2 C old
      omega
    · rw [← List.length_append,← rearr.length_eq]
      exact hz.2.1
  let sizes := fun k => ∃ q D, candidate q D ∧ q.support.length = k
  obtain ⟨_,⟨p,D,good,rfl⟩,best⟩ := maximum sizes T.length
    ⟨_,cardLE first.simple ok.1,first,F,ok,rfl⟩
  obtain ⟨pt,legal,cycles,nd,dt,avoid,big⟩ := good
  have short := cap p pt legal
  have hi (q : Packing E) (L) (hq : candidate q L) : q.support.length ≤ p.support.length :=
    best _ (cardLE q.simple hq.1) ⟨q,L,hq,rfl⟩
  refine ⟨⟨D,cycles,nd,dt,?_,p,pt,legal,avoid,big,short,?_⟩⟩
  · intro empty
    simp [empty] at big
    omega
  intro q mem long y yt edge
  apply Classical.byContradiction
  intro no
  have outside : y ∉ q.support := fun h => no ((mem y).mp h)
  have qt : q.support ⊆ T := fun x hx => pt ((mem x).mp hx)
  have same : q.support.length = p.support.length :=
    Nat.le_antisymm (cardLE q.simple (fun {x} h => (mem x).mp h))
      (cardLE p.simple fun {x} h => (mem x).mpr h)
  by_cases hit : y ∈ D.flatten
  · obtain ⟨C,hc,yc⟩ := List.mem_flatten.mp hit
    obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp hc
    let L := A++B
    have perm : D.Perm (C :: L) := eq ▸ List.perm_middle
    have sub : L ⊆ D := fun _ h => perm.mem_iff.mpr (List.mem_cons_of_mem _ h)
    have parts := List.pairwise_append.mp (perm.flatten.nodup_iff.mp nd)
    have remain : L.flatten ⊆ D.flatten := fun _ h =>
      perm.flatten.mem_iff.mpr (List.mem_append_right _ h)
    have inc : C ⊆ D.flatten := fun _ h => List.mem_flatten.mpr ⟨C,hc,h⟩
    obtain ⟨M,t,w,simple,inside,len⟩ := rotate E (cycles C hc).1 yc
    let path : Path E := ⟨y,M,t,w,simple⟩
    have away : ∀ x ∈ path.vertices, x ∉ q.support :=
      fun x hx hq => avoid x ((mem x).mp hq) (inc (inside hx))
    let r := q.postpend path edge away
    have cover : r.support.Perm (q.support ++ path.vertices) := q.support_postpend ..
    have size := cover.length_eq
    have total := perm.flatten.length_eq
    have pos := List.length_pos_of_mem yc
    simp only [List.flatten_cons,List.length_append,path,Path.vertices,List.length_singleton] at size total
    have ub := hi r L ⟨fun _ h => (List.mem_append.mp (cover.mem_iff.mp h)).elim
      (fun m => qt m) (fun m => dt (inc (inside m))),long,fun _ h => cycles _ (sub h),
      parts.2.1,fun _ h => dt (remain h),?_,by omega⟩
    · omega
    intro x hx hr
    rcases List.mem_append.mp (cover.mem_iff.mp hx) with h|h
    · exact avoid x ((mem x).mp h) (remain hr)
    exact parts.2.2 x (inside h) x hr rfl
  · obtain ⟨r,spares,_,size,cover⟩ := q.freshExtension outside edge
    have ub := hi r D ⟨fun x hx => ((cover x).mp hx).elim (fun e => e ▸ yt)
      (fun e => qt e),fun C hc => long C (spares ▸ hc),cycles,nd,dt,?_,by omega⟩
    · omega
    intro x hx
    rcases (cover x).mp hx with e|h
    · exact e ▸ hit
    exact avoid x ((mem x).mp h)

end Thomasse.AllDegrees
