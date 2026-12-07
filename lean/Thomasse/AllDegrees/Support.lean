import Thomasse.AllDegrees.PackingBounds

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

/-- Number of spare cycles with order exactly a. -/
def countAt (a : Nat) := (p.spares.filter fun C => C.length == a).length

theorem legalCount {a : Nat} (long : p.GirthAtLeast (a+1)) : p.countAt a = 0 := by
  have eq : (p.spares.filter fun C => C.length == a) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro C hc eq
    have s := long C hc
    have t : C.length = a := by simpa using eq
    omega
  simp [countAt,eq]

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
  minimal : ∀ q : Packing E, q.support ⊆ T → 2*d < q.support.length →
    q.GirthAtLeast a → F.length ≤ q.countAt a
  confined : ∀ q : Packing E, (∀ x, x ∈ q.support ↔ x ∈ p.support) →
    q.GirthAtLeast (a+1) → ∀ y ∈ T, E q.path.last y → y ∈ p.support

/-- Derive the reserved support from the critical threshold. -/
theorem reserveCycles {T : List V} {d a : Nat}
    (large : ∃ z : Packing E, z.support ⊆ T ∧ 2*d < z.support.length ∧ z.GirthAtLeast a)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    Nonempty (ReservedSupport E T d a) := by
  classical
  let largeFamily := fun z : Packing E => z.support ⊆ T ∧ 2*d < z.support.length ∧ z.GirthAtLeast a
  obtain ⟨orig,origGood⟩ := large
  obtain ⟨n,⟨z,hz,num⟩,minCount⟩ := leastValue
    (P := fun n => ∃ z, largeFamily z ∧ z.countAt a = n) ⟨_,orig,origGood,rfl⟩
  let F := select z.spares (fun C => C.length = a)
  let left := select z.spares (fun C => ¬ C.length = a)
  have sameTest : F = z.spares.filter (fun C => C.length == a) := by
    apply List.filter_congr
    intro C _
    by_cases h : C.length = a <;> simp [h]
  have count : F.length = n := by rw [sameTest]; exact num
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
  let usable := fun q : Packing E => q.support ⊆ T ∧ q.GirthAtLeast (a+1) ∧
    ∀ x ∈ q.support, x ∉ F.flatten
  have ok : usable first := by
    refine ⟨fun x hx => hz.1 (rearr.mem_iff.mpr (List.mem_append_left _ hx)),?_,
      fun x hx hF => apart x hx x hF rfl⟩
    intro C hc
    obtain ⟨old, ne⟩ := mem_select.mp hc
    have lo := hz.2.2 C old
    omega
  let sizes := fun k => ∃ q, usable q ∧ q.support.length = k
  obtain ⟨_,⟨p,okp,rfl⟩,best⟩ := maximum sizes T.length
    ⟨_,cardLE first.simple ok.1,first,ok,rfl⟩
  have hi (q : Packing E) (hq : usable q) : q.support.length ≤ p.support.length :=
    best _ (cardLE q.simple hq.1) ⟨q,hq,rfl⟩
  have big : 2*d < p.support.length + F.flatten.length := by
    have eq := rearr.length_eq
    have lower := hi first ok
    have size := hz.2.1
    simp only [List.length_append] at eq
    omega
  have short := cap p okp.1 okp.2.1
  refine ⟨⟨F,uniform,fnodup,subsetF,?_,p,okp.1,okp.2.1,okp.2.2,big,short,?_,?_⟩⟩
  · rintro empty
    simp [empty] at big
    omega
  · intro q inside enough girth
    exact count ▸ minCount _ ⟨q,⟨inside,enough,girth⟩,rfl⟩
  · intro q mem legal y yt edge
    apply Classical.byContradiction
    intro no
    have outside : y ∉ q.support := fun h => no ((mem y).mp h)
    have oq : usable q := ⟨fun x hx => okp.1 ((mem x).mp hx),legal,
      fun x hx => okp.2.2 x ((mem x).mp hx)⟩
    have same : q.support.length = p.support.length :=
      Nat.le_antisymm (cardLE q.simple (fun {x} h => (mem x).mp h))
        (cardLE p.simple fun {x} h => (mem x).mpr h)
    by_cases hitF : y ∈ F.flatten
    · obtain ⟨C,cf,yc⟩ := List.mem_flatten.mp hitF
      let joined := q.addCycles F (fun C h => (uniform C h).1) fnodup oq.2.2
      have member : C ∈ joined.spares := List.mem_append_right _ cf
      obtain ⟨r,sub,fewer,size,cycles,cover⟩ := joined.absorb member yc edge
      have joinedSub : joined.support ⊆ T := by
        rw [show joined.support = q.support ++ F.flatten from q.support_addCycles ..]
        exact List.append_subset.mpr ⟨oq.1,subsetF⟩
      have joinedBig : 2*d < joined.support.length := by
        dsimp only [joined]
        rw [Packing.support_addCycles,List.length_append,same]
        exact big
      have fam : largeFamily r := by
        refine ⟨fun x hx => joinedSub ((cover x).mp hx),size ▸ joinedBig,?_⟩
        intro D hd
        rcases List.mem_append.mp (sub hd) with hq|hf
        · exact Nat.le_trans (Nat.le_succ _) (legal D hq)
        · exact Nat.le_of_eq (uniform D hf).2.symm
      have chosen := minCount _ ⟨r,fam,rfl⟩
      have preserved := (cycles.filter (fun D => D.length == a)).length_eq
      have allF : F.filter (fun C => C.length == a) = F :=
        List.filter_eq_self.mpr (fun C h => by simp [(uniform C h).2])
      have lost : q.countAt a + F.length = r.countAt a + 1 := by
        simpa [joined,Packing.addCycles,Packing.countAt,List.filter_append,allF,(uniform C cf).2]
          using preserved
      have empty := q.legalCount legal
      omega
    · obtain ⟨r,spares,_,size,cover⟩ := q.freshExtension outside edge
      have h : usable r := by
        refine ⟨fun x hx => ((cover x).mp hx).elim (fun e => e ▸ yt) (fun e => oq.1 e),
          fun C hc => legal C (spares ▸ hc),?_⟩
        intro x hx
        rcases (cover x).mp hx with e|h
        · exact e ▸ hitF
        · exact oq.2.2 x h
      have impossible := hi r h
      omega

namespace ReservedSupport
variable {T : List V} {d a : Nat} (s : ReservedSupport E T d a)

/-- If one reserved cycle already puts W over the ceiling, the minimizing
family consists of precisely one cycle. -/
theorem uniqueReserve (big : 2*d < s.p.support.length + a) : s.F.length = 1 := by
  obtain ⟨C,D,eq⟩ := List.exists_cons_of_ne_nil s.nonempty
  have cf : C ∈ s.F := by simp [eq]
  obtain ⟨cy,order⟩ := s.cycles C cf
  have inc : C ⊆ s.F.flatten := fun _ hc => List.mem_flatten.mpr ⟨C,cf,hc⟩
  let q := s.p.addCycles [C] (by simpa using cy) (by simpa using cy.1) (by
    intro x hx hc
    exact s.avoids x hx (inc (by simpa using hc)))
  have cover : q.support = s.p.support ++ C := by simp [q]
  have low := s.minimal q (by rw [cover]; exact List.append_subset.mpr ⟨s.sub,fun _ h => s.internal (inc h)⟩)
    (by simpa [cover,order] using big) (by
      intro D h
      rcases List.mem_append.mp h with h|h
      · have z := s.legal D h; omega
      · have e : D = C := by simpa using h
        simp [e,order])
  have actual : q.countAt a = s.p.countAt a + 1 := by
    simp [q,Packing.countAt,Packing.addCycles,List.filter_append,order]
  have zero := s.p.legalCount s.legal
  have pos := List.length_pos_of_mem cf
  omega

end ReservedSupport
end Thomasse.AllDegrees
