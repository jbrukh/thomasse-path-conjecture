import Thomasse.AllDegrees.LocalCounts

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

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


/-- For unrestricted switches use a = 2. If the start can be hit,
open the resulting cycle cover anywhere and average on all of W.
Otherwise the endpoint bound applies with no exceptional vertices. -/
theorem largePacking (ori : Oriented E) {T : List V} {d : Nat} (deg : MinOut E T d) :
    ∃ p : Packing E, p.support ⊆ T ∧ 2*d < p.support.length := by
  classical
  obtain ⟨x,L,eq⟩ := List.exists_cons_of_ne_nil deg.1
  let one : Packing E := ⟨Path.one E x,[],by simp,by simp [Path.one,Path.vertices]⟩
  have sub : one.support ⊆ T := by simp [one,Packing.support,Path.one,Path.vertices,eq]
  let P := fun n => ∃ p : Packing E, p.support ⊆ T ∧ p.support.length = n
  obtain ⟨_,⟨p,pt,rfl⟩,best⟩ := maximum P T.length ⟨_,cardLE one.simple sub,one,sub,rfl⟩
  refine ⟨p,pt,?_⟩
  let W := p.support
  have nd : W.Nodup := p.simple
  have confined (q : Packing E) (same : ∀ v, v ∈ q.support ↔ v ∈ W) :
      d ≤ (select W (E q.path.last)).length := by
    have qw := (same _).mp (q.path_subset (by simp [Path.vertices] : q.path.last ∈ q.path.vertices))
    obtain ⟨N,ns,many,out⟩ := deg.2 _ (pt qw)
    refine Nat.le_trans many (cardLE ns ?_)
    intro y yn
    obtain ⟨yt,edge⟩ := out y yn
    refine mem_select.mpr ⟨?_,edge⟩
    apply Classical.byContradiction
    intro off
    obtain ⟨r,_,_,len,mem⟩ := q.freshExtension (fun h => off ((same _).mp h)) edge
    have rt : r.support ⊆ T := fun _ hv => ((mem _).mp hv).elim
      (fun e => e ▸ yt) (fun h => pt ((same _).mp h))
    have bound := best _ (cardLE r.simple rt) ⟨r,rt,rfl⟩
    change r.support.length ≤ p.support.length at bound
    have size : p.support.length ≤ q.support.length := cardLE nd fun {v} h => (same v).mpr h
    omega
  let ref : OnSupport E W p.path.first 2 :=
    ⟨p,rfl,fun _ => Iff.rfl,fun C hc => cycleLength ori (p.cycles C hc)⟩
  by_cases h : ∃ c : OnSupport E W p.path.first 2, E c.val.path.last p.path.first
  · obtain ⟨c,arc⟩ := h
    have cy := c.val.path.close (c.property.1.symm ▸ arc)
    have inside : MinOut E W d := by
      refine ⟨List.ne_nil_of_mem (p.path_subset (walkFirst p.path.walk)),?_⟩
      intro v vw
      obtain ⟨q,last,_,cover⟩ := coverEnds (c.val.path.vertices :: c.val.spares)
        (fun C hc => (List.mem_cons.mp hc).elim (fun e => e ▸ cy) (c.val.cycles _))
        c.val.simple (a := 2)
        (fun C hc => (List.mem_cons.mp hc).elim (fun e => e ▸ cycleLength ori cy) (c.property.2.2 _))
        ((c.property.2.1 v).mpr vw)
      have row := confined q (fun y => (cover y).trans (c.property.2.1 y))
      rw [last] at row
      exact ⟨_,select_nodup nd _,row,fun _ m => mem_select.mp m⟩
    exact orderBound E ori inside
  obtain ⟨c,_,upper⟩ := fixedStartBound nd ori (by decide) ref []
    (fun c arc => False.elim (h ⟨c,arc⟩))
  have lower := confined c.val c.property.2.1
  change 2*(select W (E c.val.path.last)).length + 3 ≤ W.length + 2 + 0 at upper
  change 2*d < W.length
  omega

/-- In a counterexample, some system larger than 2d has all cycles of
order at least a, and each system larger than 2d has a cycle of order at
most a. -/
theorem criticalThreshold {T : List V} {d : Nat} (ori : Oriented E)
    (deg : MinOut E T d) (ceiling : ¬ Long E T (2*d)) :
    ∃ a, 3 ≤ a ∧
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
  refine ⟨a,a3,good,?_⟩
  intro p sub gir
  apply Nat.le_of_not_gt
  intro big
  have larger : P (a+1) := ⟨p,sub,big,gir⟩
  have e := top _ (bound _ larger) larger
  omega

end Thomasse.AllDegrees
