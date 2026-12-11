import Thomasse.AllDegrees.Switches

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem Packing.endBlank (p : Packing E) : p.next p.path.last = none := by
  cases h : p.next p.path.last with
  | none => rfl
  | some y =>
    have no := (List.nodup_cons.mp (p.edgeTails.nodup_iff.mpr p.simple)).1
    exact False.elim (no (List.mem_map.mpr ⟨_,p.next_iff.mp h,rfl⟩))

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

end Thomasse.AllDegrees
