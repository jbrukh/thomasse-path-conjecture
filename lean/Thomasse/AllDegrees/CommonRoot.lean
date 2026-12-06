import Thomasse.AllDegrees.LocalCounts

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem cycleCoverStart (F : List (List V)) (cy : ∀ C ∈ F, Cycle E C) (nd : F.flatten.Nodup)
    {a : Nat} (legal : ∀ C ∈ F, a+1 ≤ C.length) {x : V} (xf : x ∈ F.flatten) :
    Nonempty (OnSupport E F.flatten x a) := by
  obtain ⟨C,hc,xc⟩ := List.mem_flatten.mp xf
  obtain ⟨⟨v,y⟩,edge,rfl⟩ := List.mem_map.mp ((heads_cycleEdges C).mem_iff.mpr xc)
  obtain ⟨path,root,_,nodes,_⟩ := cutCycle (cy _ hc) edge
  obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp hc
  have perm : F.Perm (C :: (A++B)) := eq ▸ List.perm_middle
  obtain ⟨_,rest,apart⟩ := List.pairwise_append.mp (perm.flatten.nodup_iff.mp nd)
  have inc : A++B ⊆ F := fun _ h => perm.mem_iff.mpr (List.mem_cons_of_mem _ h)
  let p : Packing E := ⟨path,A++B,fun D h => cy D (inc h),List.pairwise_append.mpr
    ⟨path.simple,rest,fun u hu z hz => apart u (nodes.mem_iff.mp hu) z hz⟩⟩
  refine ⟨⟨p,root,?_,fun D h => legal D (inc h)⟩⟩
  intro z
  change z ∈ path.vertices ++ (A++B).flatten ↔ z ∈ F.flatten
  rw [perm.flatten.mem_iff]
  simp [nodes.mem_iff]

namespace ReturnData
variable {T : List V} {d a : Nat} (r : ReturnData E T d a)

theorem smallSpare : r.U.length+a+1 ≤ 2*d := by
  have size := r.spareOrder
  change r.U.length+a+r.b = 2*d at size
  have b := r.b_pos
  omega

theorem entriesMissExits (ori : Oriented E) (deg : MinOut E T d) (a3 : 3 ≤ a)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    ∀ x ∈ r.entries, x ∉ r.exits := by
  intro x xa xy
  have und := (List.pairwise_append.mp r.chosen.simple).2.1
  obtain ⟨ref⟩ := cycleCoverStart r.chosen.spares r.chosen.cycles und r.legal (mem_select.mp xy).1
  apply singleStartImpossible und ori a3 r.smallSpare ref
  intro c
  have witness (P : V → Prop) (hp : P x) : Attainable E r.U a P c.val.path.last :=
    ⟨c.val,c.property.2.1,c.property.2.2,(congrArg P c.property.1).mpr hp,rfl⟩
  have vw : c.val.path.last ∈ r.W := r.inW.mpr (Or.inr ((c.property.2.1 _).mp (c.val.path_subset (by simp [Path.vertices]))))
  obtain ⟨L,nd,size,out⟩ := deg.2 _ (r.s.sub vw)
  refine Nat.le_trans size (cardLE nd ?_)
  intro v hv
  obtain ⟨vt,arc⟩ := out v hv
  exact mem_select.mpr ⟨r.commonHeads cap (witness _ xa) (witness _ xy) vt arc,arc⟩

include r in
/-- Before using the two-root case, disjointness of the two start sets
already forces a ≥ 6 and hence d ≥ 8 in a least-degree counterexample. -/
theorem thresholdSix (ori : Oriented E) (deg : MinOut E T d) (strong : Strong E T) (a3 : 3 ≤ a)
    (smaller : ∀ e, 0 < e → e < d → ∀ S, MinOut E S e → Long E S (2*e))
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    6 ≤ a := by
  have entries := r.entrySize strong deg smaller cap
  have exits := r.exitSize ori deg
  have size := r.spareOrder
  change r.U.length+a+r.b = 2*d at size
  have nd : (r.entries ++ r.exits).Nodup := List.pairwise_append.mpr
    ⟨select_nodup r.s.p.simple _, select_nodup (List.pairwise_append.mp r.chosen.simple).2.1 _,
    fun x hx y hy eq => r.entriesMissExits ori deg a3 cap x hx (eq ▸ hy)⟩
  have both := cardLE nd (List.append_subset.mpr ⟨r.entries_spare cap,fun _ h => (mem_select.mp h).1⟩)
  rw [List.length_append] at both
  have b := r.b_pos
  have f := r.j_upper
  omega

end ReturnData

/-- Exact path bound on graphs of arbitrary finite order for degrees one
through seven, using the one-root part of the two-start argument. -/
theorem throughSeven (ori : Oriented E) {T : List V} {d : Nat}
    (pos : 0 < d) (small : d ≤ 7) (deg : MinOut E T d) : Long E T (2*d) := by
  induction d using Nat.strongRecOn generalizing T with
  | ind d ih =>
    apply Classical.byContradiction
    intro no
    obtain ⟨S,sub,strong,degree⟩ := sink E deg
    have fail : ¬ Long E S (2*d) := fun p => no (mono E sub (Nat.le_refl _) p)
    obtain ⟨a,lo,hi,large,cap⟩ := criticalThreshold pos ori degree strong fail
    obtain ⟨s⟩ := reserveCycles large cap
    obtain ⟨r⟩ := buildReturn s pos ori degree lo hi cap
    have a6 := r.thresholdSix ori degree strong lo (fun e ep ed X xd => ih e ed ep (by omega) xd) cap
    omega

end Thomasse.AllDegrees
