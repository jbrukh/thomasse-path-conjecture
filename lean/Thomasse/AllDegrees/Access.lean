import Thomasse.AllDegrees.Return

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- Start with a path whose initial vertices contain the whole cycle F.
After any further arc inside the allowed set, expose its head with F still
initial. A repeated vertex in F allows a new opening there. -/
theorem extendInitial {F U : List V} (cy : Cycle E F) (fu : F ⊆ U)
    (p : Path E) (inside : p.vertices ⊆ U) (initial : Initial F p.vertices)
    {v : V} (vu : v ∈ U) (arc : E p.last v) :
    ∃ q : Path E, q.last = v ∧ q.vertices ⊆ U ∧ Initial F q.vertices := by
  classical
  by_cases onF : v ∈ F
  · obtain ⟨x,L,walk,nd,sub,covers⟩ := ending E cy onF
    exact ⟨⟨x,L,v,walk,nd⟩,rfl,fun _ h => fu (sub h),initialSelf sub covers⟩
  by_cases old : v ∈ p.vertices
  · rcases List.mem_append.mp old with prior|last
    · obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp prior
      obtain ⟨z,first,tail⟩ := splitWalk E (A := A) (B := v::B) (eq ▸ p.walk)
      have same : z = v := by cases tail; rfl
      subst z
      have pv : p.vertices = A ++ v :: (B ++ [p.last]) := by simp [Path.vertices,eq]
      have perm := (congrArg List.Nodup pv).mp p.simple
      have cut : (A ++ [v]).Nodup := List.pairwise_append.mpr
        ⟨(List.pairwise_append.mp perm).1,by simp,by
          intro x hx t ht
          exact (List.pairwise_append.mp perm).2.2 x hx t (by simpa using Or.inl (by simpa using ht : t = v) : t ∈ v :: (B ++ [p.last]))⟩
      refine ⟨⟨p.first,A,v,first,cut⟩,rfl,?_,initialPush ?_ v⟩
      · intro x hx
        apply inside
        rw [pv]
        rcases List.mem_append.mp hx with h|h
        · exact List.mem_append_left _ h
        · have ex : x = v := by simpa using h
          simp [ex]
      · refine ⟨initial.2 A (B ++ [p.last]) v pv onF,?_⟩
        intro X Y z hz nf
        change A = X ++ z :: Y at hz
        exact initial.2 X (Y ++ v :: (B ++ [p.last])) z (by simp [pv,hz]) nf
    · exact ⟨p,(by simpa using last : v = p.last).symm,inside,initial⟩
  · obtain ⟨walk,nd,sub⟩ := push E p.walk p.simple inside arc vu old
    exact ⟨⟨p.first,p.before++[p.last],v,walk,nd⟩,rfl,sub,initialPush initial _⟩

namespace ReturnData
variable {T : List V} {d a : Nat} (r : ReturnData E T d a)

def U := r.chosen.spares.flatten
def W := r.s.p.support
noncomputable def exterior := select T (fun v => v ∉ r.W)

/-- Vertices attainable outside W with the entire reserved cycle initial. -/
noncomputable def region := select r.exterior (fun v => ∃ p : Path E,
  p.last = v ∧ p.vertices ⊆ r.exterior ∧ Initial r.F p.vertices)

noncomputable def exits := select r.U (E r.chosen.path.last)

theorem reserve_info : Cycle E r.F ∧ r.F.length = a :=
  r.s.cycles r.F r.reserved

theorem F_exterior : r.F ⊆ r.exterior := by
  intro x xf
  have inF : x ∈ r.s.F.flatten := List.mem_flatten.mpr ⟨_,r.reserved,xf⟩
  exact mem_select.mpr ⟨r.s.internal inF,fun xw => r.s.avoids x xw inF⟩

theorem F_region : r.F ⊆ r.region := by
  intro x xf
  obtain ⟨z,L,w,nd,sub,all⟩ := ending E r.reserve_info.1 xf
  exact mem_select.mpr ⟨r.F_exterior xf,⟨z,L,x,w,nd⟩,rfl,
    fun _ h => r.F_exterior (sub h),initialSelf sub all⟩

/-- Fix one longest path outside W. Its order is at least a by opening F. -/
theorem existsOutside :
    ∃ D : Path E, D.vertices ⊆ r.exterior ∧ a ≤ D.vertices.length ∧
      ∀ q : Path E, q.vertices ⊆ r.exterior → q.vertices.length ≤ D.vertices.length := by
  obtain ⟨x,L,eq⟩ := List.exists_cons_of_ne_nil r.reserve_info.1.2.1
  obtain ⟨_,q,_,sub,iq⟩ := mem_select.mp (r.F_region (by simp [eq] : x ∈ r.F))
  let P := fun n => ∃ p : Path E, p.vertices ⊆ r.exterior ∧ p.vertices.length = n
  obtain ⟨_,⟨p,inside,rfl⟩,best⟩ := maximum P r.exterior.length
    ⟨_,cardLE q.simple sub,q,sub,rfl⟩
  have longest (z : Path E) (h : z.vertices ⊆ r.exterior) :=
    best _ (cardLE z.simple h) ⟨z,h,rfl⟩
  refine ⟨p,inside,?_,longest⟩
  rw [← r.reserve_info.2]
  exact Nat.le_trans (cardLE r.reserve_info.1.1 iq.1) (longest q sub)

noncomputable def D := Classical.choose r.existsOutside

theorem outside_info : r.D.vertices ⊆ r.exterior ∧ a ≤ r.D.vertices.length ∧
    ∀ q : Path E, q.vertices ⊆ r.exterior → q.vertices.length ≤ r.D.vertices.length :=
  Classical.choose_spec r.existsOutside

/-- Both entrance sets are simply neighborhoods of particular path ends in U. -/
noncomputable def entries := select r.U (E r.D.last)

theorem entries_spare : r.entries ⊆ r.U := fun _ h => (mem_select.mp h).1

theorem inW {x : V} : x ∈ r.W ↔ x ∈ r.chosen.path.vertices ∨ x ∈ r.U := by
  unfold W
  rw [← r.same x]
  exact List.mem_append

theorem entryPath {v : V} (entry : v ∈ r.entries) :
    ∃ p : Path E, p.vertices ⊆ r.exterior ∧ a ≤ p.vertices.length ∧ E p.last v := by
  exact ⟨r.D,r.outside_info.1,r.outside_info.2.1,(mem_select.mp entry).2⟩

theorem fromFreePath {x : V} (hx : x ∈ r.chosen.path.vertices) :
    ∃ q : Path E, q.first = x ∧ q.vertices ⊆ r.chosen.path.vertices ∧
      r.J.vertices.length ≤ q.vertices.length := by
  obtain ⟨B,whole⟩ := r.suffix
  by_cases onJ : x ∈ r.J.vertices
  · obtain ⟨L,y,w,nd,sub,size⟩ := rotate E (r.J.close r.closes) onJ
    exact ⟨⟨x,L,y,w,nd⟩,rfl,fun v hv => whole ▸ List.mem_append_right _ (sub hv),
      by simpa [Path.vertices] using Nat.le_of_eq size.symm⟩
  · have xb := (List.mem_append.mp (whole ▸ hx)).resolve_right onJ
    obtain ⟨A,B',eq⟩ := List.mem_iff_append.mp xb
    have split : r.chosen.path.vertices = A ++ x :: (B' ++ r.J.vertices) := by simp [whole,eq]
    obtain ⟨q,root,_,verts⟩ := pathSuffix r.chosen.path split
    refine ⟨q,root,fun v hv => split ▸ List.mem_append_right _ (verts ▸ hv),?_⟩
    simp [verts]; omega

theorem withSpares (p : Path E) (inside : p.vertices ⊆ T)
    (apart : ∀ x ∈ p.vertices, x ∉ r.U)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    p.vertices.length + r.U.length ≤ 2*d := by
  let combined : Packing E := ⟨p,r.chosen.spares,r.chosen.cycles,List.pairwise_append.mpr
    ⟨p.simple,(List.pairwise_append.mp r.chosen.simple).2.1,fun x hx y hy e => apart x hx (e ▸ hy)⟩⟩
  have bound := cap combined (by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => inside h)
      (fun h => r.s.sub ((r.inW).mpr (.inr h)))) r.legal
  simpa [combined,Packing.support,U] using bound

/-- On first entering W, a path of order at least a must enter U. -/
theorem firstEntry
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    (p : Path E) (pe : p.vertices ⊆ r.exterior) (ps : a ≤ p.vertices.length)
    {x : V} (xw : x ∈ r.W) (edge : E p.last x) : x ∈ r.U := by
  rcases r.inW.mp xw with xp|xu
  · obtain ⟨q,root,sub,qs⟩ := r.fromFreePath xp
    let path := p.append q (root ▸ edge) (fun v pv qv =>
      (mem_select.mp (pe pv)).2 (r.inW.mpr (.inl (sub qv))))
    have nodes : path.vertices = p.vertices ++ q.vertices := p.vertices_append ..
    have bound := r.withSpares path (by
      rw [nodes]
      exact List.append_subset.mpr ⟨fun _ h => (mem_select.mp (pe h)).1,
        fun _ h => r.s.sub (r.inW.mpr (.inl (sub h)))⟩) (by
      intro v hv hu
      rw [nodes] at hv
      rcases List.mem_append.mp hv with pv|qv
      · exact (mem_select.mp (pe pv)).2 (r.inW.mpr (.inr hu))
      · exact (List.pairwise_append.mp r.chosen.simple).2.2 v (sub qv) v hu rfl) cap
    have size := r.spareOrder
    have f := r.j_lower
    change r.U.length + a + r.b = 2*d at size
    rw [nodes,List.length_append] at bound
    omega
  · exact xu

end ReturnData
end Thomasse.AllDegrees
