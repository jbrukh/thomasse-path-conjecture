import Thomasse.AllDegrees.Return

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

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

noncomputable def entries := select r.W (fun v => ∃ x ∈ r.region, E x v)
noncomputable def exits := select r.U (E r.chosen.path.last)

theorem reserve_info : Cycle E r.F ∧ r.F.length = a :=
  r.s.cycles r.F (by simp [r.one])

theorem F_exterior : r.F ⊆ r.exterior := by
  intro x xf
  have inF : x ∈ r.s.F.flatten := by simp [r.one,xf]
  exact mem_select.mpr ⟨r.s.internal inF,fun xw => r.s.avoids x xw inF⟩

theorem F_region : r.F ⊆ r.region := by
  intro x xf
  obtain ⟨z,L,w,nd,sub,all⟩ := ending E r.reserve_info.1 xf
  exact mem_select.mpr ⟨r.F_exterior xf,⟨z,L,x,w,nd⟩,rfl,
    fun _ h => r.F_exterior (sub h),initialSelf sub all⟩

theorem region_arcs {x y : V} (xr : x ∈ r.region) (yt : y ∈ T) (edge : E x y) :
    y ∈ r.region ∨ y ∈ r.entries := by
  by_cases yw : y ∈ r.W
  · exact .inr (mem_select.mpr ⟨yw,x,xr,edge⟩)
  · have ye : y ∈ r.exterior := mem_select.mpr ⟨yt,yw⟩
    obtain ⟨_,p,last,sub,init⟩ := mem_select.mp xr
    exact .inl (mem_select.mpr ⟨ye,extendInitial r.reserve_info.1 r.F_exterior p sub init ye (last ▸ edge)⟩)

theorem inW {x : V} : x ∈ r.W ↔ x ∈ r.chosen.path.vertices ∨ x ∈ r.U := by
  unfold W
  rw [← r.same x]
  exact List.mem_append

theorem entryPath {v : V} (entry : v ∈ r.entries) :
    ∃ p : Path E, p.vertices ⊆ r.exterior ∧ a ≤ p.vertices.length ∧ E p.last v := by
  obtain ⟨_,x,xr,edge⟩ := mem_select.mp entry
  obtain ⟨_,p,last,sub,init⟩ := mem_select.mp xr
  have size := cardLE r.reserve_info.1.1 init.1
  rw [r.reserve_info.2] at size
  exact ⟨p,sub,size,last ▸ edge⟩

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

/-- A vertex reached from the reserved cycle cannot enter the free path:
opening the return cycle after that entry would exceed the legal ceiling. -/
theorem entries_spare
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    r.entries ⊆ r.U := by
  intro x xa
  obtain ⟨p,pe,ps,edge⟩ := r.entryPath xa
  have xw := (mem_select.mp xa).1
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
