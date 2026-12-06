import Thomasse.AllDegrees.Access

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- Propagate a closed vertex property along a walk inside T. -/
private theorem alongWalk {T : List V} {x y : V} {L : List V} (w : Walk E x L y)
    (sub : L ⊆ T) (yt : y ∈ T) (P : V → Prop) (start : P x)
    (closed : ∀ u v, P u → v ∈ T → E u v → P v) : P y := by
  induction w with
  | stop => exact start
  | @step x v L y edge rest ih =>
    have vt : v ∈ T := by
      rcases List.mem_append.mp (walkFirst rest) with h|h
      · exact sub (List.mem_cons_of_mem _ h)
      · exact (by simpa using h : v = y) ▸ yt
    exact ih (fun _ h => sub (List.mem_cons_of_mem _ h)) yt (closed x v start vt edge)

/-- A path end has at most order minus two heads on a nonsingleton path. -/
theorem pathHeads (p : Path E) (ori : Oriented E) (size : 2 ≤ p.vertices.length) :
    (select p.vertices (E p.last)).length + 2 ≤ p.vertices.length := by
  classical
  have nonempty : p.before ≠ [] := by intro e; simp [Path.vertices,e] at size
  obtain ⟨L,v,eq⟩ := snoc p.before nonempty
  have pair : (v,p.last) ∈ p.edges := by simp [Path.edges,eq,steps_join]
  have prev := steps_valid p.walk pair
  have inc : select p.vertices (E p.last) ⊆ L := by
    intro y hy
    obtain ⟨yv,edge⟩ := mem_select.mp hy
    have nv : y ≠ v := fun e => ori p.last y edge (e ▸ prev)
    have ne : y ≠ p.last := fun e => ori p.last y edge (e ▸ edge)
    simpa [Path.vertices,eq,nv,ne] using yv
  have h := cardLE (select_nodup p.simple _) inc
  change (select p.vertices (E p.last)).length ≤ L.length at h
  have sizeEq : p.vertices.length = L.length + 2 := by simp [Path.vertices,eq,Nat.add_assoc]
  omega

namespace ReturnData
variable {T : List V} {d a : Nat} (r : ReturnData E T d a)

theorem entries_nonempty (strong : Strong E T) : r.entries ≠ [] := by
  obtain ⟨x,L,eq⟩ := List.exists_cons_of_ne_nil r.reserve_info.1.2.1
  have xf : x ∈ r.F := by simp [eq]
  have xr := r.F_region xf
  have xt := (mem_select.mp (r.F_exterior xf)).1
  have yw := r.inW.mpr (Or.inl (walkFirst r.chosen.path.walk))
  obtain ⟨B,w,sub⟩ := strong x xt r.chosen.path.first (r.s.sub yw)
  intro empty
  have reach := alongWalk w sub (r.s.sub yw) (fun v => v ∈ r.region) xr (by
    intro v u vr ut edge
    exact (r.region_arcs vr ut edge).resolve_right (by simp [empty]))
  exact (mem_select.mp (mem_select.mp reach).1).2 yw

/-- The single application of smaller-degree induction supplies the
cardinality bound on the set of entries. -/
theorem entrySize (strong : Strong E T) (deg : MinOut E T d)
    (smaller : ∀ e, 0 < e → e < d → ∀ S, MinOut E S e → Long E S (2*e))
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    r.U.length + 1 ≤ 2*r.entries.length := by
  classical
  have nonempty := r.entries_nonempty strong
  have count := List.length_pos_iff.mpr nonempty
  have spare := r.spareOrder
  change r.U.length + a + r.b = 2*d at spare
  have b := r.b_pos
  by_cases large : d ≤ r.entries.length
  · omega
  have regionDeg : MinOut E r.region (d-r.entries.length) := by
    obtain ⟨x,L,eq⟩ := List.exists_cons_of_ne_nil r.reserve_info.1.2.1
    refine ⟨List.ne_nil_of_mem (r.F_region (by simp [eq] : x ∈ r.F)),?_⟩
    intro v vr
    have vt := (mem_select.mp (mem_select.mp vr).1).1
    obtain ⟨K,nd,actual,out⟩ := deg.2 v vt
    let S := select K (fun y => y ∈ r.region)
    have nds : S.Nodup := select_nodup nd _
    refine ⟨S,nds,?_,fun y h => ⟨(mem_select.mp h).2,(out y (mem_select.mp h).1).2⟩⟩
    have limit := cardLE (select_nodup nd (fun y => y ∉ r.region)) (B := r.entries) (by
      intro y hy
      obtain ⟨hk,off⟩ := mem_select.mp hy
      exact (r.region_arcs vr (out y hk).1 (out y hk).2).resolve_left off)
    have equal := select_split K (fun y => y ∈ r.region)
    dsimp [S]
    omega
  obtain ⟨x,L,y,w,nd,inside,size⟩ := smaller _ (by omega) (by omega) r.region regionDeg
  let p : Path E := ⟨x,L,y,w,nd⟩
  have bound := r.withSpares p (fun _ h => (mem_select.mp (mem_select.mp (inside h)).1).1)
    (fun _ h hu => (mem_select.mp (mem_select.mp (inside h)).1).2 (r.inW.mpr (.inr hu))) cap
  simp only [p,Path.vertices,List.length_append,List.length_singleton] at bound
  omega

theorem exitSize (ori : Oriented E) (deg : MinOut E T d) :
    d + 2 ≤ r.exits.length + r.J.vertices.length := by
  have yw := r.inW.mpr (Or.inl (by simp [Path.vertices] : r.chosen.path.last ∈ r.chosen.path.vertices))
  obtain ⟨K,nd,actual,out⟩ := deg.2 _ (r.s.sub yw)
  have upper := cardLE nd (B := r.exits ++ select r.J.vertices (E r.J.last)) (by
    intro y yh
    obtain ⟨yt,edge⟩ := out y yh
    have inside := r.s.confined _ r.same r.legal y yt edge
    rcases r.inW.mp inside with p|u
    · exact List.mem_append_right _ (mem_select.mpr ⟨r.allHeads y p edge,r.endEq ▸ edge⟩)
    · exact List.mem_append_left _ (mem_select.mpr ⟨u,edge⟩))
  have headBound := pathHeads r.J ori (by have h := r.j_lower; omega)
  simp only [List.length_append] at upper
  omega

/-- A common attainable end has every one of its outneighbors in U.
The systems witnessing the two starts need not agree on any assignment. -/
theorem commonHeads
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    {w : V} (fromA : Attainable E r.U a (fun v => v ∈ r.entries) w)
    (fromY : Attainable E r.U a (fun v => v ∈ r.exits) w)
    {y : V} (yt : y ∈ T) (edge : E w y) : y ∈ r.U := by
  classical
  have apart := (List.pairwise_append.mp r.chosen.simple).2.2
  obtain ⟨q,qcover,qlegal,qstart,qlast⟩ := fromY
  have disj : ∀ x ∈ r.chosen.path.vertices, x ∉ q.support := fun x hx h =>
    apart x hx x ((qcover x).mp h) rfl
  let py := q.prepend r.chosen.path (mem_select.mp qstart).2 disj
  have coverW (v : V) : v ∈ py.support ↔ v ∈ r.s.p.support := by
    rw [show py.support = r.chosen.path.vertices ++ q.support from q.support_prepend ..]
    exact List.mem_append.trans ((or_congr Iff.rfl (qcover v)).trans r.inW.symm)
  have yw : y ∈ r.W := r.s.confined py coverW qlegal y yt (qlast ▸ edge)
  rcases r.inW.mp yw with onPath|done
  · obtain ⟨p,covered,legal,entry,last⟩ := fromA
    obtain ⟨pre,ext,ps,cross⟩ := r.entryPath entry
    obtain ⟨post,root,sub,qs⟩ := r.fromFreePath onPath
    let combined := p.prepend pre cross (by
      intro v hv pv
      exact (mem_select.mp (ext hv)).2 (r.inW.mpr (.inr ((covered v).mp pv))))
    have pv : combined.support = pre.vertices ++ p.support := p.support_prepend ..
    have disjoint : ∀ v ∈ post.vertices, v ∉ combined.support := by
      intro v hv mem
      rw [pv] at mem
      rcases List.mem_append.mp mem with ex|pc
      · exact (mem_select.mp (ext ex)).2 (r.inW.mpr (.inl (sub hv)))
      · exact apart v (sub hv) v ((covered v).mp pc) rfl
    have joinEdge : E combined.path.last post.first := by
      change E p.path.last post.first; rw [last,root]; exact edge
    let final := combined.postpend post joinEdge disjoint
    have perm : final.support.Perm (combined.support ++ post.vertices) := combined.support_postpend ..
    have fin (v) : v ∈ final.support ↔ (v ∈ pre.vertices ∨ v ∈ p.support) ∨ v ∈ post.vertices := by
      simp only [perm.mem_iff,pv,List.mem_append]
    have bound := cap final (fun v hv => ((fin v).mp hv).elim
      (fun z => z.elim (fun z => (mem_select.mp (ext z)).1)
        (fun z => r.s.sub (r.inW.mpr (.inr ((covered v).mp z)))))
      (fun z => r.s.sub (r.inW.mpr (.inl (sub z))))) legal
    have size := perm.length_eq
    rw [pv,List.length_append,List.length_append] at size
    have u := cardLE (List.pairwise_append.mp r.chosen.simple).2.1
      (B := p.support) (fun {v} h => (covered v).mpr h)
    change r.U.length ≤ p.support.length at u
    have slip := r.j_lower
    have spare := r.spareOrder
    change r.U.length + a + r.b = 2*d at spare
    omega
  · exact done

end ReturnData
end Thomasse.AllDegrees
