import Thomasse.AllDegrees.Starts

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- The first visit to y is at the cut, since the path is simple. -/
theorem indexAtCut (p : Path E) {v y : V} (c : Cut p v y) [DecidableEq V] :
    p.vertices.idxOf y = c.left.vertices.length := by
  have all : p.vertices = c.left.vertices ++ y :: c.right.edges.map Prod.snd := by
    rw [c.vertices,c.right.rootList,c.head]
  have no : y ∉ c.left.vertices := fun m =>
    (List.pairwise_append.mp ((congrArg List.Nodup all).mp p.simple)).2.2 y m y (by simp) rfl
  simp [all,List.idxOf_append,no]

namespace ReturnData
variable {T : List V} {d a : Nat} (r : ReturnData E T d a)

theorem closeLongImpossible (ori : Oriented E) (deg : MinOut E T d) (p : Packing E)
    (mem : ∀ x, x ∈ p.support ↔ x ∈ r.W) (legal : p.GirthAtLeast (a+1))
    (long : a < p.path.vertices.length) (edge : E p.path.last p.path.first) : False := by
  exact r.s.noCover ori deg (p.path.vertices :: p.spares) p.simple (by
    intro C hc
    exact (List.mem_cons.mp hc).elim (fun h => h ▸ p.path.close edge) (p.cycles _)) (by
    intro C hc
    exact (List.mem_cons.mp hc).elim (fun h => h ▸ long) (legal _)) mem

/-- Opening the cycle just before an exit exposes a vertex v that cannot
send to any of the first k positions of the old free path. -/
theorem predecessorMisses {C : List V} (hc : C ∈ r.chosen.spares) {v y : V}
    (assigned : (v,y) ∈ cycleEdges C) (exit : y ∈ r.exits) (ori : Oriented E) (deg : MinOut E T d)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    (∀ z ∈ T, E v z → z ∈ r.W) ∧
      ∀ z ∈ r.chosen.path.vertices.take r.k, ¬ E v z := by
  classical
  obtain ⟨q,root,last,cs,⟨size,tail,ext⟩,mem,_⟩ := openSpare r.chosen hc assigned (mem_select.mp exit).2
  have covers (x) := (mem x).trans (r.same x)
  have legal : q.GirthAtLeast (a+1) :=
    fun D h => r.legal D (cs.mem_iff.mpr (List.mem_cons_of_mem _ h))
  have host := r.legal C hc
  refine ⟨fun z zt arc => r.s.confined q covers legal z zt (last ▸ arc),?_⟩
  intro z hz edge
  have zp := List.take_subset _ _ hz
  have on : z ∈ q.path.vertices := ext ▸ List.mem_append_left _ zp
  have e : E q.path.last z := last ▸ edge
  by_cases atRoot : z = q.path.first
  · exact r.closeLongImpossible ori deg q covers legal (by omega) (atRoot ▸ e)
  have predecessor : z ∈ q.path.edges.map Prod.snd := by
    rw [q.path.rootList] at on
    exact (List.mem_cons.mp on).resolve_left atRoot
  obtain ⟨⟨u,z'⟩,pair,rfl⟩ := List.mem_map.mp predecessor
  obtain ⟨cut⟩ := cutPath q.path pair
  have small : cut.left.vertices.length < r.k := by
    have len := List.idxOf_lt_length hz
    have split := List.take_append_drop r.k r.chosen.path.vertices
    have atK : r.chosen.path.vertices.idxOf z' = (r.chosen.path.vertices.take r.k).idxOf z' := by
      calc
        _ = (r.chosen.path.vertices.take r.k ++ r.chosen.path.vertices.drop r.k).idxOf z' := congrArg _ split.symm
        _ = _ := by rw [List.idxOf_append,if_pos hz]
    have same : q.path.vertices.idxOf z' = r.chosen.path.vertices.idxOf z' := by simp [ext,List.idxOf_append,zp]
    have idx := indexAtCut q.path cut
    rw [← idx,same,atK]
    exact Nat.lt_of_lt_of_le len (by rw [List.length_take]; exact Nat.min_le_left ..)
  have suffixOrder : a < cut.right.vertices.length := by
    have split := congrArg List.length cut.vertices
    simp only [List.length_append] at split
    have len := r.pathOrder
    omega
  obtain ⟨new,lp,spares,same,_⟩ := detachSuffix q cut e
  have newLegal : new.GirthAtLeast (a+1) := by
    intro D hd
    rw [spares] at hd
    exact (List.mem_cons.mp hd).elim (fun eq => eq ▸ suffixOrder) (legal _)
  have minimum := r.s.pathLower cap new (fun x => same ▸ covers x) newLegal
  rw [lp] at minimum
  have k := r.k_eq
  omega

theorem predecessorDegree {C : List V} (hc : C ∈ r.chosen.spares) {v y : V}
    (assigned : (v,y) ∈ cycleEdges C) (exit : y ∈ r.exits) (ori : Oriented E) (deg : MinOut E T d)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d) :
    d ≤ (select r.U (E v)).length + r.b := by
  obtain ⟨inside,miss⟩ := r.predecessorMisses hc assigned exit ori deg cap
  have vc : v ∈ C := tails_cycleEdges C ▸ (List.mem_map.mpr ⟨(v,y),assigned,rfl⟩)
  have vw := (r.same v).mp (r.chosen.cycle_subset hc vc)
  obtain ⟨L,nd,large,out⟩ := deg.2 v (r.s.sub vw)
  have lim := cardLE nd (B := select r.U (E v) ++ r.chosen.path.vertices.drop r.k) (by
    intro z hz
    obtain ⟨zt,arc⟩ := out z hz
    rcases r.inW.mp (inside z zt arc) with path|spare
    · rw [← List.take_append_drop r.k r.chosen.path.vertices] at path
      exact List.mem_append_right _ ((List.mem_append.mp path).resolve_left (fun h => miss z h arc))
    · exact List.mem_append_left _ (mem_select.mpr ⟨spare,arc⟩))
  rw [List.length_append,List.length_drop,r.pathOrder] at lim
  omega

end ReturnData
end Thomasse.AllDegrees
