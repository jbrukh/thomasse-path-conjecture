import Thomasse.AllDegrees.TwoRoot
import Thomasse.CycleOrder

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem vertexCount {A B : List V} (na : A.Nodup) (nb : B.Nodup)
    (both : ∀ x, x ∈ A ↔ x ∈ B) (P : V → Prop) :
    (select A P).length = (select B P).length := by
  apply Nat.le_antisymm <;> apply cardLE (select_nodup ‹_› _) <;> intro y hy
  · exact mem_select.mpr ⟨(both y).mp (mem_select.mp hy).1,(mem_select.mp hy).2⟩
  · exact mem_select.mpr ⟨(both y).mpr (mem_select.mp hy).1,(mem_select.mp hy).2⟩

theorem segment_split (C : List V) (x₀ : V) {i j k : Nat} (ij : i ≤ j) (jk : j ≤ k) :
    seg C x₀ i k = seg C x₀ i j ++ seg C x₀ j k := by
  unfold seg
  rw [← List.map_append]
  have eq : List.range' i (j-i) ++ List.range' j (k-j) = List.range' i (k-i) := by
    have h := List.range'_append_1 (s := i) (m := j-i) (n := k-j)
    simpa only [show i+(j-i) = j by omega,show (j-i)+(k-j) = k-i by omega] using h
  rw [eq]

theorem segment_period (C : List V) (x₀ : V) (i j : Nat) :
    seg C x₀ (i+C.length) (j+C.length) = seg C x₀ i j := by
  unfold seg
  simp only [Nat.add_sub_add_right,List.range'_eq_map_range,List.map_map]
  apply List.map_congr_left
  intro v _
  change cyc C x₀ (i+C.length+v) = cyc C x₀ (i+v)
  simpa [Nat.add_right_comm] using (cyc_add_length (C := C) (x0 := x₀) (i+v))

theorem segment_get (C : List V) (x₀ : V) {lo hi j : Nat} (lj : lo ≤ j) (jh : j < hi) :
    (seg C x₀ lo hi)[j-lo]? = some (cyc C x₀ j) := by
  have bound : j-lo < (List.range' lo (hi-lo)).length := by simp; omega
  unfold seg
  rw [List.getElem?_map,List.getElem?_eq_getElem bound]
  simp only [Option.map_some,List.getElem_range',Nat.one_mul]
  rw [show lo+(j-lo) = j by omega]
  rfl

/-- Consecutive positions carry actual assignments of the given cycle,
including the wrap at its last vertex. -/
theorem cycleAssigned {C : List V} (cy : Cycle E C) (x₀ : V) (i : Nat) :
    (cyc C x₀ i,cyc C x₀ (i+1)) ∈ cycleEdges C := by
  let R := fun u v => (u,v) ∈ cycleEdges C
  have cycle : Cycle R C := by
    obtain ⟨x,L,eq⟩ := List.exists_cons_of_ne_nil cy.2.1
    refine ⟨cy.1,cy.2.1,x,?_⟩
    rw [eq]
    exact walkOfSteps (E := R) (x::L) x (fun ⟨u,v⟩ h => by simpa only [R,eq,cycleEdges] using h)
  exact cyc_step R cycle i

/-- The path along a nonempty segment of at most one lap. -/
theorem segmentPath {C : List V} (cy : Cycle E C) (x₀ : V) {i j : Nat}
    (ij : i ≤ j) (width : j < i + C.length) :
    ∃ p : Path E, p.first = cyc C x₀ i ∧ p.last = cyc C x₀ j ∧ p.vertices = seg C x₀ i (j+1) := by
  have walk := seg_walk E (fun k => cyc_step E cy (x0 := x₀) k) (j-i) i j (by omega)
  have last : seg C x₀ i (j+1) = seg C x₀ i j ++ [cyc C x₀ j] := by
    rw [segment_split C x₀ ij (Nat.le_succ _)]
    have one : j+1-j = 1 := by omega
    simp [seg,one,List.range'_succ]
  have simple := seg_nodup (x0 := x₀) cy.1 (List.length_pos_iff.mpr cy.2.1) (by omega : j+1 ≤ i+C.length)
  exact ⟨⟨_,_,_,walk,last ▸ simple⟩,rfl,rfl,last.symm⟩

namespace ReturnData
variable {T : List V} {d a : Nat} (r : ReturnData E T d a)

theorem noPin (ori : Oriented E) (deg : MinOut E T d) (a3 : 3 ≤ a)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    {α β : V} (xa : α ∈ r.entries) (yb : β ∈ r.exits)
    (p : Pinned E r.U a α β) (cert : p.certificate (fun z => z ∈ r.exits)) : False := by
  let nd := (List.pairwise_append.mp r.chosen.simple).2.1
  apply Pinned.impossible nd ori a3 r.smallSpare p _ cert
  intro q good
  have wT := r.s.sub (r.inW.mpr (Or.inr q.free_mem))
  obtain ⟨L,n,lt,heads⟩ := deg.2 q.H.path.last wT
  obtain ⟨ent,exit⟩ := q.attainable (fun x => x ∈ r.entries) xa yb good
  exact Nat.le_trans lt (cardLE n (fun {y} hy => mem_select.mpr
    ⟨r.commonHeads cap ent exit (heads y hy).1 (heads y hy).2,(heads y hy).2⟩))

/-- All entry-heads of a marked endpoint lie on its own cycle. On a
different cycle, two openings would exhibit a prohibited long pin. -/
theorem headsOnCycle (ori : Oriented E) (deg : MinOut E T d) (a3 : 3 ≤ a)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    {C : List V} (hc : C ∈ r.chosen.spares) {v β α : V} (assigned : (v,β) ∈ cycleEdges C)
    (yb : β ∈ r.exits) (xa : α ∈ r.entries) (arc : E v α) : α ∈ C := by
  classical
  apply Classical.byContradiction
  intro outside
  obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp hc
  let cs := A ++ B
  have perm : r.chosen.spares.Perm (C::cs) := eq ▸ List.perm_middle
  have shape := perm.flatten.mem_iff (a := α)
  have memRest : α ∈ cs.flatten := (List.mem_append.mp (shape.mp (r.entries_spare cap xa))).resolve_left outside
  have nd := (List.pairwise_append.mp r.chosen.simple).2.1
  have parts := List.pairwise_append.mp (perm.flatten.nodup_iff.mp nd)
  have inc : cs ⊆ r.chosen.spares := fun _ h => perm.mem_iff.mpr (List.mem_cons_of_mem _ h)
  obtain ⟨q⟩ := cycleCoverStart cs (fun D h => r.chosen.cycles _ (inc h)) parts.2.1
    (fun D h => r.legal _ (inc h)) memRest
  obtain ⟨k,root,last,nodes,_⟩ := cutCycle (r.chosen.cycles _ hc) assigned
  refine r.noPin ori deg a3 cap xa yb {
    H := q.val, K := k, legal := q.property.2.2, roots := .inr ⟨root,q.property.1⟩
    apart := fun x hx h => parts.2.2 x (nodes.mem_iff.mp hx) x ((q.property.2.1 x).mp h) rfl
    covers := fun x => List.mem_append.trans ((or_congr nodes.mem_iff (q.property.2.1 x)).trans
      (List.mem_append.symm.trans perm.flatten.mem_iff.symm))
    toK := by rw [last,root]; exact cycleEdges_valid (r.chosen.cycles _ hc) assigned
    toH := by rw [last,q.property.1]; exact arc } ?_
  exact .inl (by change a < k.vertices.length; rw [nodes.length_eq]; exact r.legal _ hc)

/-- Cut a single cycle at an entry and immediately after a marked endpoint.
The pinned interval is short, and each earlier marked position on it misses
the successor of its end. Its coordinates use the same lap for both cuts. -/
theorem intervalRestrictions (ori : Oriented E) (deg : MinOut E T d) (a3 : 3 ≤ a)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    {C : List V} (hc : C ∈ r.chosen.spares) (x₀ : V) {b l t : Nat}
    (lap : b + C.length = t+1) (bl : b < l) (lt : l ≤ t)
    (xa : cyc C x₀ l ∈ r.entries) (exit : cyc C x₀ (t+1) ∈ r.exits)
    (hit : E (cyc C x₀ t) (cyc C x₀ l)) :
    t+1-l ≤ a ∧ ∀ j, l ≤ j → j < t → cyc C x₀ (j+1) ∈ r.exits →
      ¬ E (cyc C x₀ j) (cyc C x₀ (t+1)) := by
  let z := cyc C x₀
  have cy := r.chosen.cycles C hc
  have npos := List.length_pos_iff.mpr cy.2.1
  have beta : z b = z (t+1) := by rw [← lap]; exact (cyc_add_length b).symm
  obtain ⟨k,ks,ke,kn⟩ := segmentPath cy x₀ lt (by omega : t < l+C.length)
  obtain ⟨h,hs,he,hn⟩ := segmentPath cy x₀ (by omega : b ≤ l-1) (by omega : l-1 < b+C.length)
  have hn' : h.vertices = seg C x₀ b l := by simpa only [show l-1+1=l by omega] using hn
  have whole : seg C x₀ b (t+1) = h.vertices ++ k.vertices := by rw [hn',kn,← segment_split _ _ (by omega) (by omega)]
  have nodup := seg_nodup (x0 := x₀) cy.1 npos (by omega : t+1 ≤ b+C.length)
  have blocks := List.pairwise_append.mp ((congrArg List.Nodup whole).mp nodup)
  have covers (v) : (v ∈ h.vertices ∨ v ∈ k.vertices) ↔ v ∈ C := by
    rw [← List.mem_append,← whole,mem_seg]
    constructor
    · rintro ⟨j,_,_,rfl⟩; exact cyc_mem npos j
    · intro vc
      obtain ⟨j,lo,hi,eq⟩ := cyc_surj (x0 := x₀) npos vc b
      exact ⟨j,lo,by omega,eq⟩
  obtain ⟨A,B,eq⟩ := List.mem_iff_append.mp hc
  let cs := A ++ B
  have perm : r.chosen.spares.Perm (C::cs) := eq ▸ List.perm_middle
  have nd := (List.pairwise_append.mp r.chosen.simple).2.1
  have parts := List.pairwise_append.mp (perm.flatten.nodup_iff.mp nd)
  have inc : cs ⊆ r.chosen.spares := fun _ h => perm.mem_iff.mpr (List.mem_cons_of_mem _ h)
  let pack : Packing E := ⟨h,cs,fun D h => r.chosen.cycles _ (inc h),List.pairwise_append.mpr
    ⟨h.simple,parts.2.1,fun x hx y hy => parts.2.2 x ((covers x).mp (.inl hx)) y hy⟩⟩
  have exclude (certificate : a < k.vertices.length ∨
      ∃ j γ, (j,γ) ∈ k.edges ∧ γ ∈ r.exits ∧ E j (z (t+1))) : False := by
    refine r.noPin ori deg a3 cap xa exit {
      H := pack, K := k, legal := fun D h => r.legal _ (inc h)
      roots := .inl ⟨ks,hs.trans beta⟩
      toK := by rw [ke,ks]; exact hit
      toH := by change E k.last h.first; rw [ke,hs.trans beta]; exact cyc_step E cy t
      apart := by
        intro x xk xh
        rcases List.mem_append.mp xh with hh|rest
        · exact blocks.2.2 x hh x xk rfl
        · exact parts.2.2 x ((covers x).mp (.inr xk)) x rest rfl
      covers := by
        intro x
        change x ∈ k.vertices ++ (h.vertices ++ cs.flatten) ↔ x ∈ r.chosen.spares.flatten
        rw [perm.flatten.mem_iff]
        simp only [List.mem_append,List.flatten_cons,← covers]
        simp [or_comm,or_left_comm,or_assoc] } ?_
    exact certificate.imp_right (fun c => ⟨ks,c⟩)
  constructor
  · apply Nat.le_of_not_gt
    intro long
    exact exclude (.inl (by simpa [kn,seg] using long))
  · intro j lo hi marked arc
    have left := segment_get C x₀ lo (by omega : j < t+1)
    have right := segment_get C x₀ (by omega : l ≤ j+1) (by omega : j+1 < t+1)
    rw [← kn] at left right
    rw [show j+1-l = (j-l)+1 by omega] at right
    exact exclude (.inr ⟨z j,z (j+1),stepAt left right,marked,arc⟩)

end ReturnData
end Thomasse.AllDegrees
