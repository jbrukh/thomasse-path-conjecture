import Thomasse.AllDegrees.Laps

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

theorem select_append (A B : List V) (P : V → Prop) :
    select (A++B) P = select A P ++ select B P := by classical simp [select]

noncomputable def markIndices (C : List V) (x₀ : V) (Y : V → Prop) :=
  select (List.range C.length) (fun j => Y (cyc C x₀ (j+1)))

theorem markIndices_size {C : List V} (nd : C.Nodup) (n : 0 < C.length) (x₀ : V) (Y : V → Prop) :
    (markIndices C x₀ Y).length = (select C Y).length := by
  classical
  let next := fun j => cyc C x₀ (j+1)
  let lap := (List.range C.length).map next
  have simple : lap.Nodup := List.pairwise_map.mpr (List.pairwise_lt_range.imp_of_mem (by
    intro i j _ hj lt eq
    have bound := List.mem_range.mp hj
    have := cyc_inj nd n (x0 := x₀) (by omega : i+1 ≤ j+1) (by omega) eq
    omega))
  have covers (x) : x ∈ lap ↔ x ∈ C := by
    constructor
    · intro h; obtain ⟨j,_,rfl⟩ := List.mem_map.mp h; exact cyc_mem n _
    · intro xc
      obtain ⟨i,lo,hi,eq⟩ := cyc_surj (x0 := x₀) n xc 1
      refine List.mem_map.mpr ⟨i-1,List.mem_range.mpr (by omega),?_⟩
      simpa [next,show i-1+1=i by omega] using eq
  have count := vertexCount simple nd covers Y
  have mapped : select lap Y = (markIndices C x₀ Y).map next := by
    simp [select,lap,markIndices,List.filter_map,next,Function.comp_def]
  rwa [mapped,List.length_map] at count

noncomputable def cumulative (C : List V) (x₀ : V) (P : V → Prop) (t : Nat) :=
  (select (seg C x₀ 0 (t+1)) P).length

theorem cumulative_add {C : List V} (nd : C.Nodup) (n : 0 < C.length) (x₀ : V)
    (P : V → Prop) (t : Nat) :
    cumulative C x₀ P (t+C.length) = cumulative C x₀ P t + (select C P).length := by
  have simple := seg_nodup (x0 := x₀) nd n (Nat.le_refl ((t+1)+C.length))
  have same := vertexCount simple nd (fun x => by
    rw [mem_seg]
    exact ⟨fun ⟨j,_,_,h⟩ => h ▸ cyc_mem n j,fun h => cyc_surj n h _⟩) P
  unfold cumulative
  rw [show t+C.length+1=t+1+C.length by omega,segment_split C x₀ (Nat.zero_le (t+1)) (by omega),
    select_append,List.length_append,same]

/-- A cumulative difference pays for distinct marked vertices supported
between two physical positions. -/
theorem betweenCounts {C : List V} (x₀ : V) (P : V → Prop) {x y : Nat} (xy : x ≤ y)
    (H : List V) (nd : H.Nodup)
    (inside : ∀ h ∈ H, P h ∧ ∃ j, x < j ∧ j ≤ y ∧ cyc C x₀ j = h) :
    H.length + cumulative C x₀ P x ≤ cumulative C x₀ P y := by
  have bound := cardLE nd (B := select (seg C x₀ (x+1) (y+1)) P) (by
    intro v hv
    obtain ⟨mark,j,lo,hi,e⟩ := inside v hv
    exact mem_select.mpr ⟨mem_seg.mpr ⟨j,lo,by omega,e⟩,mark⟩)
  unfold cumulative
  rw [segment_split C x₀ (Nat.zero_le (x+1)) (by omega : x+1 ≤ y+1),select_append,List.length_append]
  omega

/-- For a marked physical position, the left boundary is the first entry
it hits in the preceding lap. -/
structure HitBoundary (C : List V) (x₀ : V) (A : V → Prop) (E : V → V → Prop) (t : Nat) where
  left : Nat
  proper : t+1-C.length < left
  width : left ≤ t
  entry : A (cyc C x₀ left)
  edge : E (cyc C x₀ t) (cyc C x₀ left)
  earliest : ∀ j, t+1-C.length ≤ j → j ≤ t → A (cyc C x₀ j) →
    E (cyc C x₀ t) (cyc C x₀ j) → left ≤ j

theorem HitBoundary.period {C : List V} {x₀ : V} {A : V → Prop} {t : Nat}
    (b : HitBoundary C x₀ A E t) (c : HitBoundary C x₀ A E (t+C.length)) (big : C.length ≤ t) :
    c.left = b.left + C.length := by
  have hi := c.earliest (b.left+C.length) (by have := b.proper; omega) (by have := b.width; omega)
    (by rw [cyc_add_length]; exact b.entry) (by rw [cyc_add_length,cyc_add_length]; exact b.edge)
  have lb := c.proper
  have undo : c.left - C.length + C.length = c.left := by omega
  have same : cyc C x₀ (c.left - C.length) = cyc C x₀ c.left := by
    calc
      _ = cyc C x₀ (c.left - C.length + C.length) := (cyc_add_length _).symm
      _ = _ := congrArg _ undo
  have lo := b.earliest (c.left-C.length) (by omega) (by have := c.width; omega)
    (same ▸ c.entry) (by rw [same,← cyc_add_length (C := C) (x0 := x₀) t]; exact c.edge)
  omega

namespace ReturnData
variable {T : List V} {d a : Nat} (r : ReturnData E T d a)

theorem boundaryAt (ori : Oriented E) (deg : MinOut E T d) (a3 : 3 ≤ a)
    (surp : 2 ≤ r.surplus)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    {C : List V} (hc : C ∈ r.chosen.spares) (x₀ : V) {t : Nat} (big : C.length ≤ t)
    (exit : cyc C x₀ (t+1) ∈ r.exits) :
    Nonempty (HitBoundary C x₀ (fun x => x ∈ r.entries) E t) := by
  let z := cyc C x₀
  have cy := r.chosen.cycles C hc
  have n := List.length_pos_iff.mpr cy.2.1
  have assigned := cycleAssigned cy x₀ t
  have score := r.rowSurplus hc assigned exit ori deg surp cap
  have atLeast : (r.targets (z t)).length > 0 := by change _ ≤ (r.targets (z t)).length at score; omega
  obtain ⟨x,hx⟩ := List.length_pos_iff_exists_mem.mp atLeast
  obtain ⟨xa,hit⟩ := mem_select.mp hx
  have xc := r.headsOnCycle ori deg a3 cap hc assigned exit xa hit
  let b := t+1-C.length
  have lap : b+C.length = t+1 := by dsimp [b]; omega
  obtain ⟨j,lo,hi,eq⟩ := cyc_surj (x0 := x₀) n xc b
  let candidate := fun j => b ≤ j ∧ j ≤ t ∧ z j ∈ r.entries ∧ E (z t) (z j)
  obtain ⟨l,hl,least⟩ := leastValue (P := candidate)
    ⟨j,lo,by omega,(by change cyc C x₀ j ∈ _; rw [eq]; exact xa),
      (by change E _ (cyc C x₀ j); rw [eq]; exact hit)⟩
  have proper : b < l := by
    have low := hl.1
    have beta : z b = z (t+1) := by rw [← lap]; exact (cyc_add_length b).symm
    have ne : l ≠ b := by
      intro same
      have inA := hl.2.2.1
      rw [same,beta] at inA
      exact r.entriesMissExits ori deg a3 cap _ inA exit
    omega
  exact ⟨⟨l,proper,hl.2.1,hl.2.2.1,hl.2.2.2,fun j lo hi x h => least j ⟨lo,hi,x,h⟩⟩⟩

end ReturnData
end Thomasse.AllDegrees
