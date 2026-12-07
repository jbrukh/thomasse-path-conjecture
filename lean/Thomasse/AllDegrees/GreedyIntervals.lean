import Thomasse.AllDegrees.MarkedCycle

namespace Thomasse.AllDegrees

/-- Among the next lap's marked ends, keep those whose interval contains
the current end. The marks are numbered in order on the repeated cycle. -/
noncomputable def coveringMarks (s : Nat) (left right : Nat → Nat) (i : Nat) : List Nat :=
  select (List.range' i s) (fun j => left j ≤ right i)

/-- Select the earliest remaining end and discard every remaining interval
containing it. If each selection discards at most s intervals and pays a
bonus per selection, the disjoint selections pay for the whole list. Here
weight k counts positions strictly before k. -/
private theorem greedySelections (left right weight : Nat → Nat) (s bonus : Nat)
    (width : ∀ i, left i ≤ right i) (mono : ∀ x y, x ≤ y → weight x ≤ weight y)
    (budget : ∀ i (removed : List Nat), removed.Nodup →
      (∀ j ∈ removed, i ≤ j ∧ left j ≤ right i) →
      removed.length ≤ s ∧ removed.length + bonus + weight (left i) ≤ weight (right i+1))
    (remaining : List Nat) (sorted : remaining.Pairwise (· < ·)) (lo hi : Nat) (bounds : lo ≤ hi)
    (inside : ∀ j ∈ remaining, lo ≤ left j ∧ right j < hi) :
    ∃ selections, remaining.length ≤ selections*s ∧
      remaining.length + selections*bonus + weight lo ≤ weight hi := by
  classical
  cases remaining with
  | nil => exact ⟨0,by simp,by simpa using mono lo hi bounds⟩
  | cons i tail =>
    obtain ⟨afterI,tailSorted⟩ := List.pairwise_cons.mp sorted
    let removed := select tail (fun j => left j ≤ right i)
    let kept := select tail (fun j => ¬ left j ≤ right i)
    have split : removed.length + kept.length = tail.length := select_split tail _
    have removedBefore (j) (hj : j ∈ removed) := afterI j (mem_select.mp hj).1
    have distinct : (i :: removed).Nodup := List.nodup_cons.mpr
      ⟨fun h => Nat.lt_irrefl i (removedBefore i h), select_nodup (tailSorted.imp Nat.ne_of_lt) _⟩
    have pay := budget i (i :: removed) distinct (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hr
      · exact ⟨Nat.le_refl _,width _⟩
      · exact ⟨Nat.le_of_lt (removedBefore j hr),(mem_select.mp hr).2⟩)
    have atI := inside i (List.mem_cons_self ..)
    have keptSorted : kept.Pairwise (· < ·) := tailSorted.filter _
    obtain ⟨k,num,total⟩ := greedySelections left right weight s bonus width mono budget
      kept keptSorted (right i+1) hi atI.2 (by
        intro j hj
        obtain ⟨inTail,apart⟩ := mem_select.mp hj
        exact ⟨by omega,(inside j (List.mem_cons_of_mem _ inTail)).2⟩)
    have first := mono lo (left i) atI.1
    refine ⟨k+1,?_,?_⟩ <;> simp only [List.length_cons,Nat.succ_mul] at * <;> omega
termination_by remaining.length
decreasing_by
  have eq : remaining = i :: tail := by assumption
  rw [eq]
  change kept.length < tail.length+1
  omega

/-- Lemma 15 on the repeated cycle. The first lap of ends lies in positions
0 through 2n-1, leaving room for intervals that cross the cut. Each later
lap is shifted by n. The pointwise charge counts all intervals containing
the selected end, including its own. -/
theorem greedyIntervalBound (s n t D : Nat) (left right weight : Nat → Nat)
    (positive : 0 < s) (surplus : 2 ≤ D)
    (ordered : ∀ i j, i < j → right i < right j)
    (firstLap : ∀ i, i < s → right i < 2*n)
    (period : ∀ i, right (i+s) = right i+n)
    (width : ∀ i, left i ≤ right i ∧ right i < left i+n)
    (mono : ∀ x y, x ≤ y → weight x ≤ weight y)
    (repeatWeight : ∀ x, weight (x+n) = weight x+t)
    (charge : ∀ i, (coveringMarks s left right i).length + (D-1) + weight (left i) ≤
      weight (right i+1)) : s + D ≤ t+1 := by
  have budget (i : Nat) (removed : List Nat) (nd : removed.Nodup)
      (contains : ∀ j ∈ removed, i ≤ j ∧ left j ≤ right i) :
      removed.length ≤ s ∧ removed.length + (D-1) + weight (left i) ≤ weight (right i+1) := by
    have count := cardLE nd (B := coveringMarks s left right i) (by
      intro j hj
      obtain ⟨ij,covers⟩ := contains j hj
      have upper : j < i+s := by
        apply Nat.lt_of_not_ge
        intro late
        have later : right (i+s) ≤ right j := by
          rcases Nat.eq_or_lt_of_le late with eq | lt
          · exact eq ▸ Nat.le_refl _
          · exact Nat.le_of_lt (ordered _ _ lt)
        rw [period] at later
        have w := (width j).2
        omega
      exact mem_select.mpr ⟨List.mem_range'_1.mpr ⟨ij,upper⟩,covers⟩)
    have cap : (coveringMarks s left right i).length ≤ s := by
      have parts := select_split (List.range' i s) (fun j => left j ≤ right i)
      change (coveringMarks s left right i).length + _ = _ at parts
      simp only [List.length_range'] at parts
      omega
    have pay := charge i
    omega
  have endBound (N i : Nat) (h : i < N*s) : right i < (N+1)*n := by
    induction N generalizing i with
    | zero => simp at h
    | succ N ih =>
      by_cases early : i < s
      · have bound := firstLap i early
        exact Nat.lt_of_lt_of_le bound (Nat.mul_le_mul_right n (by omega))
      · have shift : i = (i-s)+s := by omega
        have smaller : i-s < N*s := by rw [Nat.succ_mul] at h; omega
        have prev := ih (i-s) smaller
        rw [shift,period,Nat.succ_mul]
        omega
  have laps (N : Nat) : weight (N*n) = weight 0 + N*t := by
    induction N with
    | zero => simp
    | succ N ih => rw [Nat.succ_mul,repeatWeight,ih,Nat.succ_mul,Nat.add_assoc]
  let N := t+1
  obtain ⟨k,num,total⟩ := greedySelections left right weight s (D-1) (fun i => (width i).1)
    mono budget (List.range (N*s)) List.pairwise_lt_range 0 ((N+1)*n) (Nat.zero_le _)
    (fun i hi => ⟨Nat.zero_le _,endBound N i (List.mem_range.mp hi)⟩)
  simp only [List.length_range] at num total
  have selections : N ≤ k := Nat.le_of_mul_le_mul_right num positive
  have bonuses := Nat.mul_le_mul_right (D-1) selections
  rw [laps,Nat.succ_mul N t] at total
  apply Nat.le_of_not_gt
  intro tooFew
  have short : t+1 ≤ s+(D-1) := by omega
  have needed := Nat.mul_le_mul_left N short
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add] at needed
  dsimp only [N] at *
  omega

private theorem coveringMarks_period {s n : Nat} {left right : Nat → Nat}
    (lp : ∀ i, left (i+s) = left i+n) (rp : ∀ i, right (i+s) = right i+n) (i : Nat) :
    (coveringMarks s left right (i+s)).length = (coveringMarks s left right i).length := by
  classical
  have same (j) : left (s+j) ≤ right (i+s) ↔ left j ≤ right i := by
    rw [Nat.add_comm s j,lp,rp]; omega
  unfold coveringMarks select
  rw [show List.range' (i+s) s = (List.range' i s).map (s+·) by
    rw [List.map_add_range',Nat.add_comm i s], List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro j _
  exact decide_eq_decide.mpr (same j)

private theorem repeatLaps {P : Nat → Prop} {s : Nat} (positive : 0 < s)
    (first : ∀ i, i < s → P i) (step : ∀ i, P i → P (i+s)) (j : Nat) : P j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases early : j < s
    · exact first j early
    · have eq : j-s+s = j := by omega
      exact eq ▸ step (j-s) (ih (j-s) (by omega))

/-- Count marked ends and A-vertices on an arbitrary finite cycle. Marks
are listed as increasing positions in one lap. An interval at the i-th
lifted mark includes both left i and its right endpoint. Repeating the
paper's intervals translates both boundaries by a lap. Width and charge
are required only for the marks on the first lap, including those whose
intervals cross the cut. -/
theorem countCycleIntervals {V : Type u} {C : List V} (simple : C.Nodup)
    (nonempty : 0 < C.length) (x₀ : V) (A : V → Prop) (marks : List Nat)
    (active : 0 < marks.length) (sorted : marks.Pairwise (· < ·))
    (below : ∀ j ∈ marks, j < C.length) (left : Nat → Nat) {D : Nat} (surplus : 2 ≤ D) :
    let right := lapPosition C.length marks
    (∀ i, left (i+marks.length) = left i+C.length) →
    (∀ i, i < marks.length → left i ≤ right i ∧ right i+1 < left i+C.length) →
    (∀ i, i < marks.length → (coveringMarks marks.length left right i).length + (D-1) ≤
      (select (seg C x₀ (left i) (right i+1)) A).length) →
    marks.length + D ≤ (select C A).length + 1 := by
  intro right lp firstWidth firstCharge
  have rp (i) : right (i+marks.length) = right i+C.length := lapPosition_period active i
  have width := repeatLaps active firstWidth (fun i prev => by rw [lp,rp]; omega)
  have charge := repeatLaps active firstCharge (fun i prev => by
    rw [coveringMarks_period lp rp,lp,rp,show right i+C.length+1 = right i+1+C.length by omega,segment_period]
    exact prev)
  let weight := fun k => (select (seg C x₀ 0 k) A).length
  have split {x y : Nat} (h : x ≤ y) :
      weight y = weight x + (select (seg C x₀ x y) A).length := by
    dsimp only [weight]
    rw [segment_split C x₀ (Nat.zero_le x) h,select_append,List.length_append]
  refine greedyIntervalBound marks.length C.length (select C A).length D left right weight active surplus
    (fun _ _ lt => lapPosition_ordered active sorted below lt) ?_ (lapPosition_period active)
    (fun i => ⟨(width i).1,by have h := (width i).2; omega⟩)
    (fun x y h => by rw [split h]; omega) ?_ ?_
  · intro i hi
    have small := below _ (cyc_mem active i (x0 := 0))
    dsimp only [right,lapPosition]
    rw [Nat.div_eq_of_lt hi]
    omega
  · intro x
    have lap := vertexCount (seg_nodup (x0 := x₀) simple nonempty (Nat.le_refl (x+C.length))) simple
      (fun v => by
        rw [mem_seg]
        exact ⟨fun ⟨j,_,_,e⟩ => e ▸ cyc_mem nonempty j,fun h => cyc_surj nonempty h x⟩) A
    rw [split (Nat.le_add_right x C.length),lap]
  · intro i
    have pay := charge i
    rw [split (show left i ≤ right i+1 by have h := (width i).1; omega)]
    omega

end Thomasse.AllDegrees
