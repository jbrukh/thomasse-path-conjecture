import Thomasse.AllDegrees.PinCounts

namespace Thomasse.AllDegrees.Pinned
universe u
variable {V : Type u} {E : V → V → Prop} {W : List V} {a : Nat} {α β : V} {Y : V → Prop}

/-- Lemma 12 for two paths, including its equality condition for every
vertex in Z. The bounds count the nonstart heads on each path. -/
theorem witnessCounts (ref p : Pinned E W a α β Y) (nd : W.Nodup) (ori : Oriented E)
    (a3 : 3 ≤ a) (free : ref.R p.H.path.last)
    (fixed : (family E W a α β Y).Agrees ref p ref.R) :
    let count := 2*(ref.extra p.H.path.last).length
    (p.H.path.vertices.length ≤ a → count ≤ a+ref.blanksOnR+ref.Z.length) ∧
    (a < p.H.path.vertices.length → count ≤ a-1+ref.Z.length+2*ref.blanksOnR ∧
      (count = a-1+ref.Z.length+2*ref.blanksOnR → ∀ x ∈ ref.Z,
        p.H.path.nonstartOverlap (ref.extra p.H.path.last) x)) := by
  classical
  dsimp only
  let h := p.H.path
  let k := p.K
  let w := h.last
  let H := select h.vertices (fun x => E w x ∧ ¬ ref.Q x ∧ (x ≠ h.first ∨ h.vertices.length ≤ a))
  let K := select k.vertices (fun x => E w x ∧ ¬ ref.Q x ∧ x ≠ k.first)
  let oh := (overlaps (positions h.vertices H)).length
  let ok := (overlaps (positions k.vertices K)).length
  have wh (x : V) (hx : x ∈ h.vertices) : x ∈ W :=
    (p.covers _).mp (List.mem_append_right _ (p.H.path_subset hx))
  have wk (x : V) (hx : x ∈ k.vertices) : x ∈ W := (p.covers _).mp (List.mem_append_left _ hx)
  have disj {x : V} (hx : x ∈ h.vertices) (kx : x ∈ k.vertices) : False :=
    p.apart x kx (p.H.path_subset hx)
  have subH : H ⊆ h.vertices := fun _ m => (mem_select.mp m).1
  have subK : K ⊆ k.vertices := fun _ m => (mem_select.mp m).1
  have noRoot {x : V} (nh : x ≠ h.first) (nk : x ≠ k.first) : ¬ (x = α ∨ x = β) :=
    fun e => ((p.rootEq x).mpr e).elim nk nh
  have hWindow (x) (xm : x ∈ H) :
      ∃ A B : List V, h.vertices = A ++ x :: B ∧ (x::B).length ≤ a := by
    obtain ⟨xh,arc,extra,cond⟩ := mem_select.mp xm
    by_cases root : x = h.first
    · have short := cond.resolve_left (fun ne => ne root)
      have list : h.vertices = x :: h.edges.map Prod.snd := root ▸ h.rootList
      exact ⟨[],_,list,list ▸ short⟩
    have nk : x ≠ k.first := fun e => disj xh (e ▸ walkFirst k.walk)
    rcases p.nonrootWindow ref free fixed (wh x xh) arc (noRoot root nk) extra with hits|⟨A,B,eq,_⟩
    · exact hits
    · exact False.elim (disj xh (by change x ∈ p.K.vertices; simp [eq]))
  have kWindow (x) (xm : x ∈ K) :
      ∃ A B : List V, k.vertices = A ++ x :: B ∧ h.vertices.length+(x::B).length ≤ a := by
    obtain ⟨xk,arc,extra,nk⟩ := mem_select.mp xm
    have nh : x ≠ h.first := fun e => disj (e ▸ walkFirst h.walk) xk
    rcases p.nonrootWindow ref free fixed (wk x xk) arc (noRoot nh nk) extra with ⟨A,B,eq,_⟩|hits
    · exact False.elim (disj (by change x ∈ p.H.path.vertices; simp [eq]) xk)
    · exact hits
  have kEstimate := pinCount k K (select_nodup k.simple _) (a-h.vertices.length) (by
    intro x xm
    obtain ⟨A,B,e,s⟩ := kWindow x xm
    exact ⟨A,B,e,by omega⟩)
  change 2*K.length ≤ a-h.vertices.length+1+ok ∧
    (k.last ∉ K → 2*K.length ≤ a-h.vertices.length+ok) at kEstimate
  have hEstimate := freeCount h H (select_nodup h.simple _) ori a (fun _ m => (mem_select.mp m).2.1) hWindow
  change 2*H.length ≤ min h.vertices.length a-1+oh at hEstimate
  have hInside {x y : V} (hx : x ∈ H) (hy : y ∈ H) (pair : (x,y) ∈ h.edges) : x ∈ ref.Z := by
    have edge : p.next x = some y := p.next_iff.mpr
      (List.mem_append_right _ (List.mem_append_left _ pair))
    exact mem_select.mpr ⟨wh x (subH hx),(family E W a α β Y).overlapOutside ref fixed
      (mem_select.mp hx).2.2.1 (mem_select.mp hy).2.2.1 edge⟩
  have kInside {x y : V} (hx : x ∈ K) (hy : y ∈ K) (pair : (x,y) ∈ k.edges) : x ∈ ref.Z := by
    have edge : p.next x = some y := p.next_iff.mpr (List.mem_append_left _ pair)
    exact mem_select.mpr ⟨wk x (subK hx),(family E W a α β Y).overlapOutside ref fixed
      (mem_select.mp hx).2.2.1 (mem_select.mp hy).2.2.1 edge⟩
  let budget := ref.Z.erase k.last
  have charged : oh+ok ≤ budget.length := by
    let BH := select budget (fun x => x ∈ h.vertices)
    let BK := select budget (fun x => x ∉ h.vertices)
    have hc := chargeOverlaps h H BH (select_nodup h.simple _) subH (by
      intro x hx y hy pair
      have ne : x ≠ k.last := fun e => disj (subH hx) (e ▸ (by simp [Path.vertices] : k.last ∈ k.vertices))
      exact mem_select.mpr ⟨(List.mem_erase_of_ne ne).mpr (hInside hx hy pair),subH hx⟩)
    have kc := chargeOverlaps k K BK (select_nodup k.simple _) subK (by
      intro x hx y hy pair
      have before : x ∈ k.before := tails_steps k.before k.last ▸
        (List.mem_map.mpr ⟨(x,y),pair,rfl⟩)
      have ne := (List.pairwise_append.mp k.simple).2.2 x before k.last (by simp)
      exact mem_select.mpr ⟨(List.mem_erase_of_ne ne).mpr (kInside hx hy pair),fun z => disj z (subK hx)⟩)
    have part : BH.length+BK.length = budget.length := select_split ..
    change oh ≤ BH.length at hc
    change ok ≤ BK.length at kc
    omega
  have maxBudget : budget.length ≤ ref.Z.length := List.length_erase_le
  have whereNonroot {x : V} (xm : x ∈ ref.extra w) (nh : x ≠ h.first) (nk : x ≠ k.first) :
      x ∈ H ∨ x ∈ K := by
    obtain ⟨xw,arc,nq⟩ := mem_select.mp xm
    rcases p.nonrootWindow ref free fixed xw arc (noRoot nh nk) nq with ⟨B,L,eq,_⟩|⟨B,L,eq,_⟩
    · exact .inl (mem_select.mpr ⟨by change x ∈ p.H.path.vertices; simp [eq],arc,nq,Or.inl nh⟩)
    · exact .inr (mem_select.mpr ⟨by change x ∈ p.K.vertices; simp [eq],arc,nq,nk⟩)
  have ndExtra : (ref.extra w).Nodup := select_nodup nd _
  have pathPos : 0 < h.vertices.length := List.length_pos_of_mem (walkFirst h.walk)
  constructor
  · intro short
    change h.vertices.length ≤ a at short
    have cover : ref.extra w ⊆ H ++ K ++ [k.first] := by
      intro x xm
      obtain ⟨_,arc,nq⟩ := mem_select.mp xm
      by_cases nk : x = k.first
      · exact List.mem_append_right _ (by simp [nk])
      by_cases nh : x = h.first
      · exact List.mem_append_left _ (List.mem_append_left _ (mem_select.mpr
          ⟨nh ▸ walkFirst h.walk,arc,nq,Or.inr short⟩))
      exact List.mem_append_left _ (List.mem_append.mpr (whereNonroot xm nh nk))
    have bound := cardLE ndExtra cover
    simp only [List.length_append,List.length_singleton] at bound
    change 2*(ref.extra w).length ≤ _
    by_cases eq : h.vertices.length = a
    · have empty : K = [] := List.eq_nil_iff_forall_not_mem.mpr (by
        intro x xm
        obtain ⟨_,B,_,s⟩ := kWindow x xm
        simp only [List.length_cons] at s
        omega)
      rw [empty,List.length_nil] at bound
      rcases ref.numberOfBlanks with l|l <;> omega
    rcases ref.numberOfBlanks with one|two
    · obtain ⟨_,off⟩ := ref.fixedPin p one free fixed
      by_cases q : ref.Q k.last
      · have no : k.last ∉ K := fun m => (mem_select.mp m).2.2.1 q
        have save := kEstimate.2 no
        omega
      · have pinZ : k.last ∈ ref.Z := mem_select.mpr ⟨p.pin_mem,off,q⟩
        have less : budget.length = ref.Z.length-1 := List.length_erase_of_mem pinZ
        have positive := List.length_pos_of_mem pinZ
        omega
    · omega
  · intro long
    change a < h.vertices.length at long
    have empty (x) (xm : x ∈ K) : False := by
      obtain ⟨_,_,_,n⟩ := kWindow x xm
      omega
    let roots := select [h.first,k.first] (E w)
    have cover : ref.extra w ⊆ H ++ roots := by
      intro x xm
      have arc := (mem_select.mp xm).2.1
      by_cases nh : x = h.first
      · exact List.mem_append_right _ (mem_select.mpr ⟨by simp [nh],arc⟩)
      by_cases nk : x = k.first
      · exact List.mem_append_right _ (mem_select.mpr ⟨by simp [nk],arc⟩)
      exact List.mem_append_left _ ((whereNonroot xm nh nk).resolve_right (empty x))
    have size := cardLE ndExtra cover
    rw [List.length_append] at size
    have nroots : roots.length ≤ ref.blanksOnR := ref.rootHeadCount p long free fixed
    change 2*(ref.extra w).length ≤ _ ∧ _
    refine ⟨by omega,?_⟩
    intro eq x hx
    change 2*(ref.extra w).length = _ at eq
    have tight : ref.Z.length ≤ oh := by omega
    obtain ⟨xm,y,ym,arc⟩ := allOverlaps h H ref.Z (select_nodup h.simple _) subH
      (fun _ mx _ my arc => hInside mx my arc) tight x hx
    have marks (z) (hz : z ∈ H) : z ≠ h.first ∧ z ∈ ref.extra w := by
      obtain ⟨onH,hit,nq,cond⟩ := mem_select.mp hz
      exact ⟨cond.resolve_right (Nat.not_le_of_lt long),mem_select.mpr ⟨wh z onH,hit,nq⟩⟩
    exact ⟨(marks x xm).1,(marks x xm).2,y,(marks y ym).2,(marks y ym).1,arc⟩

/-- The complete short- and long-window estimates for an actual two-path
witness. If the first root is immobile, the long-window estimate saves
one extra unit because that root cannot contribute an overlap. -/
theorem witnessBounds (ref p : Pinned E W a α β Y) (nd : W.Nodup) (ori : Oriented E)
    (a3 : 3 ≤ a) (free : ref.R p.H.path.last)
    (fixed : (family E W a α β Y).Agrees ref p ref.R) :
    let count := 2*(ref.extra p.H.path.last).length
    (p.H.path.vertices.length ≤ a → count ≤ a+ref.blanksOnR+ref.Z.length) ∧
    (a < p.H.path.vertices.length → count ≤ a-1+ref.Z.length+2*ref.blanksOnR ∧
      (¬ ref.R α → count+1 ≤ a-1+ref.Z.length+2*ref.blanksOnR)) := by
  obtain ⟨short,long⟩ := ref.witnessCounts p nd ori a3 free fixed
  refine ⟨short,fun wide => ?_⟩
  obtain ⟨upper,equality⟩ := long wide
  refine ⟨upper,fun off => ?_⟩
  have ax : α ∈ W := by
    rcases p.roots with ⟨u,_⟩|⟨_,v⟩
    · exact u ▸ (p.covers _).mp (List.mem_append_left _ (walkFirst p.K.walk))
    · exact v ▸ (p.covers _).mp (List.mem_append_right _ (p.H.path_subset (walkFirst p.H.path.walk)))
  have rootZ : α ∈ ref.Z := mem_select.mpr ⟨ax,off,ref.rootNotImage (Or.inl rfl)⟩
  apply Nat.lt_of_le_of_ne upper
  intro eq
  obtain ⟨notStart,_,y,_,_,edge⟩ := equality eq α rootZ
  rcases p.roots with ⟨pin,_⟩|⟨_,root⟩
  · have tail := p.H.edgeTails.mem_iff.mp (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨(α,y),List.mem_append_left _ edge,rfl⟩))
    have onPin : α ∈ p.K.vertices := (congrArg (fun x => x ∈ p.K.vertices) pin).mp (walkFirst p.K.walk)
    exact p.apart α onPin tail
  · exact notStart root.symm

/-- The two-path exclusion, with both the long pin and the short pin
alternatives and the extremal equality case. -/
theorem impossible (nd : W.Nodup) (ori : Oriented E) (a3 : 3 ≤ a) {d : Nat}
    (small : W.length + a + 1 ≤ 2*d) (ref : Pinned E W a α β Y)
    (degree : ∀ p : Pinned E W a α β Y, d ≤ (select W (E p.H.path.last)).length) : False := by
  classical
  let F := family E W a α β Y
  let I := select W (fun x => ref.R x ∧ ref.Q x)
  have good := F.mobileQualifies ref (fun _ => True) trivial
  have rows := orientationRows nd ori ref.R ref.Q d ref.blanksOnR (by
    intro w _ rw
    obtain ⟨_,c,e,_⟩ := good.2 w rw
    change c.H.path.last = w at e
    exact e ▸ degree c) (ref.blankBound nd)
  have ell := ref.numberOfBlanks
  by_cases empty : I = []
  · have veryLong (p : Pinned E W a α β Y) (mobile : ref.R p.H.path.last)
        (fixed : F.Agrees ref p ref.R) : a < p.H.path.vertices.length ∧ ref.R α := by
      have lo := rows.1 empty p.H.path.last p.free_mem mobile
      change 2*d+ref.Z.length+ref.blanksOnR ≤ 2*(ref.extra p.H.path.last).length+W.length at lo
      obtain ⟨short,long⟩ := ref.witnessBounds p nd ori a3 mobile fixed
      have isLong : a < p.H.path.vertices.length := by
        apply Nat.lt_of_not_ge
        intro h
        have hi := short h
        omega
      refine ⟨isLong,?_⟩
      apply Classical.byContradiction
      intro off
      have strict := (long isLong).2 off
      rcases ell with e|e <;> omega
    obtain ⟨_,mobile⟩ := veryLong ref good.1 (fun _ _ => rfl)
    obtain ⟨_,p,e,fixed⟩ := good.2 α mobile
    change p.H.path.last = α at e
    obtain ⟨long,_⟩ := veryLong p ((congrArg ref.R e).mpr mobile) fixed
    have equal : p.H.path.first = p.H.path.last := by
      rcases p.roots with ⟨k,_⟩|⟨_,h⟩
      · have h : p.H.path.last ∈ p.H.support := p.H.path_subset (by simp [Path.vertices])
        exact False.elim (p.apart _ (walkFirst p.K.walk)
          ((congrArg (fun v => v ∈ p.H.support) (k.trans e.symm)).mpr h))
      · exact h.trans e.symm
    cases hb : p.H.path.before with
    | nil => simp [Path.vertices,hb] at long; omega
    | cons x L =>
      have root := walkHead p.H.path.walk
      have same : x = p.H.path.last := (by simpa [hb] using root : x = p.H.path.first).trans equal
      have bad := (List.pairwise_append.mp p.H.path.simple).2.2 x (by simp [hb]) p.H.path.last (by simp)
      exact bad same
  · obtain ⟨w,member,lo⟩ := rows.2 empty
    obtain ⟨_,mob,_⟩ := mem_select.mp member
    obtain ⟨_,p,e,fixed⟩ := good.2 w mob
    change p.H.path.last = w at e
    subst w
    change 2*d+ref.Z.length+ref.blanksOnR+1 ≤ 2*(ref.extra p.H.path.last).length+W.length at lo
    obtain ⟨short,long⟩ := ref.witnessBounds p nd ori a3 mob fixed
    by_cases h : p.H.path.vertices.length ≤ a
    · have hi := short h; omega
    · have hi := (long (by omega)).1
      rcases ell with e|e <;> omega

end Thomasse.AllDegrees.Pinned
