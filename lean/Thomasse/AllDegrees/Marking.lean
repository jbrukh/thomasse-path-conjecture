import Thomasse.AllDegrees.CycleCuts

namespace Thomasse.AllDegrees
universe u
variable {V : Type u} {E : V → V → Prop}

/-- At one turn we either miss the entry itself, or we miss the last
eligible exit. Removing the latter from the available exits prevents
counting any missing arc twice. -/
theorem marking (A Y : List V) (p : V → V)
    (separate : ∀ x ∈ A, x ∉ Y)
    (last : ∀ x ∈ A, ∀ L : List V, L ⊆ Y → (∃ y ∈ L, E (p y) x) →
      ∃ y ∈ L, ∀ z ∈ L, z ≠ y → E (p z) x → ¬ E (p z) y)
    (X L : List V) (nx : X.Nodup) (nl : L.Nodup) (xs : X ⊆ A) (ls : L ⊆ Y)
    (room : X.length < L.length) :
    ∃ z ∈ L, ∃ M : List V, M.Nodup ∧ M ⊆ X ++ L ∧ X.length ≤ M.length ∧
      ∀ t ∈ M, ¬ E (p z) t := by
  classical
  induction X generalizing L with
  | nil =>
    obtain ⟨z,T,eq⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp room)
    exact ⟨z,by simp [eq],[],by simp⟩
  | cons x X ih =>
    have xa := xs (List.mem_cons_self ..)
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nx
    have tail : X ⊆ A := fun _ h => xs (List.mem_cons_of_mem _ h)
    obtain ⟨L',sub,nd',size,choice⟩ :
        ∃ L' : List V, L' ⊆ L ∧ L'.Nodup ∧ X.length < L'.length ∧
          ∀ z ∈ L', ∃ t ∈ (x :: X) ++ L, t ∉ X ++ L' ∧ ¬ E (p z) t := by
      by_cases hit : ∃ y ∈ L, E (p y) x
      · obtain ⟨y,yl,hy⟩ := last x xa L ls hit
        refine ⟨L.erase y,fun _ h => List.mem_of_mem_erase h,nl.erase _,?_,?_⟩
        · rw [List.length_erase_of_mem yl]
          simp only [List.length_cons] at room
          omega
        intro z hz
        have off := nl.not_mem_erase (a := y)
        by_cases edge : E (p z) x
        · exact ⟨y,List.mem_append_right _ yl,fun h =>
            (List.mem_append.mp h).elim (fun a => separate _ (tail a) (ls yl)) off,
            hy z (List.mem_of_mem_erase hz) (fun e => off (e ▸ hz)) edge⟩
        · exact ⟨x,by simp,fun h => (List.mem_append.mp h).elim fresh
            (fun u => separate x xa (ls (List.mem_of_mem_erase u))),edge⟩
      · refine ⟨L,List.Subset.refl _,nl,by simp only [List.length_cons] at room; omega,?_⟩
        intro z hz
        exact ⟨x,by simp,fun h => (List.mem_append.mp h).elim fresh
          (fun u => separate x xa (ls u)),fun e => hit ⟨z,hz,e⟩⟩
    obtain ⟨z,hz,M,nm,ms,count,miss⟩ := ih L' nd nd' tail (fun _ h => ls (sub h)) size
    obtain ⟨t,ht,off,no⟩ := choice z hz
    refine ⟨z,sub hz,t::M,List.nodup_cons.mpr ⟨fun h => off (ms h),nm⟩,?_,
      Nat.succ_le_succ count,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact ht
      exact List.mem_append.mpr ((List.mem_append.mp (ms h)).imp
        (List.mem_cons_of_mem _) (fun h => sub h))
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact no
      exact miss _ h

/-- Disjoint cycles determine a unique block containing a given vertex. -/
theorem sameBlock {cs : List (List V)} (nd : cs.flatten.Nodup)
    {C D : List V} (hc : C ∈ cs) (hd : D ∈ cs) {x : V} (xc : x ∈ C) (xd : x ∈ D) :
    C = D := by
  induction cs with
  | nil => contradiction
  | cons B cs ih =>
    obtain ⟨_,rest,apart⟩ := List.pairwise_append.mp nd
    rcases List.mem_cons.mp hc with rfl|h
    · rcases List.mem_cons.mp hd with rfl|g
      · rfl
      exact False.elim (apart x xc x (List.mem_flatten.mpr ⟨_,g,xd⟩) rfl)
    rcases List.mem_cons.mp hd with rfl|g
    · exact False.elim (apart x xd x (List.mem_flatten.mpr ⟨_,h,xc⟩) rfl)
    exact ih rest h g

namespace ReturnData
variable {T : List V} {d a : Nat} (r : ReturnData E T d a)

theorem predecessors : ∃ p : V → V, ∀ y ∈ r.U, (p y,y) ∈ spareEdges r.chosen.spares := by
  classical
  have existsPred : ∀ y, ∃ x, y ∈ r.U → (x,y) ∈ spareEdges r.chosen.spares := by
    intro y
    by_cases h : y ∈ r.U
    · obtain ⟨⟨x,v⟩,hx,eq⟩ := List.mem_map.mp ((heads_spareEdges _).mem_iff.mpr h)
      change v = y at eq
      subst v
      exact ⟨x,fun _ => hx⟩
    exact ⟨y,fun u => False.elim (h u)⟩
  exact ⟨fun y => Classical.choose (existsPred y),fun y => Classical.choose_spec (existsPred y)⟩

/-- Read one lap from α. Among the eligible exits on that lap choose
the last. The two-cut lemma excludes hits from all earlier ones. -/
theorem lastEligible (ori : Oriented E) (deg : MinOut E T d) (a3 : 3 ≤ a)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    (p : V → V) (pred : ∀ y ∈ r.U, (p y,y) ∈ spareEdges r.chosen.spares)
    (α : V) (xa : α ∈ r.entries) (L : List V) (ls : L ⊆ r.exits)
    (hit : ∃ y ∈ L, E (p y) α) :
    ∃ y ∈ L, ∀ z ∈ L, z ≠ y → E (p z) α → ¬ E (p z) y := by
  obtain ⟨C,hc,ac⟩ := List.mem_flatten.mp (r.entries_spare cap xa)
  have cy := r.chosen.cycles _ hc
  have npos := List.length_pos_iff.mpr cy.2.1
  obtain ⟨l,lo,_,al⟩ := cyc_surj (x0 := α) npos ac C.length
  have nd := (List.pairwise_append.mp r.chosen.simple).2.1
  have place (y) (yl : y ∈ L) (edge : E (p y) α) :
      ∃ i, l < i ∧ i < l+C.length ∧ cyc C α i = y ∧ cyc C α (i-1) = p y := by
    have assigned := pred y (mem_select.mp (ls yl)).1
    obtain ⟨D,hd,ad⟩ := List.mem_flatMap.mp assigned
    have eq := sameBlock nd hc hd ac (r.headsOnCycle ori deg a3 cap hd ad (ls yl) xa edge)
    subst D
    have yc : y ∈ C := (heads_cycleEdges C).mem_iff.mp
      (List.mem_map.mpr ⟨(p y,y),ad,rfl⟩)
    obtain ⟨i,li,hi,eq⟩ := cyc_surj (x0 := α) npos yc l
    have ne : l ≠ i := by
      intro e
      have ay := al.symm.trans ((congrArg (cyc C α) e).trans eq)
      exact r.entriesMissExits ori deg a3 cap α xa (ay.symm ▸ ls yl)
    refine ⟨i,by omega,hi,eq,?_⟩
    have actual := cycleAssigned cy α (i-1)
    rw [show i-1+1=i by omega,eq] at actual
    exact predecessorUnique _ ((heads_cycleEdges _).nodup_iff.mpr cy.1) actual ad
  let P := fun i => l < i ∧ i < l+C.length ∧ cyc C α i ∈ L ∧
    E (cyc C α (i-1)) α
  obtain ⟨u,ul,ue⟩ := hit
  obtain ⟨t,lt,ht,et,pt⟩ := place u ul ue
  obtain ⟨i,⟨li,hi,yl,edge⟩,maximal⟩ := maximum P (l+C.length)
    ⟨t,Nat.le_of_lt ht,lt,ht,et.symm ▸ ul,by rw [pt]; exact ue⟩
  refine ⟨cyc C α i,yl,?_⟩
  intro z zl ne arc
  obtain ⟨j,lj,hj,ej,pj⟩ := place z zl arc
  have ji := maximal j (Nat.le_of_lt hj) ⟨lj,hj,ej.symm ▸ zl,by rw [pj]; exact arc⟩
  have neq : j ≠ i := fun e => ne (ej.symm.trans (congrArg (cyc C α) e))
  have ii : i-1+1 = i := by omega
  have jj : j-1+1 = j := by omega
  have result := (r.intervalRestrictions ori deg a3 cap hc α
    (b := i-C.length) (l := l) (t := i-1) (by omega) (by omega) (by omega)
    (by rw [al]; exact xa) (by rw [ii]; exact ls yl) (by rw [al]; exact edge)).2
    (j-1) (by omega) (by omega) (by rw [jj,ej]; exact ls zl)
  rwa [pj,ii] at result

theorem markingContradiction (ori : Oriented E) (deg : MinOut E T d) (a3 : 3 ≤ a)
    (ad : a ≤ d)
    (cap : ∀ z : Packing E, z.support ⊆ T → z.GirthAtLeast (a+1) → z.support.length ≤ 2*d)
    (enough : d+2 ≤ r.entries.length+a) : False := by
  obtain ⟨p,pred⟩ := r.predecessors
  let X := r.entries.take (d-a+1)
  have size : X.length = d-a+1 := by rw [List.length_take]; omega
  have nd : r.U.Nodup := (List.pairwise_append.mp r.chosen.simple).2.1
  have nx : r.entries.Nodup := select_nodup r.s.p.simple _
  have ny : r.exits.Nodup := select_nodup nd _
  have sub : X ⊆ r.entries := fun _ h => List.mem_of_mem_take h
  obtain ⟨z,zy,M,nm,ms,count,miss⟩ := marking r.entries r.exits p
    (r.entriesMissExits ori deg a3 cap) (r.lastEligible ori deg a3 cap p pred)
    X r.exits nx.take ny sub (List.Subset.refl _)
    (by have h := r.exitSize ori deg; have j := r.j_upper; omega)
  have many := cardLE nm (B := select r.U (fun t => ¬ E (p z) t)) (by
    intro t ht
    refine mem_select.mpr ⟨?_,miss t ht⟩
    rcases List.mem_append.mp (ms ht) with h|h
    · exact r.entries_spare cap (sub h)
    exact (mem_select.mp h).1)
  obtain ⟨C,hc,h⟩ := List.mem_flatMap.mp (pred z (mem_select.mp zy).1)
  have degree := r.predecessorDegree hc h zy ori deg cap
  have split := select_split r.U (E (p z))
  have bound := r.spareOrder
  change r.U.length + a + r.b = 2*d at bound
  omega

end ReturnData
end Thomasse.AllDegrees
