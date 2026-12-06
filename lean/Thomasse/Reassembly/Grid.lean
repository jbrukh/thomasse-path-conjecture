import Thomasse.Basic
import Thomasse.Reassembly.RowOrder

/-!
# Reassembly, part 2: one cycle from a grid of pieces

`stitch` concatenates internally disjoint walks.  A `Grid` is a `j × j` array of
pieces, each leading from one cut to the next cut on the tour of `RowOrder`; the
pieces are pairwise disjoint, cover `C`, and at least one contains a vertex outside
`C`.  `gridCycle` assembles the pieces into a single cycle longer than `C`.

A `Routing` describes the same situation before rewiring: the gaps of the original
cycle between consecutive cuts, and for each cut a route through the exterior to
the successor of the cut in the next row of its column.  `Routing.makeGrid` turns a
routing into a grid.
-/
namespace Thomasse
universe u
variable {V : Type u} (E : V → V → Prop)

/-- Concatenate a finite sequence of walks whose vertex lists are pairwise disjoint
into one walk with a duplicate-free vertex list. -/
theorem stitch (N : Nat) (start : Nat → V) (piece : Nat → List V)
    (arcs : ∀ n < N, Walk E (start n) (piece n) (start (n+1)))
    (simple : ∀ n < N, (piece n).Nodup)
    (sep : ∀ n < N, ∀ m < N, ∀ v ∈ piece n, v ∈ piece m → n = m) :
    ∃ B, Walk E (start 0) B (start N) ∧ B.Nodup ∧
      ∀ v, v ∈ B ↔ ∃ n < N, v ∈ piece n := by
  induction N with
  | zero => exact ⟨[],.stop _,by simp,by simp⟩
  | succ N ih =>
    obtain ⟨A,w,nd,mem⟩ := ih (fun i h => arcs i (by omega))
      (fun i h => simple i (by omega))
      (fun i hi k hk => sep i (by omega) k (by omega))
    refine ⟨A ++ piece N,join E w (arcs N (by omega)),?_,?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨nd,simple N (by omega),?_⟩
      intro v hv u hu eq
      subst u
      obtain ⟨i,l,h⟩ := (mem v).mp hv
      have := sep i (by omega) N (by omega) v h hu
      omega
    intro v
    rw [List.mem_append,mem]
    constructor
    · rintro (⟨i,l,h⟩|h)
      · exact ⟨i,by omega,h⟩
      exact ⟨N,by omega,h⟩
    rintro ⟨i,l,h⟩
    by_cases eq : i = N
    · subst i; exact .inr h
    exact .inl ⟨i,by omega,h⟩

/-- A grid of pieces.  Each piece begins at its cut, takes the assigned detour, and
follows the original interval up to (excluding) the next cut.  Only local walks,
disjointness and vertex coverage are required, not a global tour. -/
structure Grid (T C : List V) (j : Nat) where
  order : RowOrder j
  cut : Nat → Nat → V
  piece : Nat → Nat → List V
  path : ∀ i < j, ∀ t < j,
    Walk E (cut i t) (piece i t) (cut (order.next i t).1 (order.next i t).2)
  simple : ∀ i < j, ∀ t < j, (piece i t).Nodup
  sep : ∀ i < j, ∀ t < j, ∀ a < j, ∀ b < j,
    ∀ v ∈ piece i t, v ∈ piece a b → i = a ∧ t = b
  inside : ∀ i < j, ∀ t < j, piece i t ⊆ T
  cover : ∀ v ∈ C, ∃ i < j, ∃ t < j, v ∈ piece i t
  extra : ∃ i < j, ∃ t < j, ∃ v ∈ piece i t, v ∉ C

/-- A grid yields a single cycle through all vertices of `C` and at least one more
vertex.  The pieces are stitched in the order of the tour of `RowOrder`, which
visits every cut exactly once before returning to its start. -/
theorem gridCycle {T C : List V} {j : Nat} (nd : C.Nodup) (g : Grid E T C j) :
    ∃ B, Cycle E B ∧ B ⊆ T ∧ C.length < B.length := by
  let p := g.order
  let start := fun n => g.cut (p.row n) (n%j)
  let piece := fun n => g.piece (p.row n) (n%j)
  have r (n) : p.row n < j := Nat.mod_lt _ p.pos
  have c (n : Nat) : n%j < j := Nat.mod_lt _ p.pos
  have localPath (n) (h : n < j*j) : Walk E (start n) (piece n) (start (n+1)) := by
    have q := g.path _ (r n) _ (c n)
    change Walk E _ _ (g.cut (p.next (p.row n) (n%j)).1 (p.next (p.row n) (n%j)).2) at q
    rw [p.step n h] at q
    exact q
  have disjoint : ∀ n < j*j, ∀ m < j*j, ∀ v ∈ piece n, v ∈ piece m → n = m := by
    intro n hn m hm v vn vm
    obtain ⟨a,b⟩ := g.sep _ (r n) _ (c n) _ (r m) _ (c m) v vn vm
    exact p.unique hn hm a b
  obtain ⟨B,w,s,mem⟩ := stitch E (j*j) start piece localPath
    (fun n _ => g.simple _ (r n) _ (c n)) disjoint
  have eq : start (j*j) = start 0 := congrArg (fun q : Nat × Nat => g.cut q.1 q.2) p.returns
  rw [eq] at w
  have includes (i t) (hi : i < j) (ht : t < j) : g.piece i t ⊆ B := by
    intro v hv
    obtain ⟨n,l,a,b⟩ := p.visits hi ht
    exact (mem v).mpr ⟨n,l,by unfold piece; rw [a,b]; exact hv⟩
  obtain ⟨i,hi,t,ht,v,hv,fresh⟩ := g.extra
  have vb := includes i t hi ht hv
  refine ⟨B,⟨s,List.ne_nil_of_mem vb,start 0,w⟩,?_,?_⟩
  · intro u hu
    obtain ⟨n,_,m⟩ := (mem u).mp hu
    exact g.inside _ (r n) _ (c n) m
  have sub : v :: C ⊆ B := by
    intro u hu
    rcases List.mem_cons.mp hu with e|m
    · exact e ▸ vb
    obtain ⟨a,ha,b,hb,k⟩ := g.cover u m
    exact includes a b ha hb k
  exact cardLE (List.nodup_cons.mpr ⟨fresh,nd⟩) sub

/-- A selected array, described before any rewiring.  `gap i t` is the interval of
`C` strictly after the cut `(i, t)` and strictly before the next cut.  `route i t`
contains only the vertices inserted outside the old cycle, and leads from the cut
`(i, t)` to the successor of the cut in the next row of the same column. -/
structure Routing (T C : List V) (j : Nat) where
  order : RowOrder j
  cut : Nat → Nat → V
  succ : Nat → Nat → V
  gap : Nat → Nat → List V
  route : Nat → Nat → List V
  interval : ∀ i < j, ∀ t < j, Walk E (succ i t) (gap i t)
    (cut (order.original i t).1 (order.original i t).2)
  jump : ∀ i < j, ∀ t < j, Walk E (cut i t) (cut i t :: route i t) (succ (inc j i) t)
  core : ∀ i < j, ∀ t < j, (cut i t :: gap i t) ⊆ C
  clean : ∀ i < j, ∀ t < j, (cut i t :: gap i t).Nodup
  apart : ∀ i < j, ∀ t < j, ∀ a < j, ∀ b < j, ∀ v ∈ cut i t :: gap i t,
    v ∈ cut a b :: gap a b → i = a ∧ t = b
  cover : ∀ v ∈ C, ∃ i < j, ∃ t < j, v ∈ cut i t :: gap i t
  outside : ∀ i < j, ∀ t < j, Outside T C (route i t)
  simple : ∀ i < j, ∀ t < j, (route i t).Nodup
  separate : ∀ i < j, ∀ t < j, ∀ a < j, ∀ b < j,
    ∀ v ∈ route i t, v ∈ route a b → i = a ∧ t = b
  marked : ∃ i < j, ∃ t < j, route i t ≠ []

namespace Routing
variable {E} {T C : List V} {j : Nat} (r : Routing E T C j)
def block (i t : Nat) := (r.cut i t :: r.route i t) ++ r.gap (inc j i) t

/-- No cut lies in a gap. -/
theorem cross (i t a b : Nat) (hi : i < j) (ht : t < j) (ha : a < j) (hb : b < j) :
    r.cut i t ∉ r.gap a b := by
  intro m
  obtain ⟨u,v⟩ := r.apart i hi t ht a ha b hb _ (by simp) (List.mem_cons_of_mem _ m)
  subst a; subst b
  exact (List.nodup_cons.mp (r.clean i hi t ht)).1 m

include r in
/-- A routing gives a grid: the piece at `(i, t)` is the cut, its exterior route,
and the gap following the cut in the next row of the same column. -/
theorem makeGrid (sub : C ⊆ T) : Nonempty (Grid E T C j) := by
  have small (i) : inc j i < j := Nat.mod_lt _ r.order.pos
  have gapIn (i t) (hi : i < j) (ht : t < j) : r.gap i t ⊆ C :=
    fun _ h => r.core i hi t ht (List.mem_cons_of_mem _ h)
  have cutIn (i t) (hi : i < j) (ht : t < j) : r.cut i t ∈ C :=
    r.core i hi t ht (by simp)
  refine ⟨⟨r.order,r.cut,r.block,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i hi t ht
    have eq : r.order.next i t = r.order.original (inc j i) t := by
      simp [RowOrder.next,RowOrder.original,inc]
    rw [eq]
    exact join E (r.jump i hi t ht) (r.interval _ (small i) t ht)
  · intro i hi t ht
    have ext := r.outside i hi t ht
    apply List.pairwise_append.mpr
    refine ⟨List.nodup_cons.mpr ⟨fun m => ext.2 _ m (cutIn i t hi ht),r.simple i hi t ht⟩,
      (List.nodup_cons.mp (r.clean _ (small i) t ht)).2,?_⟩
    intro v hv w hw eq
    subst w
    rcases List.mem_cons.mp hv with h|h
    · subst v; exact r.cross _ _ _ _ hi ht (small i) ht hw
    exact ext.2 _ h (gapIn _ _ (small i) ht hw)
  · intro i hi t ht a ha b hb v h k
    simp only [block,List.mem_append,List.mem_cons] at h k
    rcases h with (h|h)|h <;> rcases k with (k|k)|k
    · exact r.apart i hi t ht a ha b hb v (by simp [h]) (by simp [k])
    · subst v; exact False.elim ((r.outside a ha b hb).2 _ k (cutIn _ _ hi ht))
    · subst v; exact False.elim (r.cross _ _ _ _ hi ht (small a) hb k)
    · subst v; exact False.elim ((r.outside i hi t ht).2 _ h (cutIn _ _ ha hb))
    · exact r.separate i hi t ht a ha b hb v h k
    · exact False.elim ((r.outside i hi t ht).2 _ h (gapIn _ _ (small a) hb k))
    · subst v; exact False.elim (r.cross _ _ _ _ ha hb (small i) ht h)
    · exact False.elim ((r.outside a ha b hb).2 _ k (gapIn _ _ (small i) ht h))
    · obtain ⟨u,w⟩ := r.apart _ (small i) t ht _ (small a) b hb v
        (List.mem_cons_of_mem _ h) (List.mem_cons_of_mem _ k)
      exact ⟨incInj hi ha u,w⟩
  · intro i hi t ht v h
    simp only [block,List.mem_append,List.mem_cons] at h
    rcases h with (h|h)|h
    · subst v; exact sub (cutIn _ _ hi ht)
    · exact (r.outside i hi t ht).1 h
    exact sub (gapIn _ _ (small i) ht h)
  · intro v hv
    obtain ⟨i,hi,t,ht,h⟩ := r.cover v hv
    rcases List.mem_cons.mp h with eq|h
    · exact ⟨i,hi,t,ht,by simp [block,eq]⟩
    obtain ⟨a,ha,e⟩ := incOnto r.order.pos i hi
    exact ⟨a,ha,t,ht,List.mem_append.mpr (.inr (by rw [e]; exact h))⟩
  · obtain ⟨i,hi,t,ht,h⟩ := r.marked
    obtain ⟨v,L,e⟩ := List.exists_cons_of_ne_nil h
    have m : v ∈ r.route i t := by simp [e]
    exact ⟨i,hi,t,ht,v,by simp [block,m],(r.outside i hi t ht).2 _ m⟩
end Routing

end Thomasse
