import Thomasse.AllDegrees.PinMoves

namespace Thomasse.AllDegrees.Pinned
universe u
variable {V : Type u} {E : V → V → Prop} {W : List V} {a : Nat} {α β : V}

/-- The joining arc is used to count positions. It is never a switch
arc because its tail is the fixed end. -/
def joined (p : Pinned E W a α β) : Path E :=
  p.K.append p.H.path p.toH (fun x hx h => p.apart x hx (p.H.path_subset h))

theorem twoPathBound (nd : W.Nodup) (ori : Oriented E) (a3 : 3 ≤ a)
    (ref : Pinned E W a α β) :
    ∃ q, (family E W a α β).Reach ref ref.allowed q ∧
      2*(select W (E q.H.path.last)).length+1 ≤ W.length+a := by
  let F := family E W a α β
  let R := F.Ends ref ref.allowed
  have fixed (p) (reach : F.Reach ref ref.allowed p) : p.K.last = ref.K.last :=
    (F.permitted ref ref.allowed ⟨rfl,.inl rfl⟩ reach).1
  have window (p) (reach : F.Reach ref ref.allowed p) (y) (yw : y ∈ W)
      (hit : E p.H.path.last y) (extra : ¬ F.InImage ref R y) (off : y ∉ [α,β]) :
      ∃ A L : List V, p.joined.vertices = A ++ y::L ∧ (y::L).length ≤ a := by
    rw [joined,Path.vertices_append]
    rcases p.nonrootWindow ref reach yw hit (by simpa using off) extra with
      ⟨A,B,eq,len⟩|⟨A,B,eq,len⟩
    · exact ⟨p.K.vertices++A,B,by rw [eq,List.append_assoc],len⟩
    · exact ⟨A,B++p.H.path.vertices,by simp [eq],by
        simp only [List.length_cons,List.length_append] at len ⊢
        omega⟩
  have follow (p) (reach : F.Reach ref ref.allowed p) (x y) (rx : R x)
      (arc : (x,y) ∈ p.joined.edges) : y ∈ W ∧ F.next p x = some y := by
    rw [joined,Path.edges_append] at arc
    have used : (x,y) ∈ p.edges := by
      rcases List.mem_append.mp arc with k|rest
      · exact List.mem_append_left _ k
      rcases List.mem_cons.mp rest with joining|h
      · obtain ⟨q,hq,free⟩ := rx
        have eq := (fixed q hq).trans (fixed p reach).symm
        have bad : q.H.path.last = q.K.last :=
          free.trans ((congrArg Prod.fst joining).trans eq.symm)
        exact False.elim (q.apart q.K.last (by simp [Path.vertices])
          (q.H.path_subset (by simp [Path.vertices,bad])))
      exact List.mem_append_right _ (List.mem_append_left _ h)
    have assigned := p.next_iff.mpr used
    exact ⟨((F.image p y).mp ⟨x,assigned⟩).1,assigned⟩
  obtain ⟨q,h,b⟩ := degreeBound nd ori (a := a) (by omega) F ref ref.allowed [α,β] joined
    (fun p => p.free_mem) (fun p => (p.blanks p.free_mem).mpr (.inr rfl))
    (fun _ => rfl) window follow
  refine ⟨q,h,?_⟩
  change 2*(select W (E q.H.path.last)).length+3 ≤ W.length+a+2 at b
  omega

/-- The two-path bound furnishes a free end of degree below d.
If K initially had a certificate, every allowed K still has one. -/
theorem impossible (nd : W.Nodup) (ori : Oriented E) (a3 : 3 ≤ a) {d : Nat}
    (size : W.length+a ≤ 2*d) (ref : Pinned E W a α β) (Y : V → Prop)
    (cert : ref.certificate Y) (degree : ∀ q : Pinned E W a α β, q.certificate Y →
      d ≤ (select W (E q.H.path.last)).length) : False := by
  obtain ⟨q,h,b⟩ := twoPathBound nd ori a3 ref
  have ok := (family E W a α β).permitted ref ref.allowed ⟨rfl,.inl rfl⟩ h
  have good : q.certificate Y := by
    rcases ok.2 with same|long
    · unfold certificate
      rw [same]
      exact cert
    exact .inl long
  have lower := degree q good
  omega

end Thomasse.AllDegrees.Pinned
