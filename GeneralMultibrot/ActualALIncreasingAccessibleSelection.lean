/- Coherent actual accessible mark selection in the true
INCREASING ordinary coordinate list used by the AL intrinsic
classes. Physical endpoint landings avoid every finite marked
cusp set. Same selected mark through every translated side. -/
module
public import GeneralMultibrot.CanonicalAccessibleSafeSelection
public import GeneralMultibrot.CanonicalActualFiniteRayMarks
public import GeneralMultibrot.CanonicalActualSortedDeckIndex

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualSortedDeckIndex
noncomputable section
namespace GeneralMultibrot.ActualALIncreasingAccessibleSelection
set_option maxHeartbeats 1500000

theorem actual_AL_increasing_accessible_safe_selection {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(hY:IsBounded Y)
    (m:ι→ℕ)(r:ι→ℕ→ℝ)(hr:∀(i:ι)(j:ℕ),j<m i → r i j<r i (j+1))(hm:∀i,r i (m i)=r i 0+1)
    {Bad:ι→Set ℂ}(hBad:∀i,(Bad i).Finite):
    ∃Q:OrdinarySidePick (actualIncreasingSidePartition m r hr hm),∀i s,∃z∉Bad i,
      Tendsto (fun t:ℝ=>P i ((Q.pick i s:ℂ)+t*I)) (𝓝[>] 0) (𝓝 z):=by
  have hChoose(i:ι)(s:Fin (m i)):∃x∈Ioo (r i s) (r i (s.val+1)),∃z∉Bad i,
      Tendsto (fun t:ℝ=>P i ((x:ℂ)+t*I)) (𝓝[>] 0) (𝓝 z):=by
    have hLo:r i 0≤r i s:=by
      by_cases he:s.val=0
      · simp[he]
      · exact (actual_sorted_mark_strict (r i) (hr i) s.isLt.le (Nat.pos_of_ne_zero he)).le
    have hHi:r i (s.val+1)≤r i (m i):=by
      rcases (Nat.succ_le_of_lt s.isLt).eq_or_lt with he|he
      · rw[show s.val+1=m i from he]
      · exact (actual_sorted_mark_strict (r i) (hr i) le_rfl he).le
    rw[hm i] at hHi
    exact actual_accessible_avoid_physical_points (H.af i) hY (hr i s s.isLt) (by linarith) (hBad i)
  choose x hx z hz hLand using hChoose
  let S₀:=actualIncreasingSidePartition m r hr hm
  let Q:OrdinarySidePick S₀:=
    ⟨x,hx,fun i s t n p he=>by
      change Fin (m i) at s t
      have hLo: r i s+(n:ℝ)=r i t+(p:ℝ):=(S₀.overlap i s t n p he).1
      obtain ⟨hst,hnp⟩:=actual_sorted_mark_and_turn_unique (r i) (hr i) (hm i) hLo
      subst t
      rw[hnp]⟩
  exact ⟨Q,fun i s=>⟨z i s,hz i s,hLand i s⟩⟩

end GeneralMultibrot.ActualALIncreasingAccessibleSelection
