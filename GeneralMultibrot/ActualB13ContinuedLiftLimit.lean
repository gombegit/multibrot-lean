/- The lift of a continued physical access landing at an interior
point of the actual universal-cover domain has a genuine interior
disk limit. This never assumes extension at an ideal boundary.
Reconstructed extension; fresh verification required. -/
module
public import GeneralMultibrot.UnboundedMotionLiftCompare
public import GeneralMultibrot.CanonicalIdealA
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.CanonicalIdeal
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1350000

theorem actual_continued_disk_lift_limit {Y:Set ℂ}{p:ℂ→ℂ}
    (hp:Univ Y p)(hY:IsOpen Y){a:ℝ}(ha:0 < a){κ g:ℝ→ℂ}
    (hκc:ContinuousOn κ (Ico 0 a))(hκm:MapsTo κ (Ico 0 a) Y)
    (hgc:ContinuousOn g (Ioo 0 a))(hgm:MapsTo g (Ioo 0 a) (ball 0 1))
    (hEq:∀t∈Ioo 0 a,p (g t)=κ t):
    ∃v∈ball (0:ℂ) 1,p v=κ 0∧Tendsto g (𝓝[>]0) (𝓝 v):=by
  have ht:a/2∈Ioo (0:ℝ) a:=⟨half_pos ha,half_lt_self ha⟩
  have hSub:Ioo (0:ℝ) a⊆Ico 0 a:=Ioo_subset_Ico_self
  obtain ⟨G,hGc,hGm,hGP,hG0⟩:=actual_lift_convex hp hY (convex_Ico 0 a)
    hκc hκm (hSub ht) (hgm ht) (hEq _ ht)
  have hMatch:∀t∈Ioo 0 a,g t=G t:=local_lift_eq isPreconnected_Ioo
    hgc (hGc.mono hSub) (fun t ht=>hp.inj_near (mem_ball_zero_iff.1 (hgm ht)))
      (fun t ht=>by rw[hEq _ ht,hGP _ (hSub ht)]) ht hG0.symm
  have h0:(0:ℝ)∈Ico 0 a:=⟨le_rfl,ha⟩
  have hLim:Tendsto G (𝓝[>]0) (𝓝 (G 0)):=by
    have H:ContinuousWithinAt G (Ioo (0:ℝ) a) 0:=(hGc 0 h0).mono hSub
    rw[ContinuousWithinAt,nhdsWithin_Ioo_eq_nhdsGT ha] at H
    exact H
  have hEv:∀ᶠ t in 𝓝[>] (0:ℝ), t∈Ioo 0 a:=Ioo_mem_nhdsGT ha
  exact ⟨G 0,hGm h0,hGP _ h0,hLim.congr' (hEv.mono fun t ht=>(hMatch t ht).symm)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
