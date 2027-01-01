/- The genuine outer half-funnel's anchor relative height from
the actual exterior disk and a uniform omitted center disk. The
normalization origin is the true critical value, contained in an
inner child and excluded from the outer half-funnel. -/
module
public import GeneralMultibrot.ActualInnerFunnelAnchorHeight
public import GeneralMultibrot.CanonicalPhysicalEnds
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.BoundedLocalBranches (holomorphic_log)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_outer_funnel_anchor_height {Y:Set ℂ}(hYD:Y⊆ball (0:ℂ) 1)
    {P:ℂ→ℂ}{h:ℝ}(A:AF Y (outerF (ball (0:ℂ) 1)) P h)
    {ε r:ℝ}(hε:0<ε)(hε1:ε<1)(hr:0<r)(hr1:r<1)
    (hOmit:∀z∈S (h/2),ε≤‖P z‖):
    ∀z∈S (h/2),‖P z‖≤r→(-Real.log r)*h/(4*(-Real.log ε))≤z.im:=by
  let C:ℝ:=-Real.log ε
  have hC:0<C:=neg_pos.2 (Real.log_neg hε hε1)
  have hh:=A.h_pos
  have hSub:S (h/2)⊆S h:=CanonicalIdeal.half_sub hh
  have hP:DifferentiableOn ℂ P (S (h/2)):=A.diff.mono hSub
  have hPn:∀z∈S (h/2),P z≠0:=fun z hz=>norm_pos_iff.1 (hε.trans_le (hOmit z hz))
  obtain ⟨l,ld,le⟩:=holomorphic_log (isOpen_S (h/2))
    ((convex_S (h/2)).isSimplyConnected ⟨((h/4:ℝ):ℂ)*I,by simp [S,hh];linarith⟩)
    hP hPn
  let f:ℂ→ℂ:=fun z=>-I*l z
  have hfd:DifferentiableOn ℂ f (S (h/2)):=ld.const_mul _
  have hIm:∀z∈S (h/2),(f z).im= -Real.log ‖P z‖:=by
    intro z hz
    have He:=congrArg norm (le _ hz)
    rw [norm_exp] at He
    rw [←He,Real.log_exp]
    simp [f,mul_im]
  have hPos:∀z∈S (h/2),0<(f z).im:=by
    intro z hz
    rw [hIm _ hz]
    exact neg_pos.2 (Real.log_neg (hε.trans_le (hOmit z hz))
      (mem_ball_zero_iff.1 (hYD (A.maps (hSub hz)))))
  have hBound:∀z∈S (h/2),(f z).im≤C:=by
    intro z hz
    rw [hIm _ hz]
    exact neg_le_neg (Real.log_le_log hε (hOmit z hz))
  have hLow:∀η>0,∃δ>0,∀z∈S (h/2),z.im<δ→(f z).im<η:=by
    intro η hη
    let K:=closedBall (0:ℂ) (Real.exp (-η))
    have hK:K⊆ball (0:ℂ) 1:=closedBall_subset_ball (Real.exp_lt_one_iff.2 (neg_neg_of_pos hη))
    have hO:Kᶜ∈outerF (ball (0:ℂ) 1):=⟨K,hK,isCompact_closedBall _ _,subset_rfl⟩
    obtain ⟨δ,hδ,H⟩:=A.low Kᶜ hO
    refine ⟨δ,hδ,fun z hz hzδ=>?_⟩
    have hzK:P z∉K:=H _ (hSub hz) hzδ
    have hzN:Real.exp (-η)<‖P z‖:=not_le.1 (fun H=>hzK (mem_closedBall_zero_iff.2 H))
    have Hlog:=Real.log_lt_log (Real.exp_pos _) hzN
    rw [Real.log_exp] at Hlog
    rw [hIm _ hz]
    linarith
  intro z hz hzr
  have hU:-Real.log r≤(f z).im:=by
    rw [hIm _ hz]
    exact neg_le_neg (Real.log_le_log (hε.trans_le (hOmit z hz)) hzr)
  exact actual_half_funnel_harmonic_anchor_height hh hC (neg_pos.2 (Real.log_neg hr hr1))
    hfd hPos hBound hLow hz hU

end GeneralMultibrot.ActualNormalizedFilledEnd
