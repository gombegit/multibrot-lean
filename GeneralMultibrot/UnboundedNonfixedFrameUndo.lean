/- Proposition 9.5(a) on the genuine satellite center Frame:
periodicity, partial images and no-loss critical-value transport.
The only remaining analytic input to part_a is the all-phase
shortening conclusion of §9.4, stated as a separate premise. -/
module
public import GeneralMultibrot.UnboundedActualPairPath
public import GeneralMultibrot.UnboundedNonfixedPairs
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedActualPeriodicAngle
open GeneralMultibrot.UnboundedActualPairPartialReturn GeneralMultibrot.UnboundedActualPairUndo
open GeneralMultibrot.UnboundedActualPartialArmShift
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.UnboundedActualArmHalfplane GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedCenterGeometry.Data (per_congr)
open GeneralMultibrot.UnboundedFiniteOrbitArea (DynamicsDegree)
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.UnboundedActualSideAngleApprox
open GeneralMultibrot.UnboundedActualFrameUndo GeneralMultibrot.UnboundedNonfixedPairs
namespace GeneralMultibrot.UnboundedNonfixedFrameUndo
set_option maxHeartbeats 2500000

section physical
variable [Deg:CuspDegree]
variable {C:ℝ} (F:Frame C) {c:ℂ} (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
variable (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
variable (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))
include hS hT

theorem actual_nonfixed_frame_undo_with_mid (hc:IsCenter Deg.d c F.n)
    {M:ℝ} (hM:0<M) (hMid:∀i,dd 0 ((T i).A (Real.log 2))≤Real.log F.k+M):
    ∀(i:ℤ) (m:ℕ),m<F.n→
      ∀{α θ:ℝ} {L:ℝ→ℂ},α∈Ioo (-(1/2):ℝ) (1/2)→Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→NF Deg.d α→
      End Deg.d Deg.hd c (F.P i) (T i).A α θ L→
      ∃β∈Ioo (-(1/2):ℝ) (1/2),∃L':ℝ→ℂ,
        Pair Deg.d F.n Deg.hd c G (idx F.n (i+m)) β ((Deg.d:ℝ)^m*θ)∧NF Deg.d β∧
        End Deg.d Deg.hd c (F.P (i+m)) (T (i+m)).A β ((Deg.d:ℝ)^m*θ) L'∧
        ∀s:ℝ,dd 0 (L (s+m))≤dd 0 (L' s)+(2+2*M+(2*π/Real.log 2)*(Deg.d:ℝ))*Real.log (2*F.k)∧
          (idx F.n i=1→dd 0 (L (s+m))≤dd 0 (L' s)):=by
  letI:DynamicsDegree:=⟨Deg.d,Deg.hd⟩
  intro i m hm α θ L hα hPair hNF hEnd
  have hj:=idx_lt F.n_pos i
  have hIdx:=idx_add_nat F.n_pos i m
  obtain ⟨β,hβ,r,hr,hPair'⟩:=actual_partial_pair_image_centered Deg.hd hc G hj hm.le hPair hα
  rw [←hIdx] at hPair'
  have hQ:=frame_cover F G T hS hT (i+m)
  obtain ⟨L',hL'⟩:=actual_pair_end Deg.hd hc G hQ (hT (i+m)).A_maps (hT (i+m)).A_eq hPair'.lands
  have hNF':NF Deg.d β:=nf_of_partial_image hPair.periodic hNF hr
  refine ⟨β,hβ,L',hPair',hNF',hL',?_⟩
  have hHolo:=actual_based_arm_hol G (idx_lt F.n_pos (i+m)).le hQ (hT (i+m)).A_cont (hT (i+m)).A_maps (hT (i+m)).A_eq
  have hBe:∀y∈H,F.P (i+m) ((T (i+m)).A y)=G.H ((idx F.n i+m)%F.n) (exp (-y)):=by rw [←hIdx];exact (hT (i+m)).A_eq
  have hU:=actual_partial_pair_undo Deg.hd hc G hj hm.le (frame_cover F G T hS hT i) hQ
    (hT i).A_cont (hT i).A_maps (hT i).A_eq (hT i).A_zero
    (hT (i+m)).A_cont (hT (i+m)).A_maps hBe (hT (i+m)).A_zero
    hα hβ r hr hEnd hL' (hMid (i+m))
    (dd_arm_horizontal hHolo (hT (i+m)).A_maps)
  intro s
  obtain ⟨h1,h2⟩:=hU s
  refine ⟨h1.trans ?_,fun hi=>h2 (critical_value_partial_exponent F G T hS hT hi hm)⟩
  have hk:(2:ℝ)≤F.k:=by exact_mod_cast F.two_le
  have hl1:Real.log F.k≤Real.log (2*F.k):=Real.log_le_log (by linarith) (by linarith)
  have hl2:1≤Real.log (2*F.k):=by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  nlinarith [mul_nonneg (show 0≤2*M+(2*π/Real.log 2)*(Deg.d:ℝ) by positivity) (show 0≤Real.log (2*F.k)-1 by linarith)]

end physical

/-- Uniform in **every** actual center Frame of fixed degree and C. -/
theorem actual_nonfixed_frame_undo [Deg:CuspDegree] {C:ℝ} (hC:1≤C):
    ∃ B:ℝ,0<B∧∀ (F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
    (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
    (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
    (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)),
    (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
    ∀(i:ℤ) (m:ℕ),m<F.n→
      ∀{α θ:ℝ} {L:ℝ→ℂ},α∈Ioo (-(1/2):ℝ) (1/2)→Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→NF Deg.d α→
      End Deg.d Deg.hd c (F.P i) (T i).A α θ L→
      ∃β∈Ioo (-(1/2):ℝ) (1/2),∃L':ℝ→ℂ,
        Pair Deg.d F.n Deg.hd c G (idx F.n (i+m)) β ((Deg.d:ℝ)^m*θ)∧NF Deg.d β∧
        End Deg.d Deg.hd c (F.P (i+m)) (T (i+m)).A β ((Deg.d:ℝ)^m*θ) L'∧
        ∀s:ℝ,dd 0 (L (s+m))≤dd 0 (L' s)+B*Real.log (2*F.k)∧
          (idx F.n i=1→dd 0 (L (s+m))≤dd 0 (L' s)):=by
  obtain ⟨M,hM,hMid⟩:=actual_frame_midpoint_distance (Deg:=Deg) hC
  refine ⟨2+2*M+(2*π/Real.log 2)*(Deg.d:ℝ),by positivity,?_⟩
  intro F c hc G T hS hT hTau
  exact actual_nonfixed_frame_undo_with_mid F G T hS hT hc hM (hMid F c G T hT hTau)


end GeneralMultibrot.UnboundedNonfixedFrameUndo
