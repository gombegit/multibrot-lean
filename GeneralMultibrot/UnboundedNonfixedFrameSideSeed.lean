/- Actual Section 11.2a physical center-frame theorem. A bound on
the radial hyperbolic distance of genuine periodic pairs implies
the full SideSeed for preperiodic rays. All topology, phase and
deck choices are discharged in the imports. -/
module
public import GeneralMultibrot.UnboundedActualSideSeedFromPeriodic
public import GeneralMultibrot.UnboundedActualFrameNearArm
public import GeneralMultibrot.UnboundedNonfixedSideSeed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedActualFrameNearArm GeneralMultibrot.UnboundedActualSideSeedFromPeriodic
open GeneralMultibrot.UnboundedActualCapSideSeed GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.ActualMovingDepthFamily
open GeneralMultibrot.UnboundedNonfixedSideSeed GeneralMultibrot.UnboundedNonfixedPairs
namespace GeneralMultibrot.UnboundedNonfixedFrameSideSeed
set_option maxHeartbeats 2000000
variable [Deg:CuspDegree]

theorem actual_nonfixed_frame_side_seed_from_radial_bound {C:ℝ} (hC:1≤C):
    ∃ B:ℝ,1≤B∧∀ F:Frame C,∀ c:ℂ,∀ hc:IsCenter Deg.d c F.n,
      (F.S:Set ℂ)=centerMarks Deg.d c→
      (∀ i,F.P i 0∈phaseContacts Deg.d c F.n (idx F.n i))→
      ∀ (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple),
      (∀ i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i))→
      (∀ i,(T i).η=F.η i ∧ (T i).y=F.y i ∧ (T i).τ=F.τ i)→
      ∀ (i:ℤ) (a b τ X:ℝ),0≤X→a<b→b<a+1→
      a∈landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1)→
      b∈landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1)→
      (∀ θ∈Ioo a b,θ∉landingAngles Deg.d Deg.hd c (G.H (idx F.n i) 1))→
      orbitPoint Deg.d c 0 (idx F.n i)∈connectedComponentIn
        (actualClosedRay Deg.hd c a (G.H (idx F.n i) 1)∪actualClosedRay Deg.hd c b (G.H (idx F.n i) 1))ᶜ
        (physicalStrip Deg.hd c (1,(a+b)/2))→
      (∀ α∈Ioo (-(1/2):ℝ) (1/2),∀ θ,Pair Deg.d F.n Deg.hd c G (idx F.n i) α θ→NF Deg.d α→
        ∀ L:ℝ→ℂ,End Deg.d Deg.hd c (F.P i) (T i).A α θ L→∀ s:ℝ,τ≤s→dd 0 (L s)≤Real.log F.k+X)→
      SideSeed Deg.d F.n Deg.hd c G (idx F.n i) (F.P i) (T i).A a b τ (X+B):=by
  obtain ⟨A,B,hA,hB,hNear⟩:=actual_frame_pair_sector_near hC
  refine ⟨B,hB,?_⟩
  intro F c hc hS hCon G T hT hTau i a b τ X hX hab hb1 ha hb hNo hZ hBound
  have hQ:Univ (centerMarks Deg.d c)ᶜ (F.P i):=by rw [←hS];exact F.P_univ i
  apply actual_side_seed_of_nonfixed_periodic Deg.hd hc G (idx_lt F.n_pos i) hQ
    (hT i).A_cont (hT i).A_maps (hT i).A_eq hab hb1 ha hb hNo hZ
  intro α hα θ hPair hNF L hL s hs
  have hNe:exp (-(angleLog α))≠1:=by rw [exp_angleLog];exact hPair.nonzero
  exact (hNear F c hc hCon G T hT hTau i (angleLog α) (angleLog_re _) hNe θ L hL.cont hL.lim hL.lift s).2
    X hX (hBound α hα θ hPair hNF L hL s hs)

end GeneralMultibrot.UnboundedNonfixedFrameSideSeed
