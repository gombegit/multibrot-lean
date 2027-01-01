/- Uniform physical Proposition 9.5(b) on actual satellite Frames.
All formerly abstract spacing and midpoint bounds now come from the
verified actual Frame and genuine phase charts. -/
module
public import GeneralMultibrot.UnboundedActualProp95b
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.UnboundedActualCenterNetLift GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedCenterIntegerIndex GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualArmHalfplane GeneralMultibrot.UnboundedActualPairPath
open GeneralMultibrot.UnboundedActualFrameUndo GeneralMultibrot.UnboundedActualAdmissiblePull
open GeneralMultibrot.UnboundedActualProp95b
namespace GeneralMultibrot.UnboundedActualFrameProp95b
set_option maxHeartbeats 2500000

theorem actual_frame_prop95b [Deg:CuspDegree] {C:ℝ} (hC:1≤C):
    ∃ B C₂:ℝ,0<B∧1≤C₂∧∀(F:Frame C) (c:ℂ) (hc:IsCenter Deg.d c F.n)
      (G:MarkedPhaseFamily Deg.d F.n c) (T:ℤ→CuspTuple)
      (hS:(F.S:Set ℂ)=centerMarks Deg.d c)
      (hT:∀i,GoodCusp Deg.d F.n c G (idx F.n i) (F.P i) (T i)),
      (∀i,F.w i=orbitPoint Deg.d c 0 (idx F.n i))→(∀i,F.F i=G.H (idx F.n i))→
      (∀i,(T i).η=F.η i∧(T i).y=F.y i∧(T i).τ=F.τ i)→
      ∀(i:ℤ) (K R:ℝ),2≤K→∀ τ:ℕ,B*Real.log (2*K)≤τ→
      ∀{α β θ:ℝ} {r:ℤ} {L L':ℝ→ℂ} {s:ℝ},
        End Deg.d Deg.hd c (F.P i) (T i).A α θ L→
        (Deg.d:ℝ)^τ*α=β+r→
        End Deg.d Deg.hd c (F.P i) (T i).A β ((Deg.d:ℝ)^(τ*F.n)*θ) L'→|β|≤1/2→
        PairLen Deg.d F.n c G (F.P i) (T i).A β L' (s-(τ*F.n:ℕ)) K→
        dd 0 (L' (s-(τ*F.n:ℕ)))≤R→
        PairPath Deg.d F.n c G (F.P i) (T i).A α L s (τ*Real.log Deg.d+(R+Real.log F.k+C₂)):=by
  obtain ⟨D,hD,hSep⟩:=actual_frame_neighbor_spacing (Deg:=Deg) hC
  obtain ⟨M,hM,hMid⟩:=actual_frame_midpoint_distance (Deg:=Deg) hC
  obtain ⟨B,C₂,hB,hC₂,hb⟩:=actual_prop95b_from_spacing Deg.hd D hD
  refine ⟨B,M+C₂,hB,by linarith,?_⟩
  intro F c hc G T hS hT hw hF hTau i K R hK τ hτ α β θ r L L' s hE hAng hE' hβ hLen hDist
  have hh:=hb F.n F.n_two c hc G (hSep F c hc G hS hw hF) (idx F.n i) (idx_lt F.n_pos _) (F.P i) (T i).A
    (frame_cover F G T hS hT i) (hT i).A_cont (hT i).A_maps (hT i).A_eq (hT i).A_zero
    (Real.log F.k+M) (hMid F c G T hT hTau i) K R hK τ hτ hE hAng hE' hβ hLen hDist
  simpa only [add_assoc] using hh

end GeneralMultibrot.UnboundedActualFrameProp95b
