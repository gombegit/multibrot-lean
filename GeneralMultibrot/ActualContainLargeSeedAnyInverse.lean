/- Same selected center rays, arbitrary genuine normalized buffered
inverse. The physical return lift is unique on the shared marked
disk, so no dependence on the selected moving-family inverse remains. -/
module
public import GeneralMultibrot.ActualContainLargeSeed
public import GeneralMultibrot.UnboundedActualBufferedInverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualCenterFrame GeneralMultibrot.UnboundedActualCenterCuspFamily
open GeneralMultibrot.UnboundedActualCenterWind GeneralMultibrot.UnboundedCenterIntegerIndex
open GeneralMultibrot.UnboundedActualFrameUndo GeneralMultibrot.UnboundedActualFrameReturnPhysical
open GeneralMultibrot.UnboundedActualBasedCaptureDomain GeneralMultibrot.UnboundedMovingActualConf
open GeneralMultibrot.UnboundedActualRayCapture GeneralMultibrot.UnboundedActualMotionBoundaryProfile
open GeneralMultibrot.ActualMovingDepthFamily GeneralMultibrot.UnboundedActualRayPairEnd
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualBufferedInverse GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualContainCenterCaptureSeed
set_option maxHeartbeats 1000000
variable [Deg:CuspDegree]

/-- True same-phase center capture for ANY supplied actual moving
inverse lift in a more buffered disk, not just the chosen Frame lift. -/
theorem actual_center_large_seed_any_inverse {C:ℝ}{Q p:ℕ}{c:ℂ}(P:ActualNFProfile C Q p c)
    {a b L C₁₇:ℝ}{V:Bool → ℝ → ℂ}(S:CenterRaySeed P a b L C₁₇ V)
    {I:ℂ → ℂ}{a₀ q u:ℝ}(D:DiskAt Deg.d P.F.n P.F.k c (P.G.H 1 1) (P.F.P 1) I a₀ q)
    (ha₀:0≤a₀)(hq0:0≤q)(hq1:q<1)(hu₀:a₀≤u)(hu1:1≤u)(huk:u < (P.F.k:ℝ)/2)
    {j:ℕ}(hj:(P.F.n:ℝ)*(2*L^2+C₁₇*Real.sqrt L+C₁₇*u)≤(j*P.F.n:ℕ)):
    Captures (criticalIter Deg.d c)^[P.F.n] P.F.n (P.G.H 1 1)
      (fun σ t=>dynamicalDepthPoint Deg.d Deg.hd c (pairAngle a b σ) t)
      (P.F.P 1 '' Dk P.F.k u) j (gOf P.F.k (P.F.P 1) I a₀):=by
  have hk:0<P.F.k:=by have :=P.F.two_le;omega
  have hkR:0<(P.F.k:ℝ):=P.F.k_pos
  have huK:u < (P.F.k:ℝ):=by linarith
  have haK:a₀ < (P.F.k:ℝ):=hu₀.trans_lt huK
  have h0:(0:ℂ)∈Dk P.F.k a₀:=mem_ball_self (sub_pos.2 ((div_lt_one hkR).2 haK))
  have hSub:Dk P.F.k a₀⊆ball (0:ℂ) 1:=DiskAt.sub1 ha₀ le_rfl
  have hCover:=frame_cover P.F P.G P.T P.hS P.hT 1
  have hAvoid:∀v∈Dk P.F.k a₀,P.F.P 1 v∉criticalValueSet Deg.d c P.F.n:=by
    intro v hv
    exact not_mem_criticalValueSet_iff.2 (fun l hl hn=>D.avoid v hv l (by omega) hn)
  have hEq:EqOn I (P.F.I 1 P.F.n) (Dk P.F.k a₀):=
    actual_buffered_inverse_unique (by have:=Deg.hd;omega) c hCover (convex_ball _ _).isPreconnected
      D.inv.diff.continuousOn ((P.F.I_diff 1 P.F.n).continuousOn.mono hSub)
      D.inv.maps ((P.F.I_maps 1 P.F.n).mono_left hSub) D.inv.eq
      (fun v hv=>actual_frame_full_return P.F P.G P.T P.hT P.hTau 1 v (hSub hv)) hAvoid h0
      (D.inv.zero.trans (P.F.I_zero 1 P.F.n).symm)
  have hRad:∀σ t,t∈Icc ((j*P.F.n:ℕ):ℝ) ((j+2)*P.F.n:ℕ) → V σ t∈Dk P.F.k u:=by
    intro σ t ht
    exact mem_ball_zero_iff.2 ((S.radial σ t).2.1 u hu1 huk (hj.trans ht.1))
  refine D.capture_seed hk hq0 hq1 ha₀ hu₀ huK (fun σ t _=>(S.ends σ).lift t |>.2) hRad ?_
  intro σ t ht
  have ht':t∈Icc ((j*P.F.n:ℕ):ℝ) ((j+2)*P.F.n:ℕ):=⟨ht.1,ht.2.trans (by exact_mod_cast Nat.mul_le_mul_right P.F.n (by omega:j+1≤j+2))⟩
  rw [hEq (DiskAt.sub hu₀ (hRad σ t ht'))]
  simpa using (S.shift σ 1 t).symm

end GeneralMultibrot.ActualContainCenterCaptureSeed
