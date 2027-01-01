/- Exact phase-zero pair transport from child to parent along a true
satellite Link. Every external angle is the very same physical ray. -/
module
public import GeneralMultibrot.ActualNonfixedCenterRayData
public import GeneralMultibrot.ActualFrameFromPhysicalLink
public import GeneralMultibrot.SatelliteActualPairRayFollow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualDelayChain GeneralMultibrot.CenterPhaseDynamics
open GeneralMultibrot.UnboundedActualRayPairEnd GeneralMultibrot.UnboundedNonfixedPairs
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.DynamicalRays
open GeneralMultibrot.SatelliteActualPairRayFollow GeneralMultibrot.SatelliteActualPairPathModels
open GeneralMultibrot.SatellitePrescribedAttractingModel
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.FatouComponentCover
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2100000

theorem actual_nonfixed_link_phase_zero {d p k:ℕ}(hd:2≤d){a b:ℂ}(hL:Link d p k a b)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    (G₀:MarkedPhaseFamily d p a)(G₁:MarkedPhaseFamily d (p*k) b)
    {α θ:ℝ}(hPair:Pair d (p*k) hd b G₁ 0 α θ)(hNF:NF d α):
    ∃ α₀∈Ioo (-(1/2):ℝ) (1/2),Pair d p hd a G₀ 0 α₀ θ ∧ NF d α₀ :=by
  obtain ⟨a₀,b₀,ha₀,hb₀,Ap,Ac,Fp,Fc,η,z,hAp,hAc,hFp,hEp,hFc,hEc,hη,hPrim,hAttach,hCl,hz,hzμ⟩:=hL.mark
  have hp':0<p:=hL.ha.periodic.1
  have hk:=hL.hk
  have hpk:0<p*k:=Nat.mul_pos hp' (by omega)
  obtain ⟨hBd,hNon,hRayNon,m,hm,hRayPer,hPhysPer⟩:=actual_nonfixed_pair_ray_data hd hL.hb G₁ (j:=0) hpk hPair hNF
  have hxBd:G₁.H 0 (phaseAngle α)∈frontier (fatouComponent d Ac.center 0):=by simpa [orbitPoint,hAc] using hBd
  have hLray:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Ac.center (phaseAngle θ)) (𝓝[>] (0:ℝ)) (𝓝 (G₁.H 0 (phaseAngle α))) :=by
    rw [hAc]
    exact hPair.lands
  have hNon':(criticalIter d Ac.center)^[p*k] (G₁.H 0 (phaseAngle α))≠G₁.H 0 (phaseAngle α):=by rwa [hAc]
  have hPrim':IsPrimitiveRoot (cycleMultiplier d (Fc 1) z p) k:=by rwa [hzμ]
  obtain ⟨Φ,x,R,v₀,hc,hxC,hRC,hRay,hModel,hΦC,hv,hAcc⟩:=
    actual_satellite_pair_follow hd hk hm ha₀ hb₀ Ap Ac hFp hFc hEp hEc hη hAttach.symm hz hPrim' hzμ.symm E hE
      (norm_phaseAngle θ) hRayPer hRayNon hLray hxBd hNon'
  have hPath:pairPath d Fp Fc η (-1)=a:=by
    have hR:chartRadius d (-1)=0:=chartRadius_end hd (by norm_num)
    simp only [pairPath,show ¬(0:ℝ)≤-1 by norm_num,if_false,hR,ofReal_zero,mul_zero]
    rw [hEp (mem_ball_self one_pos),Ap.ψ_zero,hAp]
  have h:=hRay (-1) (by norm_num)
  rw [hPath] at h
  have hNonP:(criticalIter d a)^[p] (x (-1))≠x (-1):=by
    intro he
    have hh:= (show IsFixedPt ((criticalIter d a)^[p]) (x (-1)) from he).iterate k
    rw [←Function.iterate_mul] at hh
    exact h.2.2.1 hh
  have hBd':x (-1)∈frontier (fatouComponent d a (orbitPoint d a 0 0)):=by simpa [orbitPoint] using h.1
  obtain ⟨α₀,hα₀,_,hpair,hnf⟩:=actual_boundary_nonfixed_pair hd hm hL.ha G₀ hp' hBd' h.2.1 hNonP (θ:=θ) h.2.2.2.2.1
  exact ⟨α₀,hα₀,hpair,hnf⟩

end GeneralMultibrot.ActualMotionQuasisymmetry
