/- Complete actual B--E physical center-to-center passage, at a
nonfixed periodic ray. The only input path is the true parent-center
path; output is a true child-center path at the identical external ray
phase and height, with uniform polynomial loss. -/
module
public import GeneralMultibrot.ActualCrossRootRayTransfer
public import GeneralMultibrot.ActualStagePassageCost
public import GeneralMultibrot.SatelliteAlignedNegativeStageC
public import GeneralMultibrot.SatelliteAlignedPositiveStageE
public import GeneralMultibrot.ActualHyperbolicStageBFixed
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real unitInterval
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteStageCMarkControls GeneralMultibrot.SatelliteMovingNormalizedReturn
open GeneralMultibrot.SatelliteActualPairPathModels GeneralMultibrot.SatellitePrescribedAttractingModel
open GeneralMultibrot.SatelliteAlignedNegativeStageC GeneralMultibrot.SatelliteAlignedPositiveStageE
open GeneralMultibrot.SatelliteStageEndpointAlignment
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualLogRayDepth
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualMotionQuasisymmetry.RootArmMix
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 4800000

theorem actual_center_satellite_passage {d:ℕ}(hd:2≤d):
    ∃ C:ℝ,1≤C∧∃ e:ℕ,∀ {n k m:ℕ},2≤k→0<m→
    ∀ {cp cc:ℂ},cp∈attractingPeriodLocus d n→cc∈attractingPeriodLocus d (n*k)→
    ∀ (Ap:HyperbolicMultiplierChart d n cp)(Ac:HyperbolicMultiplierChart d (n*k) cc)
      (Fp Fc:ℂ→ℂ),ContinuousOn Fp (closedBall 0 1)→ContinuousOn Fc (closedBall 0 1)→
      EqOn Fp Ap.ψ (ball 0 1)→EqOn Fc Ac.ψ (ball 0 1)→
      ∀ η b:ℂ,‖η‖=1→Fp η=Fc 1→ExactPeriodicPoint d (Fc 1) b n→
      IsPrimitiveRoot (cycleMultiplier d (Fc 1) b n) k→η^(d-1)=cycleMultiplier d (Fc 1) b n→
      ∀ E:ExteriorData d,(∀c,E.chart c=parameterPhi d hd c)→
      ∃ B:ClosedBasinDisc (fatouComponent d Ap.center 0) 0,
      ∀ uRay xc:ℂ,‖uRay‖=1→uRay^(d^m)=uRay→uRay^(d^(n*k))≠uRay→
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Ac.center uRay) (𝓝[>] (0:ℝ)) (𝓝 xc)→
      xc∈frontier (fatouComponent d Ac.center 0)→(criticalIter d Ac.center)^[n*k] xc≠xc→
      ∀ J:ℕ,2≤J→k≤J→∀ h:ℝ,0<h→
        (d:ℝ)^(-((J*n:ℕ):ℝ))*(d:ℝ)^(k*n)<h→
        (d:ℝ)^(-((J*(n*k):ℕ):ℝ))*(d:ℝ)^(k*n)<h→
      ∀ (u₀:ℂ)(hu₀:‖u₀‖=1)(y₀:ℂ)(R₀:Path (B.Ψ u₀) y₀),
        (∀ t:unitInterval,0<t→R₀ t=logRay d hd Ap.center (actualRayLog uRay (h*t)))→
        (∀t,R₀ t∉cycleMarkSet d Ap.center 0 n)→
      ∀ℓ:ℝ,0≤ℓ→Short (cycleMarkSet d Ap.center 0 n)ᶜ (ed (cycleMarkSet d Ap.center 0 n))
          ((B.jordan.rad (q:=1/2) (by norm_num) (by norm_num) hu₀).trans R₀) ℓ→
      ∃ G:BasinRayFrame,G.z=0∧G.U=fatouComponent d Ac.center 0∧G.E=criticalPrefixSet d Ac.center (n*k)∧
        (∀ t:unitInterval,0<t→G.R t=logRay d hd Ac.center (actualRayLog uRay (h*t)))∧
        Short G.Eᶜ (ed G.E) G.path (C*(J:ℝ)^e*(1+ℓ)):=by
  obtain ⟨CB,hCB,eB,hStageB⟩:=actual_hyperbolic_stage_B_fixed
  obtain ⟨CD,hCD,eD,hStageD⟩:=actual_cross_root_ray_transfer hd
  obtain ⟨CE,hCE,hStageE⟩:=actual_positive_stage_E_aligned hd
  let δ:=δd d
  let CC:=8192+32768*(7*π+21-2*Real.log δ)/δ+32
  have hδ:0<δ:=by dsimp [δ,δd];positivity
  have hδ1:δ≤1:=by dsimp [δ,δd];apply (div_le_one (by positivity)).2;linarith [show 0≤(d:ℝ) by positivity]
  have hCC:1≤CC:=by
    have hl:Real.log δ≤0:=Real.log_nonpos hδ.le hδ1
    have hpos:0≤32768*(7*π+21-2*Real.log δ)/δ:=by
      exact div_nonneg (mul_nonneg (by norm_num) (by linarith [Real.pi_pos])) hδ.le
    dsimp [CC];linarith
  obtain ⟨C,hC,hCost⟩:=actual_passage_cost_bound hd (show 1≤CB by linarith) hCC hCD hCE eB eD
  refine ⟨C,hC,4*eB+8+eD,?_⟩
  intro n k m hk hm cp cc hcp hcc Ap Ac Fp Fc hFp hFc hEp hEc η b hη hAttach hb hPrim hξη E hE
  obtain ⟨Z,M,B,hZa,hZ0,hPer,hB⟩:=hStageB hd Ap
  refine ⟨B,?_⟩
  intro uRay xc huRay huP huN hCR hCBd hCN J hJ hkJ h hh hζ hζ' u₀ hu₀ y₀ R₀ hR₀ hAvoid₀ ℓ hℓ hStart
  let Q:=negativeWidth d k
  let r:=chartRadius d Q
  let c:=pairPath d Fp Fc η
  let ξ:=cycleMultiplier d (Fc 1) b n
  let ζ:unitInterval→ℂ:=fun t=>actualRayLog uRay (h*t)
  obtain ⟨hQ,hQ3,hQs⟩:=negativeWidth_props hd hk
  have hQ1:Q<1:=by linarith
  have hr:=actual_width_half hd hQ hQ3
  have hr0:0≤r:=by linarith [hr.1]
  have hμ:((r:ℂ)*η)∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_mul,hη,mul_one,norm_real,Real.norm_of_nonneg hr0];exact hr.2
  have hrEven:chartRadius d (-Q)=r:=by simp [r,chartRadius,widthParam]
  have hcn:c (-Q)=Ap.ψ ((r:ℂ)*η):=by
    rw [show c (-Q)=Fp (η*(chartRadius d (-Q):ℂ)) by simp [c,pairPath,show ¬0≤-Q by linarith],hrEven,mul_comm,hEp hμ]
  have hrp:=actual_width_half hd (q:=1/3) (by norm_num) (by norm_num)
  have hμp:(chartRadius d (1/3):ℂ)∈ball (0:ℂ) 1:=by rw [mem_ball_zero_iff,norm_real,Real.norm_of_nonneg (by linarith [hrp.1])];exact hrp.2
  have hcp':c (1/3)=Ac.ψ (chartRadius d (1/3):ℂ):=by rw [show c (1/3)=Fc (chartRadius d (1/3):ℂ) by simp [c,pairPath],hEc hμp]
  obtain ⟨Φ,Ψ,x,u,R,e,F,G,hChart,hFn,hGp,hR,hRC,hF,hG,hSame,hFprop,hGprop,hθn,hθnB,hθp,hθpB,hFE,hGE⟩:=
    actual_satellite_root_arms hd hk hm hcp hcc Ap Ac hFp hFc hEp hEc hη hAttach hb hPrim hξη E hE
      huRay huP huN hCR hCBd hCN hh
  let L₁:=CB*(1/(1-r))^eB*(1+ℓ)
  let L₂:=CC/Q^4*(1+L₁)
  let L₃:=CD*(J:ℝ)^eD*(1+L₂)
  have hL₁:0≤L₁:=by
    have h0:0<1-r:=by linarith [hr.2]
    dsimp [L₁]
    exact mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (div_nonneg zero_le_one h0.le) _)) (by linarith)
  have hL₂:0≤L₂:=by dsimp [L₂];positivity
  have hL₃:0≤L₃:=by dsimp [L₃];positivity
  have hζpos(t:unitInterval)(ht:0<t):0<(ζ t).re:=by
    change 0<(actualRayLog uRay (h*t)).re
    rw [actualRayLog_re]
    exact mul_pos hh ht
  obtain ⟨G₁,hG₁z,hG₁U,hG₁E,hG₁R,hG₁short⟩:=hB u₀ hu₀ y₀ R₀ ζ (fun t ht=>⟨hζpos _ ht,hR₀ t ht⟩)
    hAvoid₀ η hη r hr0 hr.2 ℓ hℓ hStart
  have hsN:-Q∈Icc (-Q) (1/3):=⟨le_rfl,by linarith⟩
  have hsP:(1/3:ℝ)∈Icc (-Q) (1/3):=⟨by linarith,le_rfl⟩
  obtain ⟨hJn,hEqn,hun,hxn⟩:=hChart (-Q) hsN (by linarith)
  obtain ⟨hJp,hEqp,hup,hxp⟩:=hChart (1/3) hsP (by norm_num)
  have heN:widthParam (-Q)=radius Q:=by rw [widthParam,abs_neg,abs_of_pos hQ]
  have heP:widthParam (1/3)=radius (1/3):=by simp [widthParam,abs_of_pos (by norm_num:0<(1/3:ℝ))]
  rw [heN] at hEqn
  rw [heP] at hEqp
  obtain ⟨hΦn,hIn,hRetn⟩:=hFn
  obtain ⟨hΦp,hIp,hRetp⟩:=hGp
  change Conf (Φ (-Q)) (fatouComponent d (c (-Q)) 0) at hΦn
  change ∀ z∈Hp,(criticalIter d (c (-Q)))^[n] (Φ (-Q) z)=Φ (-Q) (normalizedReturn d ξ (radius Q) z) at hRetn
  change Conf (Φ (1/3)) (fatouComponent d (c (1/3)) 0) at hΦp
  change ∀ z∈Hp,(criticalIter d (c (1/3)))^[n*k] (Φ (1/3) z)=Φ (1/3) (normalizedReturn d 1 (radius (1/3)) z) at hRetp
  rw [hcn] at hΦn hRetn
  rw [hcp'] at hΦp hRetp
  have hnS:-Q∈Icc (-1:ℝ) 1:=⟨by linarith,by linarith⟩
  have hpS:(1/3:ℝ)∈Icc (-1:ℝ) 1:=by norm_num
  let Rn:Path (Ψ (-Q) (u (-Q))) (R (-Q) 1):=
    ⟨⟨fun t=>R (-Q) t,hRC.comp_continuous (f:=fun t:unitInterval=>(-Q,(t:ℝ))) (by fun_prop) (fun t=>⟨hnS,t.2⟩)⟩,
      (hR (-Q) hnS).2.1.trans hxn,rfl⟩
  let Rp:Path (Ψ (1/3) (u (1/3))) (R (1/3) 1):=
    ⟨⟨fun t=>R (1/3) t,hRC.comp_continuous (f:=fun t:unitInterval=>(1/3,(t:ℝ))) (by fun_prop) (fun t=>⟨hpS,t.2⟩)⟩,
      (hR (1/3) hpS).2.1.trans hxp,rfl⟩
  have hRn(t:unitInterval)(ht:0<t):Rn t=logRay d hd (Ap.ψ ((r:ℂ)*η)) (ζ t):=by
    change R (-Q) t=_
    rw [(hR (-Q) hnS).2.2 _ ht,actual_rayPt_logRay hd huRay]
    change logRay d hd (c (-Q)) (ζ t)=logRay d hd (Ap.ψ ((r:ℂ)*η)) (ζ t)
    rw [hcn]
  have hRp(t:unitInterval)(ht:0<t):Rp t=logRay d hd (Ac.ψ (chartRadius d (1/3):ℂ)) (ζ t):=by
    change R (1/3) t=_
    rw [(hR (1/3) hpS).2.2 _ ht,actual_rayPt_logRay hd huRay]
    change logRay d hd (c (1/3)) (ζ t)=logRay d hd (Ac.ψ (chartRadius d (1/3):ℂ)) (ζ t)
    rw [hcp']
  have hMcn:Ap.ψ ((r:ℂ)*η)∈multibrotSet d:=attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ (Ap.ψ_maps hμ))
  have hMcp:Ac.ψ (chartRadius d (1/3):ℂ)∈multibrotSet d:=attracting_mem_multibrotSet hd (connectedComponentIn_subset _ _ (Ac.ψ_maps hμp))
  have hRnout:=actual_landed_ray_misses_phases hd hMcn (by rw [←hxn,←hcn];exact (hR (-Q) hnS).1) Rn ζ (fun t ht=>⟨hζpos _ ht,hRn _ ht⟩)
  obtain ⟨_,_,_,_,_,h0p,_,_,_⟩:=actual_hyperbolic_phase_geometry hd hcc Ac _ hμp
  have hRpa:=actual_landed_ray_misses_prefix (n:=n*k) hd hMcp h0p (by rw [←hxp,←hcp'];exact (hR (1/3) hpS).1) Rp ζ (fun t ht=>⟨hζpos _ ht,hRp _ ht⟩)
  obtain ⟨hAZ,hAU⟩:=actual_stage_B_frame_center_alignment hd Ap hZa hZ0 hPer hμ (hPrim.norm'_eq_one (by omega)) hQ hQ1 hΦn hIn hRetn
  have hG₁EU:G₁.E=cycleMarkSet d (Ap.ψ ((r:ℂ)*η)) (Φ (-Q) (toHalfPlane (radius Q) 0)) n:=by rwa [hAZ]
  have hCout:=actual_negative_stage_C_aligned hd hk hcp Ap hμ hPrim hQ hQs hΦn hIn hRetn hJn hEqn G₁
    (hG₁U.trans hAU) (hG₁z.trans hAZ.symm) hG₁EU hun Rn (fun t ht=>(hG₁R t ht).trans (hRn t ht).symm)
    (fun t i _=>hRnout t i) (thq e (fun q=>u (-q)) Q) hθn hθnB L₁ hL₁ hG₁short
  have hCeq:EqOn (F Q) (fun t:unitInterval=>if h:(t:ℝ)≤1/2 then Ψ (-Q) (kap Q (log (parentRootW d k ξ Q)) (thq e (fun q=>u (-q)) Q) (2*t))
      else Rn ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩) univ:=by
    intro t ht
    dsimp only
    rw [hFE]
    split_ifs <;> rfl
  have hFcls:Cls (criticalPrefixSet d (c (-Q)) (k*n))ᶜ (ed (criticalPrefixSet d (c (-Q)) (k*n))) (F Q) L₂:=by
    rw [hcn]
    have hEq: F Q=(fun t:unitInterval=>if h:(t:ℝ)≤1/2 then Ψ (-Q) (kap Q (log (parentRootW d k ξ Q)) (thq e (fun q=>u (-q)) Q) (2*t))
      else Rn ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩):=funext fun t=>hCeq (mem_univ t)
    rw [hEq]
    exact hCout
  have hDout:=hStageD n k hk cp cc hcp hcc Ap Ac Fp Fc hFp hFc hEp hEc η hη hAttach J hJ hkJ uRay huRay h hh hζ hζ'
    R F G (fun s hs t ht=>(hR s ⟨by linarith [hs.1],hs.2.trans (by norm_num)⟩).2.2 t ht)
    hF hG hSame hFprop hGprop L₂ hL₂ hFcls
  have hGeq:G (1/3)=(fun t:unitInterval=>if h:(t:ℝ)≤1/2 then Ψ (1/3) (kap (1/3) (log (rootW d (1/3))) (thq (fun _=>1) u (1/3)) (2*t))
      else Rp ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩):=by
    funext t
    rw [hGE]
    split_ifs <;> rfl
  rw [hGeq] at hDout
  change Cls (criticalPrefixSet d (c (1/3)) (k*n))ᶜ (ed (criticalPrefixSet d (c (1/3)) (k*n))) _ L₃ at hDout
  rw [hcp',Nat.mul_comm k n] at hDout
  obtain ⟨G₂,hG₂z,hG₂U,hG₂E,hG₂R,hG₂short⟩:=hStageE hcc Ac hΦp hIp hRetp hJp hEqp
    (u (1/3)) hup (thq (fun _=>1) u (1/3)) hθp hθpB _ Rp ζ (fun t ht=>⟨hζpos t ht,hRp t ht⟩)
    hRpa L₃ hL₃ hDout
  refine ⟨G₂,hG₂z,hG₂U,hG₂E,hG₂R,hG₂short.mono ?_⟩
  exact hCost hk hkJ ℓ hℓ

end GeneralMultibrot.ActualMotionQuasisymmetry
