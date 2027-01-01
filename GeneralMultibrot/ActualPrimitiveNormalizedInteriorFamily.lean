/- Actual analytic affine normalization of the Cauchy-recovered
interior family. Both anchor and scale are chosen at the actual
critical point and d-jet. The fixed smaller W is selected before
restricting the parameter ball. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveInteriorCriticalAnchor
public import GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot.ActualPrimitiveInteriorCriticalAnchor
open GeneralMultibrot.ActualPrimitiveMatedJetNormalization
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveJointCompactHolomorphic
namespace GeneralMultibrot.ActualPrimitiveNormalizedInteriorFamily
set_option autoImplicit false
set_option maxHeartbeats 6500000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]

def actualNormalizedReturn (F:E × ℂ→ℂ)(a u:E→ℂ)(q:E × ℂ):ℂ:=
  u q.1*(F (q.1,a q.1+(u q.1)⁻¹*q.2)-a q.1)

/-- Once the moving contour has recovered an actually joint analytic
interior map, this is its literal normalized family's joint analytic
germ, exact Nrm and uniform Banach compact-domain dependence. -/
theorem actual_normalized_interior_family
    {U:Set ℂ}{P:Set E}(hP:IsOpen P)(hU:IsOpen U)
    {F:E × ℂ→ℂ}(hF:AnalyticOnNhd ℂ F (P×ˢU))
    {p₀:E}(hp₀:p₀∈P){z₀:ℂ}(hz₀:z₀∈U)
    {d:ℕ}(hd:2≤d)(a:E→ℂ)(ha:ContinuousAt a p₀)(ha₀:a p₀=z₀)
    (hOrder:∀ᶠ p in 𝓝 p₀,a p∈U∧
      (∀i:ℕ,0 < i → i<d→iteratedDeriv i (fun z=>F (p,z)) (a p)=0)∧
      iteratedDeriv d (fun z=>F (p,z)) (a p)≠0)
    {u₀:ℂ}(hu₀:u₀≠0)
    (hScale:u₀^(d-1)=iteratedDeriv d (fun z=>F (p₀,z)) z₀/(d.factorial:ℂ))
    {r:ℝ}(hr:0<r)
    (hRoom:∀z∈closedBall (0:ℂ) (2*r),z₀+u₀⁻¹*z∈U):
    ∃ε>0,∃u:E→ℂ,u p₀=u₀∧AnalyticOnNhd ℂ a (ball p₀ ε)∧
      AnalyticOnNhd ℂ u (ball p₀ ε)∧
      AnalyticOnNhd ℂ (actualNormalizedReturn F a u) (ball p₀ ε×ˢball 0 (2*r))∧
      (∀p∈ball p₀ ε,Nrm d (fun z=>actualNormalizedReturn F a u (p,z)))∧
      (let K:=closedBall (0:ℂ) r
       letI:CompactSpace K:=isCompact_iff_compactSpace.1 (isCompact_closedBall (0:ℂ) r)
       ∃G:E→C(K,ℂ),DifferentiableOn ℂ G (ball p₀ ε)∧
         ∀p∈ball p₀ ε,∀z:K,G p z=actualNormalizedReturn F a u (p,z)):=by
  have hAnchor:=actual_critical_anchor_analytic hP hU hF hp₀ hz₀ hd a ha ha₀ hOrder
  let jet(p:E):ℂ:=spatialJet F d (p,a p)/(d.factorial:ℂ)
  have hJet:AnalyticAt ℂ jet p₀:=by
    have hA:=actual_spatial_jet_analytic hF d (p₀,a p₀) ⟨hp₀,ha₀.symm ▸ hz₀⟩
    exact (hA.comp (f:=fun p:E=>(p,a p)) (x:=p₀) (analyticAt_id.prod hAnchor)).div analyticAt_const (show (d.factorial:ℂ) ≠ 0 by exact_mod_cast d.factorial_ne_zero)
  have hJet₀:jet p₀=iteratedDeriv d (fun z=>F (p₀,z)) z₀/(d.factorial:ℂ):=by
    dsimp[jet];rw[ha₀,actual_spatial_jet_eq hU hF hp₀ _ _ hz₀]
  obtain ⟨u,hu,huBase,huRoot⟩:=actual_analytic_normalizing_scale hd hJet hu₀ (hScale.trans hJet₀.symm)
  have hTube:∀ᶠ p in 𝓝 p₀,∀z∈closedBall (0:ℂ) (2*r),
      a p+(u p)⁻¹*z∈U:=by
    apply (isCompact_closedBall (0:ℂ) (2*r)).eventually_forall_of_forall_eventually
    intro z hz
    have hD:ContinuousAt (fun q:E × ℂ=>a q.1+(u q.1)⁻¹*q.2) (p₀,z):=
      (ha.comp (f:=Prod.fst) (x:=(p₀,z)) continuous_fst.continuousAt).add
        ((((hu.continuousAt.comp (f:=Prod.fst) (x:=(p₀,z)) continuous_fst.continuousAt).inv₀
          (show u p₀ ≠ 0 by rw [huBase]; exact hu₀))).mul continuous_snd.continuousAt)
    have hM:a p₀+(u p₀)⁻¹*z∈U:=by rw[ha₀,huBase];exact hRoom z hz
    exact hD.tendsto.eventually_mem (hU.mem_nhds hM)
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.1
    (hAnchor.eventually_analyticAt.and
      (hu.eventually_analyticAt.and (huRoot.and
        (hOrder.and ((Filter.eventually_mem_set.mpr (hP.mem_nhds hp₀)).and hTube)))))
  have hData(p:E)(hp:p∈ball p₀ ε):
      AnalyticAt ℂ a p∧AnalyticAt ℂ u p∧
      (u p≠0∧(u p)^(d-1)=jet p)∧
      (a p∈U∧(∀i:ℕ,0 < i → i<d→iteratedDeriv i (fun z=>F (p,z)) (a p)=0)∧
        iteratedDeriv d (fun z=>F (p,z)) (a p)≠0)∧
      p∈P∧∀z∈closedBall (0:ℂ) (2*r),a p+(u p)⁻¹*z∈U:=hsub hp
  have hAA:AnalyticOnNhd ℂ a (ball p₀ ε):=fun p hp=>(hData p hp).1
  have hUU:AnalyticOnNhd ℂ u (ball p₀ ε):=fun p hp=>(hData p hp).2.1
  have hJoint:AnalyticOnNhd ℂ (actualNormalizedReturn F a u) (ball p₀ ε×ˢball 0 (2*r)):=by
    intro q hq
    obtain ⟨haa,huu,hRoot,_,hPq,hR⟩:=hData q.1 hq.1
    have haA:AnalyticAt ℂ (fun q:E × ℂ=>a q.1) q:=haa.comp analyticAt_fst
    have huA:AnalyticAt ℂ (fun q:E × ℂ=>u q.1) q:=huu.comp analyticAt_fst
    have hM:AnalyticAt ℂ (fun q:E × ℂ=>(q.1,a q.1+(u q.1)⁻¹*q.2)) q:=
      analyticAt_fst.prod (haA.add ((huA.inv hRoot.1).mul analyticAt_snd))
    have hTarget:=hF (q.1,a q.1+(u q.1)⁻¹*q.2) ⟨hPq,hR q.2 (ball_subset_closedBall hq.2)⟩
    exact huA.mul ((hTarget.comp (f:=fun q:E × ℂ=>(q.1,a q.1+(u q.1)⁻¹*q.2)) (x:=q) hM).sub haA)
  have hNrm:∀p∈ball p₀ ε,Nrm d (fun z=>actualNormalizedReturn F a u (p,z)):=by
    intro p hp
    obtain ⟨_,_,⟨hUn,hRoot⟩,⟨haU,hLower,hHigh⟩,hPp,_⟩:=hData p hp
    let L(z:ℂ):ℂ:=F (p,a p+z)-a p
    have hL:AnalyticAt ℂ L 0:=by
      have hArg:AnalyticAt ℂ (fun z:ℂ=>(p,a p+z)) 0:=analyticAt_const.prod (analyticAt_const.add analyticAt_id)
      have hTarget:AnalyticAt ℂ F (p,a p+0):=by simpa using hF (p,a p) ⟨hPp,haU⟩
      exact (hTarget.comp (f:=fun z:ℂ=>(p,a p+z)) (x:=0) hArg).sub analyticAt_const
    have hD(i:ℕ)(hi:0 < i):iteratedDeriv i L 0=iteratedDeriv i (fun z=>F (p,z)) (a p):=by
      rw[show L=(fun z:ℂ=>-a p+F (p,a p+z)) from funext fun z=>by dsimp[L];ring,
        iteratedDeriv_const_add hi]
      simpa only [add_zero] using congrFun (iteratedDeriv_comp_const_add i (fun z=>F (p,z)) (a p)) 0
    have hScale':(u p)^(d-1)=iteratedDeriv d L 0/(d.factorial:ℂ):=by
      rw[hRoot,hD d (by omega)]
      exact congrArg (fun z:ℂ=>z/(d.factorial:ℂ)) (actual_spatial_jet_eq hU hF hPp d _ haU)
    exact actual_scaling_normalizes_critical_jet hd hL (fun i hi hid=>(hD i hi).trans (hLower i hi hid)) hUn hScale'
  refine ⟨ε,hε,u,huBase,hAA,hUU,hJoint,hNrm,?_⟩
  exact actual_joint_holomorphic_compact_family isOpen_ball isOpen_ball (isCompact_closedBall (0:ℂ) r)
    (closedBall_subset_ball (by linarith)) hJoint

end GeneralMultibrot.ActualPrimitiveNormalizedInteriorFamily
