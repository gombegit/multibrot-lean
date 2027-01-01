/- Exact physical base piece: for a complete fixed portrait of
shortest characteristic interval, the only bounded-orbit parameter
on the boundary of the base piece is the characteristic root. -/
module
public import GeneralMultibrot.ActualParameterPuzzleNest
public import GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterPuzzleGeometry
open GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualCharacteristicParameterWake
namespace GeneralMultibrot.ActualParameterBaseOnlyRoot
set_option maxHeartbeats 3000000

theorem actual_parameter_base_only_root {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:ExactPeriodicPoint d a b 1)
    (hQ:actualLandedPhases d hd a b⊆eventualPhaseSet d 0 q)
    {α β:ℝ}(hαβ:α<β)(hβ:β<α+1)
    (hα:α∈landingAngles d hd a b)(hβL:β∈landingAngles d hd a b)
    (hEx:∀u∈landingAngles d hd a b,u∉Ioo α β)
    {r:ℂ}(hrA:Tendsto (ParameterRaysCore.rayPt E (phaseAngle α)) (𝓝[>]0) (𝓝 r))
    (hrB:Tendsto (ParameterRaysCore.rayPt E (phaseAngle β)) (𝓝[>]0) (𝓝 r))
    (haW:a∈connectedComponentIn
      (actualClosedParameterRay E α r∪actualClosedParameterRay E β r)ᶜ
      (parameterStrip E (1,(α+β)/2)))
    {R:ℝ}(hR:0<R):
    let A:=actualLandedPhases d hd a b
    let U:=parameterPiece E A R a 0
    multibrotSet d∩closure U⊆U∪{r}:=by
  intro A U
  let G:=actualClosedParameterRay E α r∪actualClosedParameterRay E β r
  let W:=connectedComponentIn Gᶜ (parameterStrip E (1,(α+β)/2))
  let W':=connectedComponentIn Gᶜ (parameterStrip E (1,(β+α+1)/2))
  have hLA:Tendsto (fun t=>parameterStrip E (t,α)) (𝓝[>]0) (𝓝 r):=
    parameterStrip_lands hd E (by simpa only [strip_zero_phaseAngle] using hrA)
  have hLB:Tendsto (fun t=>parameterStrip E (t,β)) (𝓝[>]0) (𝓝 r):=
    parameterStrip_lands hd E (by simpa only [strip_zero_phaseAngle] using hrB)
  have hLine:=actual_parameter_closed_pair_line hd E hLA hLB
  obtain ⟨hWo,hW'o,hDis,hCover,_,hAng⟩:=
    parameter_ray_pair_two_components hd E hαβ hβ hLA hLB
  let P:=parameterPuzzleRegion E A R
  have hPopen:IsOpen P:=(parameterPuzzleRegion_properties hd hq E hE hQ hR).1
  have haP:a∈P:=actual_repellingInfinite_parameter_puzzle_mem hd hq E hE hQ hR ha
  have hPull:pulledPhases d 0 A=A:=by
    ext u
    simp only [pulledPhases,mem_setOf_eq,pow_zero,pow_one]
    exact ⟨And.right,fun hu=>⟨hu.1,hu⟩⟩
  have hUeq:U=connectedComponentIn P a:=by
    simp only [U,parameterPiece,P,hPull,pow_zero,div_one]
  have hUoff:U⊆P:=hUeq.symm ▸ connectedComponentIn_subset _ _
  have hαA:phaseAngle α∈A:=⟨norm_phaseAngle _,hα⟩
  have hβA:phaseAngle β∈A:=⟨norm_phaseAngle _,hβL⟩
  have hGsub:G⊆paramCuts E A:=by
    intro z hz
    rcases hz with hz|hz
    · apply mem_iUnion₂.2
      refine ⟨phaseAngle α,hαA,?_⟩
      rw [paramLanding_eq hrA,←closedParameterRay_eq_phase hd E]
      exact hz
    · apply mem_iUnion₂.2
      refine ⟨phaseAngle β,hβA,?_⟩
      rw [paramLanding_eq hrB,←closedParameterRay_eq_phase hd E]
      exact hz
  have hUG:U⊆Gᶜ:=fun c hc he=>(hUoff hc).2 (hGsub he)
  have haU:a∈U:=hUeq.symm ▸ mem_connectedComponentIn haP
  have hUW:U⊆W:=by
    rw [show W=connectedComponentIn Gᶜ a from connectedComponentIn_eq haW]
    exact (hUeq.symm ▸ isPreconnected_connectedComponentIn).subset_connectedComponentIn haU hUG
  have hWcl:closure U⊆(W')ᶜ:=
    closure_minimal (fun c hc=>fun hc'=>disjoint_left.1 hDis (hUW hc) hc') hW'o.isClosed_compl
  have hOff(c:ℂ)(hc:c∈W):c∉paramCuts E A:=by
    intro hcut
    obtain ⟨u,hu,hcu⟩:=mem_iUnion₂.1 hcut
    by_cases hEqA:u=phaseAngle α
    · subst u
      exact (connectedComponentIn_subset _ _ hc)
        (Or.inl (by rw [closedParameterRay_eq_phase hd E]; simpa only [paramLanding_eq hrA] using hcu))
    by_cases hEqB:u=phaseAngle β
    · subst u
      exact (connectedComponentIn_subset _ _ hc)
        (Or.inr (by rw [closedParameterRay_eq_phase hd E]; simpa only [paramLanding_eq hrB] using hcu))
    obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
    have hθL:θ∈landingAngles d hd a b:=by
      change Tendsto (DynamicalRays.rayPt _ a (phaseAngle θ)) _ _
      rw [hθ];exact hu.2
    obtain ⟨j,hj,hj'⟩:=normalize_angle_interval α θ
    let v:=θ+(j:ℝ)
    have hvP:phaseAngle v=u:=by rw [show v=θ+(j:ℝ) from rfl,phaseAngle_add_int,hθ]
    have hvL:v∈landingAngles d hd a b:=landingAngles_add_int hθL j
    have hvα:α<v:=lt_of_le_of_ne hj (fun he=>hEqA (hvP.symm.trans (congrArg phaseAngle he.symm)))
    have hvβ:β<v:=lt_of_le_of_ne (le_of_not_gt (fun he=>hEx v hvL ⟨hvα,he⟩))
      (fun he=>hEqB (hvP.symm.trans (congrArg phaseAngle he.symm)))
    obtain ⟨s,_,_,hs⟩:=eventual_parameter_ray_lands hd E hE (hQ hu).1 hq (hQ hu).2
    have hPL:=paramLanding_spec hs
    have hStrip:Tendsto (fun t=>parameterStrip E (t,v)) (𝓝[>]0) (𝓝 (paramLanding E u)):=
      parameterStrip_lands hd E (by rw [strip_zero_phaseAngle,hvP];exact hPL)
    have hRayW':∀t:ℝ,0<t→parameterStrip E (t,v)∈W':=fun t ht=>hAng
      ⟨(t,v),⟨ht,hvβ,hj'⟩,rfl⟩
    have hW'cl:closure W'⊆Wᶜ:=closure_minimal
      (fun z hz hzW=>disjoint_left.1 hDis hzW hz) hWo.isClosed_compl
    have hLand: paramLanding E u∈closure W':=
      mem_closure_of_tendsto hStrip ((show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).mono fun t ht=>hRayW' t ht)
    rcases hcu with hcu|⟨t,ht,he⟩
    · exact (hW'cl hLand) ((mem_singleton_iff.1 hcu) ▸ hc)
    · have hdR:0<(d:ℝ):=by positivity
      have hPoint:parameterStrip E ((d:ℝ)*t,v)=c:=by
        rw [parameterStrip_as_ray hd E,strip_zero_phaseAngle,hvP,mul_div_cancel_left₀ _ hdR.ne']
        exact he
      exact disjoint_left.1 hDis hc (hPoint ▸ hRayW' _ (mul_pos hdR ht))
  intro c hc
  have hcOff: c∉W':=hWcl hc.2
  by_cases hcG:c∈G
  · exact Or.inr (hLine.2 ▸ (show c∈multibrotSet d∩G from ⟨hc.1,hcG⟩))
  have hcW:c∈W:=by
    have h:c∈W∪W':=hCover.symm ▸ (show c∈Gᶜ from hcG)
    exact h.resolve_right hcOff
  have hcP:c∈P:=⟨by
    change greenPotential d c 0<R
    rw [greenPotential_zero_of_mem hd hc.1];exact hR,hOff c hcW⟩
  have hcU:c∈U:=by
    obtain ⟨z,hzC,hzU⟩:=mem_closure_iff.1 hc.2 _ hPopen.connectedComponentIn (mem_connectedComponentIn hcP)
    rw [hUeq] at hzU ⊢
    rw [connectedComponentIn_eq hzU,←connectedComponentIn_eq hzC]
    exact mem_connectedComponentIn hcP
  exact Or.inl hcU

end GeneralMultibrot.ActualParameterBaseOnlyRoot
