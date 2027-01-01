/- Whole actual satellite limb contraction in the hard record regime.
Unlike a conditional copy transfer, the target set is the entire actual
closed parameter wake, and every required side/exclusion follows from
the two actual satellite attachments and strict wake separation. -/
module
public import GeneralMultibrot.ActualHardLimbSideTransfer
public import GeneralMultibrot.ActualPhysicalParamWakeOrientation
public import GeneralMultibrot.ActualNamedSatelliteWakeSeparation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualHardLimbSideTransfer
open ActualSatelliteClosedLimb ActualNamedSatelliteWakeSeparation
open ActualParameterRaySectors ActualParameterSectorSeparation ActualParameterShiftedModel
open ActualCharacteristicParameterWake ActualDynamicalRayOrder ActualDynamicalBoettcher
open ParameterRaysCore ActualWakeHyperbolicSupport UnramifiedRaySwitch
open ActualRepellingColandingLocus
open UnboundedHardBarrierCore UnboundedHardCopyAssembly
open UnboundedParameterChart (T)
set_option maxHeartbeats 3100000

lemma actual_satellite_root_not_hyperbolic {d p k:ℕ}(hd:2≤d)(hk:2≤k)
    {r z:ℂ}(hz:ExactPeriodicPoint d r z p)
    (hm:IsPrimitiveRoot (cycleMultiplier d r z p) k):
    r∉hyperbolicLocus d:=by
  have hPar:r∈parabolicReturnParameters d (p*k):=by
    refine ⟨z,⟨Nat.mul_pos hz.1 (by omega),(show IsPeriodicPt (criticalIter d r) p z from hz.periodic.2).mul_const k⟩,?_⟩
    rw [cycleMultiplier_multiple hz.periodic,hm.pow_eq_one]
  exact fun he=>hyperbolic_not_parabolicReturn hd he hPar

theorem actual_hard_closed_limb_shrink {d p k m q J₀:ℕ}
    (hd:2≤d)(hk:2≤k)(hm:2≤m)(hq:(100:ℝ)≤q)(hJ₀:J₀≤q/2)
    (E:ExteriorData d)(hE:∀ c,E.chart c=parameterPhi d hd c)
    {a c c':ℂ}(ha:a∈attractingPeriodLocus d p)(hc:c∈attractingPeriodLocus d (p*k))
    (hc':c'∈attractingPeriodLocus d (p*k*m))
    {r₀ r₁ z₀ z₁:ℂ}
    (hz₀:ExactPeriodicPoint d r₀ z₀ p)(hPrim₀:IsPrimitiveRoot (cycleMultiplier d r₀ z₀ p) k)
    (hz₁:ExactPeriodicPoint d r₁ z₁ (p*k))(hPrim₁:IsPrimitiveRoot (cycleMultiplier d r₁ z₁ (p*k)) m)
    (hr₀a:r₀∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hr₀c:r₀∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hr₁c:r₁∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hr₁c':r₁∈closure (connectedComponentIn (hyperbolicLocus d) c'))
    (hr01:r₀≠r₁)
    {θ₀ θ₁ γ α β:ℝ}
    (hθ01:θ₀<θ₁)(hθ11:θ₁<θ₀+1)(hAB:α<β)(hB1:β<α+1)
    (hland₀:PeriodicLanded E r₀ (phaseAngle θ₀))(hland₁:PeriodicLanded E r₀ (phaseAngle θ₁))
    (hlandα:PeriodicLanded E r₁ (phaseAngle α))(hlandβ:PeriodicLanded E r₁ (phaseAngle β))
    (hInside₀:c∈Wake E θ₀ θ₁ r₀ (parameterStrip E (1,(θ₀+θ₁)/2)))
    (hInside₁:c'∈Wake E α β r₁ (parameterStrip E (1,(α+β)/2)))
    {P:ℂ→ℂ}(hP1:P 1=r₀)
    (hSibling:coord P (q:ℂ)∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hSiblingNe:coord P (q:ℂ)≠r₁)
    (hlandS:Tendsto (fun t=>parameterStrip E (t,γ)) (𝓝[>]0) (𝓝 (coord P (q:ℂ))))
    {A U H B:ℝ}(hA:0<A)(hAq:A≤(q:ℝ)/2)(hU:0≤U)(hUq:U≤(q:ℝ)/100)
    (hH:0≤H)(hB:1≤B)(hBq:Real.logb (d:ℝ) B≤(q:ℝ)/100)(hθ:θ₀≤γ)
    (hLower:∀ z:ℂ,A≤‖z‖→z.im<0→coord P z∈connectedComponentIn (hyperbolicLocus d) c)
    (hUpper:∀ z:ℂ,A≤‖z‖→H<z.im→coord P z∈connectedComponentIn (hyperbolicLocus d) a)
    (hProf:RayProfiles (p*k) q J₀ E P A U H B θ₀ θ₁ γ)
    {R ρ D:ℝ}(hR:0<R)(hρ:0<ρ)(hρR:ρ<R/2)(hρhalf:ρ≤1/2)(hD:0≤D)
    (hSmall:2*Real.pi/A≤min (R/4) (1/2))
    (hLog:∀ w∈closedBall (1:ℂ) ρ,w≠1→A≤‖T (Complex.log w)‖∧Complex.exp (T (T (Complex.log w)))=w)
    (hP:DifferentiableOn ℂ P (ball (1:ℂ) R))(hPInj:InjOn P (ball (1:ℂ) R))
    (hDer:∀ w∈closedBall (1:ℂ) ρ,‖deriv P w‖≤D)
    (hρq:12*Real.pi/(q:ℝ)<ρ)(hπq:2*Real.pi≤(q:ℝ)/3)
    {ξ:ℂ}(hξ:ξ∈closedBall (1:ℂ) ρ)(hAttach:P ξ=r₁)
    (hRight:3*(q:ℝ)≤(T (Complex.log ξ)).re):
    let N:=Limb E α β r₁ (parameterStrip E (1,(α+β)/2))
    N⊆P '' closedBall (1:ℂ) (12*Real.pi/(q:ℝ)) ∧
      ∀ x∈N,∀y∈N,‖x-y‖≤24*Real.pi*D/(q:ℝ):=by
  intro N
  let Ha:=connectedComponentIn (hyperbolicLocus d) a
  let Hc:=connectedComponentIn (hyperbolicLocus d) c
  let w0:=parameterStrip E (1,(θ₀+θ₁)/2)
  let w1:=parameterStrip E (1,(α+β)/2)
  have hSep₀:=actual_named_satellite_wake_separation hd hk E hE hz₀ hPrim₀ ha hc hr₀a hr₀c hθ01 hθ11 hland₀ hland₁ hInside₀
  have hSep₁:=actual_named_satellite_wake_separation hd hm E hE hz₁ hPrim₁ hc hc' hr₁c hr₁c' hAB hB1 hlandα hlandβ hInside₁
  have hStrip₀:=parameterStrip_lands_phase hd E hland₀.2.2
  have hStrip₁:=parameterStrip_lands_phase hd E hland₁.2.2
  have hStripα:=parameterStrip_lands_phase hd E hlandα.2.2
  have hStripβ:=parameterStrip_lands_phase hd E hlandβ.2.2
  have hPair₀:=parameter_ray_pair_two_components hd E hθ01 hθ11 hStrip₀ hStrip₁
  have hPair₁:=parameter_ray_pair_two_components hd E hAB hB1 hStripα hStripβ
  have hParOut:Disjoint Ha (Wake E θ₀ θ₁ r₀ w0):=hPair₀.2.2.1.symm.mono_left hSep₀.2.1
  have hCurOut:Disjoint Hc (Wake E α β r₁ w1):=hPair₁.2.2.1.symm.mono_left hSep₁.2.1
  have hNout:=actual_limb_parent_closure_exclusion hd E hlandα.2.2 hlandβ.2.2 hCurOut
  have hr0N:r₀∉N:=hNout r₀ hr₀c hr01
  have hSibN:coord P (q:ℂ)∉N:=hNout _ hSibling hSiblingNe
  obtain ⟨hComp,hConn,hM,hr1N⟩:=actual_closed_limb (a:=w1) hd E hlandα.2.2 hlandβ.2.2
  have hr₀Not:=actual_satellite_root_not_hyperbolic hd hk hz₀ hPrim₀
  have hr₁Not:=actual_satellite_root_not_hyperbolic hd hm hz₁ hPrim₁
  have hCurM:Hc⊆multibrotSet d:=subset_closure.trans (hyperbolicComponent_closure_subset_multibrot hd c)
  have hParM:Ha⊆multibrotSet d:=subset_closure.trans (hyperbolicComponent_closure_subset_multibrot hd a)
  have hcH:c∈Hc:=mem_connectedComponentIn (by obtain ⟨z,hz,hμ⟩:=hc;exact ⟨p*k,z,hz.periodic,hμ⟩)
  have hr₀H:r₀∉Hc:=fun h=>hr₀Not (connectedComponentIn_subset _ _ h)
  have hWake:=actual_nested_closed_limb_wake hd E hland₀.2.2 hland₁.2.2 hlandα.2.2 hlandβ.2.2
    isPreconnected_connectedComponentIn hCurM hcH hr₁c hr₀H hr₀c hr01 hCurOut
  have hWake':N⊆Wake E θ₀ θ₁ r₀ w0:=by
    have hEq:Wake E θ₀ θ₁ r₀ c=Wake E θ₀ θ₁ r₀ w0:=(connectedComponentIn_eq hInside₀).symm
    rwa [hEq] at hWake
  have hNCur:Disjoint N Hc:=Set.disjoint_left.2 fun z hzN hzH=>
    hNout z (subset_closure hzH) (fun he=>hr₁Not (connectedComponentIn_subset _ _ (he ▸ hzH))) hzN
  have hNPar:Disjoint N Ha:=hParOut.symm.mono_left hWake'
  have hL0:Tendsto (fun t=>parameterStrip E (t,θ₀)) (𝓝[>]0) (𝓝 (P 1)):=hP1.symm ▸ hStrip₀
  have hL1:Tendsto (fun t=>parameterStrip E (t,θ₁)) (𝓝[>]0) (𝓝 (P 1)):=hP1.symm ▸ hStrip₁
  have hWakeP:N⊆connectedComponentIn (actualClosedParameterRay E θ₀ (P 1)∪actualClosedParameterRay E θ₁ (P 1))ᶜ w0:=by
    rw [hP1];exact hWake'
  have hParOutP:Disjoint Ha (connectedComponentIn (actualClosedParameterRay E θ₀ (P 1)∪actualClosedParameterRay E θ₁ (P 1))ᶜ w0):=by
    rw [hP1];exact hParOut
  exact actual_copy_from_adjacent_component_sides hd (Nat.mul_pos hz₀.1 (by omega)) hq hJ₀ E
    hM hComp hConn.isPreconnected hParM hCurM hNPar hNCur (hP1.symm ▸ hr0N) hSibN
    hA hAq hU hUq hH hB hBq hθ hL0 hL1 hlandS hLower hUpper hWakeP hParOutP hProf
    hR hρ hρR hρhalf hD hSmall hLog hP hPInj hDer hρq hπq hξ (hAttach.symm ▸ hr1N) hRight

end GeneralMultibrot.ActualHardLimbSideTransfer
