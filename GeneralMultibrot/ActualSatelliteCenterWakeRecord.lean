/- Private GeneralMultibrot research development.
The actual satellite center lies on the characteristic side of its
true attachment pair: no assumed choice of sector or ordering. -/
module
public import GeneralMultibrot.ActualContactCharacteristicWake
public import GeneralMultibrot.ActualSatelliteNoSecondChildLimit
public import GeneralMultibrot.ActualSatelliteParRecord
public import GeneralMultibrot.ParamRayCharacteristicOrder
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.SatelliteCenterBoundaryRays GeneralMultibrot.SatelliteTwoParameterRays
open GeneralMultibrot.CenterContactClassification GeneralMultibrot.CenterContactDynamics
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.CenterBoundaryMarkRadialPath GeneralMultibrot.ActualContactCharacteristicWake
open GeneralMultibrot.ActualRootDoubleRayUnique GeneralMultibrot.ActualSatelliteNoSecondChildLimit
open GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding)
open GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.ActualParamRayProfileBridge GeneralMultibrot.ActualSatelliteParRecord
open GeneralMultibrot.ActualParamRayExterior GeneralMultibrot.ParamRays
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
namespace GeneralMultibrot.ActualSatelliteCenterWakeRecord
set_option maxHeartbeats 1500000
set_option linter.concreteInstances false

theorem actual_satellite_center_characteristic_wake {d p k:ℕ} (hd:2≤d) (hk:2≤k)
    (E:ExteriorData d) (hE:∀ c,E.chart c=parameterPhi d hd c)
    {c r b:ℂ} (hc:IsCenter d c (p*k))
    (hr:r∈closure (connectedComponentIn (hyperbolicLocus d) c))
    (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k) :
    ∃ A B:ℝ,A<B ∧ B<A+1 ∧
      (phaseAngle A)^(d^(p*k))=phaseAngle A ∧ (phaseAngle B)^(d^(p*k))=phaseAngle B ∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 r) ∧
      Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 r) ∧
      c∈connectedComponentIn (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
        (parameterStrip E (1,(A+B)/2)) := by
  have hp := hb.1
  have hN : 2≤p*k := by nlinarith
  obtain ⟨x,hx⟩ := actual_satellite_center_has_contact hd hk E hE hc hr hb hPrim
  let y := criticalIter d c x
  have hy : y∈phaseContacts d c (p*k) 1 :=
    (phase_contacts_step_bijective hd hc 0).mapsTo hx
  obtain ⟨hyFr,hyFix,hyRep,α,β,hAB,hB1,hA,hB,hne,hAP,hBP⟩ :=
    actual_shared_center_boundary_rays hd hc hN hy
  obtain ⟨r',hr'Closure,hr'P,C,z,hC0,hz0,hC,hz,hH,hZP,hEnd,hCne,hμ⟩ :=
    actual_center_boundary_mark_radial_path hd hc hN hyFr hyFix hyRep
  have hRep : 1<‖cycleMultiplier d (C 0) (z 0) (p*k)‖ := by rw [hC0,hz0];exact hyRep
  have hα : α∈landingAngles d hd (C 0) (z 0):=by rw [hC0,hz0];exact hA
  have hβ : β∈landingAngles d hd (C 0) (z 0):=by rw [hC0,hz0];exact hB
  obtain ⟨hPar,n,hn,hndiv,A,B,hAB',hB1',hABph,hAP',hBP',_,hLA,hLB,hWake⟩ :=
    neutral_contact_radial_limit_has_characteristic_wake hd E hE hC hz hH hZP (by omega:0<p*k)
      hRep hα hβ hne hAP hEnd hCne hμ
  have hbN : PeriodicPointOfPeriod d r b (p*k) := ⟨by omega,
    (show IsPeriodicPt (criticalIter d r) p b from hb.periodic.2).mul_const k⟩
  have hbμ : cycleMultiplier d r b (p*k)=1 := by rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  have hrR := satellite_parabolic_has_two_parameter_rays hd hk E hE hb hPrim
  have he : r'=r := actual_two_ray_boundary_unique hd (by omega:0<p*k) E hE hc (by omega:1<p*k)
    hr'Closure hr hPar ⟨b,hbN,hbμ⟩
      ⟨phaseAngle A,phaseAngle B,hABph,⟨norm_phaseAngle A,⟨n,hn,hAP'⟩,hLA⟩,
        ⟨norm_phaseAngle B,⟨n,hn,hBP'⟩,hLB⟩⟩ hrR
  have hPhaseP (u : ℂ) (hU : u^(d^n)=u) : u^(d^(p*k))=u := by
    rw [periodic_phase_mod hd hU (p*k),Nat.mod_eq_zero_of_dvd hndiv,pow_zero,pow_one]
  rw [hC0,he] at hWake
  exact ⟨A,B,hAB',hB1',hPhaseP _ hAP',hPhaseP _ hBP',he ▸ hLA,he ▸ hLB,hWake⟩

variable [Deg : CuspDegree]
set_option linter.concreteInstances false

private theorem actual_closed_ray_union_eq {Φ:ℂ→ℂ} (P:ExtMap Deg.hd Φ)
    (E:ExteriorData Deg.d) (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    (θ:ℝ) (r:ℂ) :
    actualClosedParameterRay E θ r = (rayG Φ θ '' Ioi 0)∪{r} := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases ht.eq_or_lt with h|h
    · subst t
      exact Or.inr (by simp [completedParameterRay,extendLanding])
    · refine Or.inl ⟨t,h,?_⟩
      rw [completedParameterRay,extendLanding,ite_eq_left h]
      exact actual_param_rayG_eq_strip P E hE h
  · rintro (⟨t,ht,rfl⟩|hz)
    · refine ⟨t,ht.le,?_⟩
      rw [completedParameterRay,extendLanding,ite_eq_left (show 0<t from ht)]
      exact (actual_param_rayG_eq_strip P E hE ht).symm
    · have he : z=r := hz
      subst z
      exact ⟨0,le_rfl,by simp [completedParameterRay,extendLanding]⟩

theorem actual_wake_record_from_physical_center {C Λ:ℝ} {X:Full C Λ} {Φ:ℂ→ℂ}
    {A B:ℝ} {a:ℂ} (P:Par X Φ A B)
    (E:ExteriorData Deg.d) (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    (hCont:ContinuousOn X.Y.ψ (ball 0 1))
    (hSub:X.Y.ψ '' ball 0 1⊆multibrotSet Deg.d)
    (hMem:a∈X.Y.ψ '' ball 0 1)
    (hRoot:X.Y.ψ 1∉X.Y.ψ '' ball 0 1)
    (hInside:a∈connectedComponentIn
      (actualClosedParameterRay E A (X.Y.ψ 1)∪actualClosedParameterRay E B (X.Y.ψ 1))ᶜ
      (parameterStrip E (1,(A+B)/2))) :
    Wk X Φ A B a := by
  let r := X.Y.ψ 1
  have hlandA : Tendsto (fun G=>parameterStrip E (G,A)) (𝓝[>] 0) (𝓝 r) := by
    apply P.land₀.congr'
    filter_upwards [self_mem_nhdsWithin] with G hG
    exact actual_param_rayG_eq_strip P.ext E hE hG
  have hlandB : Tendsto (fun G=>parameterStrip E (G,B)) (𝓝[>] 0) (𝓝 r) := by
    apply P.land₁.congr'
    filter_upwards [self_mem_nhdsWithin] with G hG
    exact actual_param_rayG_eq_strip P.ext E hE hG
  have hCut : cut Φ A B r=actualClosedParameterRay E A r∪actualClosedParameterRay E B r := by
    rw [actual_closed_ray_union_eq P.ext E hE A r,actual_closed_ray_union_eq P.ext E hE B r]
    ext z
    simp only [cut,mem_union]
    tauto
  obtain ⟨_,_,hDis,_,_,hRight⟩ := parameter_ray_pair_two_components Deg.hd E P.lt P.width_lt hlandA hlandB
  refine ⟨hCont,hSub,hMem,hRoot,?_⟩
  intro θ hθ G hG
  rw [actual_param_rayG_eq_strip P.ext E hE hG,wake,hCut,←connectedComponentIn_eq hInside]
  intro hz
  have hs : parameterStrip E (G,θ)∈parameterExteriorSector E B (A+1) :=
    ⟨(G,θ),⟨hG,hθ⟩,rfl⟩
  exact Set.disjoint_left.mp hDis hz (hRight hs)


/-- Fully actual Par + Wk of a named satellite component. The patched
global continuous radial chart need only map the unit disk into the
actual hyperbolic component; no global multiplier inverse is used. -/
theorem actual_named_satellite_par_wk {C Λ:ℝ} (X:Full C Λ)
    {Φ:ℂ→ℂ} (P:ExtMap Deg.hd Φ) (E:ExteriorData Deg.d)
    (hE:∀ c,E.chart c=parameterPhi Deg.d Deg.hd c)
    {p k:ℕ} (hk:2≤k) (hn:X.n=p*k) {c b:ℂ}
    (H:HyperbolicMultiplierChart Deg.d (p*k) c)
    (hr:X.Y.ψ 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) c))
    (hb:ExactPeriodicPoint Deg.d (X.Y.ψ 1) b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier Deg.d (X.Y.ψ 1) b p) k)
    (hInj:InjOn X.Y.ψ (ball 1 (Real.exp Λ)))
    (hCont:ContinuousOn X.Y.ψ (ball 0 1))
    (hImage:X.Y.ψ '' ball 0 1⊆H.ψ '' ball 0 1)
    (hZero:X.Y.ψ 0=H.ψ 0) :
    ∃ A B:ℝ,Par X Φ A B ∧ Wk X Φ A B H.center := by
  have hCenterComp := connectedComponentIn_eq H.center_mem
  have hr' : X.Y.ψ 1∈closure (connectedComponentIn (hyperbolicLocus Deg.d) H.center) := by
    rwa [←hCenterComp]
  obtain ⟨A,B,hAB,hB1,hAP,hBP,hLA,hLB,hInside⟩ :=
    actual_satellite_center_characteristic_wake Deg.hd hk E hE H.center_exact hr' hb hPrim
  have hP := actual_par_for_lift_pair X P E hE hk hn hb hPrim hInj hAB hB1 hAP hBP hLA hLB
  have hHyper : X.Y.ψ '' ball 0 1⊆hyperbolicLocus Deg.d := by
    intro x hx
    obtain ⟨ζ,hζ,rfl⟩ := hImage hx
    exact connectedComponentIn_subset _ _ (H.ψ_maps hζ)
  have hSub : X.Y.ψ '' ball 0 1⊆multibrotSet Deg.d :=
    fun x hx=>attracting_mem_multibrotSet Deg.hd (hHyper hx)
  have hMem : H.center∈X.Y.ψ '' ball 0 1 :=
    ⟨0,mem_ball_self one_pos,hZero.trans H.ψ_zero⟩
  have hbN : PeriodicPointOfPeriod Deg.d (X.Y.ψ 1) b (p*k) := ⟨Nat.mul_pos hb.1 (by omega),
    (show IsPeriodicPt (criticalIter Deg.d (X.Y.ψ 1)) p b from hb.periodic.2).mul_const k⟩
  have hbμ : cycleMultiplier Deg.d (X.Y.ψ 1) b (p*k)=1 := by
    rw [cycleMultiplier_multiple hb.periodic,hPrim.pow_eq_one]
  have hRoot : X.Y.ψ 1∉X.Y.ψ '' ball 0 1 := by
    intro hx
    exact hyperbolic_not_parabolicReturn Deg.hd (hHyper hx) ⟨b,hbN,hbμ⟩
  exact ⟨A,B,hP,actual_wake_record_from_physical_center hP E hE hCont hSub hMem hRoot hInside⟩

end GeneralMultibrot.ActualSatelliteCenterWakeRecord
