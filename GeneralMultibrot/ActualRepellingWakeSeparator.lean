/- Actual parameter-ray separator produced by a genuine repelling
multi-access or cutpoint: common parabolic landing, actual characteristic
sector at the starting parameter, and actual wake excluding c=0. -/
module
public import GeneralMultibrot.ActualCutPointTwoRays
public import GeneralMultibrot.ActualWakeExcludesOrigin
public import GeneralMultibrot.RepellingAccessFinish
public import GeneralMultibrot.PreperiodicParameterLanding

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
open GeneralMultibrot.ActualWakeExcludesOrigin GeneralMultibrot.RepellingAccessibility
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.PrimitiveHullInversion GeneralMultibrot.ActualCutPointTwoRays
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualRepellingColandingLocus GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualRepellingWakeSeparator
set_option maxHeartbeats 1700000

/-- A genuine repelling periodic point with multiple incident external
phases gives actual characteristic parameter rays co-landing at a
parabolic parameter, separating the whole starting parameter from zero.
The positive return n is the exact common characteristic phase period. -/
theorem actual_repelling_multiaccess_wake {d p : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c x : ℂ} (hc : c∈multibrotSet d) (hp : ExactPeriodicPoint d c x p)
    (hrep : 1<‖cycleMultiplier d c x p‖) {α β : ℝ}
    (hα : α∈landingAngles d hd c x) (hβ : β∈landingAngles d hd c x)
    (hDiff : phaseAngle α≠phaseAngle β) :
    ∃ n : ℕ,0<n∧∃ i<p,∃ A B : ℝ,0≤A∧A<1∧A<B∧B<A+1∧
      let y := orbitPoint d c x i
      A∈landingAngles d hd c y ∧ B∈landingAngles d hd c y ∧
      (phaseAngle A)^(d^n)=phaseAngle A ∧ (phaseAngle B)^(d^n)=phaseAngle B ∧
      (∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k) ∧
      ∃ r∈multibrotSet d,r∈parabolicReturnParameters d n∧
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 r)∧
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 r)∧
        let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r
        let W := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
        c∈W ∧ (0:ℂ)∉W ∧ (0:ℂ)∉G := by
  obtain ⟨u,hu,he,hL⟩ := repelling_periodic_ray_accessible hd hp.1 (globalChart d hd) hc hp.periodic.2 hrep
  obtain ⟨θ,hθu⟩ := exists_real_angle hu
  have hθ : θ∈landingAngles d hd c x := by
    change Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) (𝓝[>] 0) (𝓝 x)
    rwa [hθu]
  have he' : ∃ n : ℕ,0<n∧(phaseAngle θ)^(d^n)=phaseAngle θ := by simpa only [hθu] using he
  let n := Nat.find he'
  have hn : 0<n := (Nat.find_spec he').1
  have hθP : (phaseAngle θ)^(d^n)=phaseAngle θ := (Nat.find_spec he').2
  have hθMin : ∀ k,0<k→(phaseAngle θ)^(d^k)=phaseAngle θ→n≤k := fun k hk hper=>Nat.find_min' he' ⟨hk,hper⟩
  obtain ⟨θ',hθ',hθDiff⟩ : ∃ θ' : ℝ,θ'∈landingAngles d hd c x ∧ phaseAngle θ≠phaseAngle θ' := by
    by_cases h : phaseAngle θ=phaseAngle α
    · exact ⟨β,hβ,h.trans_ne hDiff⟩
    · exact ⟨α,hα,h⟩
  obtain ⟨i,hi,A,B,hA0,hA1,hAB,hB1,hA,hB,hAP,hBP,hAM,hFix,hRep,_hcrit,hMin,hEx,_hy⟩ :=
    actual_repelling_characteristic_sector hd hc hp hrep hn hθ hθ' hθDiff hθP hθMin
  obtain ⟨r,hr,hrP,hrA,hrB,hcW,hW⟩ := actual_shortest_portrait_parameter_wake_general hd E hE hc
    hAB hB1 hn hA hB hAP hBP hFix hRep hMin (fun j α hα=>(hEx j α hα).1)
  refine ⟨n,hn,i,hi,A,B,hA0,hA1,hAB,hB1,hA,hB,hAP,hBP,hAM,r,hr,hrP,hrA,hrB,hcW,
    actual_shortest_portrait_parameter_wake_excludes_zero hd E hAB hB1 hn hW,?_⟩
  have hAexp : stripExp (0,A)=phaseAngle A := ActualCharacteristicParameterWake.strip_zero_phaseAngle _
  have hBexp : stripExp (0,B)=phaseAngle B := ActualCharacteristicParameterWake.strip_zero_phaseAngle _
  rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,hAexp,hBexp]
  have hLine := ParameterRaysCore.actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hrA hrB
  intro h0
  have heq : (0:ℂ)=r := by
    have hh : (0:ℂ)∈({r}:Set ℂ) := by rw [← hLine.2];exact ⟨zero_mem_multibrotSet d,h0⟩
    exact hh
  obtain ⟨w,hw,hμ⟩ := hrP
  rw [← heq] at hw hμ
  exact zero_parameter_return_multiplier_ne_one hd hn hw hμ

/-- A genuine repelling Julia cutpoint supplies such a parameter
separator without any pre-given incident ray or period marking. -/
theorem actual_repelling_cutpoint_wake {d p : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c x : ℂ} (hc : c∈multibrotSet d) (hp : ExactPeriodicPoint d c x p)
    (hrep : 1<‖cycleMultiplier d c x p‖)
    (hCut : ¬IsPreconnected (filledJuliaSet d c\{x})) :
    ∃ n : ℕ,0<n∧∃ i<p,∃ A B : ℝ,0≤A∧A<1∧A<B∧B<A+1∧
      let y := orbitPoint d c x i
      A∈landingAngles d hd c y ∧ B∈landingAngles d hd c y ∧
      (phaseAngle A)^(d^n)=phaseAngle A ∧ (phaseAngle B)^(d^n)=phaseAngle B ∧
      (∀ k,0<k→(phaseAngle A)^(d^k)=phaseAngle A→n≤k) ∧
      ∃ r∈multibrotSet d,r∈parabolicReturnParameters d n∧
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 r)∧
        Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 r)∧
        let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r
        let W := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
        c∈W ∧ (0:ℂ)∉W ∧ (0:ℂ)∉G := by
  have hxJ := repelling_point_frontier hd hp.1 hp.periodic.2 hrep
  have hxK : x∈filledJuliaSet d c := by
    have hx := hxJ.1
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at hx
  obtain ⟨α,β,_,_,hα,hβ,hne⟩ := actual_cutpoint_has_two_rays hd hc hxK hCut
  exact actual_repelling_multiaccess_wake hd E hE hc hp hrep hα hβ hne
end GeneralMultibrot.ActualRepellingWakeSeparator
