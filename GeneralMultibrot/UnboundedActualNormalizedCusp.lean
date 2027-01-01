/-
Private GeneralMultibrot research development.
Actual normalization of a puncture cusp at an arbitrary based disk
cover using the genuine puncture chart and uniqueness of its covering
lifts; no a priori local connectivity of a boundary is involved.
-/
module
public import GeneralMultibrot.UnboundedPunctureCharts
public import GeneralMultibrot.UnboundedCenterGeometry

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
namespace GeneralMultibrot.UnboundedActualNormalizedCusp
open UnboundedCuspTheory
open UnboundedCenterGeometry (cay)
set_option maxHeartbeats 1300000

/-- Two universal disk covers with same based value differ precisely by
a unit rotation. The maps and their inverses are the genuine lifts. -/
theorem based_universal_covers_rotation {X : Set ℂ} {P Q : ℂ→ℂ}
    (hP : Univ X P) (hQ : Univ X Q) (h0 : P 0=Q 0) :
    ∃ η : ℂ,‖η‖=1 ∧ ∀ z∈ball (0:ℂ) 1,P (η*z)=Q z := by
  have hb : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  obtain ⟨F,hF,hFm,hFe,hF0⟩ := hP.lift Q hQ.diff hQ.maps 0 hb 0 hb h0
  obtain ⟨G,hG,hGm,hGe,hG0⟩ := hQ.lift P hP.diff hP.maps 0 hb 0 hb h0.symm
  have hFG : EqOn (G ∘ F) id (ball (0:ℂ) 1) :=
    hQ.lift_unique (hG.comp hF hFm) differentiableOn_id (hGm.comp hFm)
      (fun z hz=>by rw [Function.comp_apply,id_eq,hGe _ (hFm hz),hFe z hz]) hb (by simp [hF0,hG0])
  have hFn : ∀ z∈ball (0:ℂ) 1,‖F z‖≤‖z‖ := fun z hz=>
    norm_le_norm_of_mapsTo_ball hF (fun z hz'=>mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 (hFm hz')).le) hF0 (mem_ball_zero_iff.1 hz)
  have hGn : ∀ z∈ball (0:ℂ) 1,‖G z‖≤‖z‖ := fun z hz=>
    norm_le_norm_of_mapsTo_ball hG (fun z hz'=>mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 (hGm hz')).le) hG0 (mem_ball_zero_iff.1 hz)
  have hnorm : ∀ z∈ball (0:ℂ) 1,‖F z‖=‖z‖ := by
    intro z hz
    apply le_antisymm (hFn z hz)
    have he : G (F z)=z := hFG hz
    calc ‖z‖=‖G (F z)‖ := by rw [he]
      _≤‖F z‖ := hGn _ (hFm hz)
  let a : ℂ := 1/2
  have ha : a∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (by norm_num [a])
  let η := dslope F 0 a
  have hη : ‖η‖=1 := by
    unfold η
    rw [dslope_of_ne _ (by norm_num [a]),slope_def_field,hF0,sub_zero,sub_zero,norm_div,hnorm a ha,div_self]
    norm_num [a]
  have hAff := affine_of_mapsTo_ball_of_norm_dslope_eq_div (R₁:=1) (R₂:=1) hF
    (fun z hz=>by rw [hF0];exact ball_subset_closedBall (hFm hz)) ha (show ‖η‖=(1:ℝ)/1 by rw [hη,div_one])
  refine ⟨η,hη,fun z hz=>?_⟩
  have he := hAff hz
  change F z=F 0+(z-0)*η at he
  rw [hF0,sub_zero,zero_add,mul_comm] at he
  rw [←he,hFe z hz]

/-- Given any true based disk cover and a chosen lift of its origin
through the genuine cusp chart, its normalized half-plane coordinate
has an actual cusp end η and height y=Re(s)/(2π). The first coefficient
of the physical puncture chart is nonzero. -/
theorem actual_based_cusp_chart {E : Set ℂ} {e : ℂ} {P pe : ℂ→ℂ}
    (hP : Univ Eᶜ P) (hpe : CuspChart E e pe) {s : ℂ}
    (hs : 0<s.re) (h0 : pe (Complex.exp (-s))=P 0) :
    ∃ η : ℂ,∃ y : ℝ,∃ B : ℂ→ℂ,‖η‖=1 ∧ 0<y ∧ y=s.re/(2*Real.pi) ∧
      DifferentiableOn ℂ B (ball 0 1) ∧ B 0=e ∧ deriv B 0≠0 ∧
      (∀ z : ℂ,0<z.im→cay η y z∈ball (0:ℂ) 1 ∧
        P (cay η y z)=B (Complex.exp (2*(Real.pi:ℂ)*Complex.I*z))) := by
  let Q := fun z : ℂ=>pe (Complex.exp (-hp s z))
  have hQ : Univ Eᶜ Q := hpe.univ hs
  have hQ0 : P 0=Q 0 := by unfold Q;rw [hp_zero,h0]
  obtain ⟨η,hη,hRot⟩ := based_universal_covers_rotation hP hQ hQ0
  let y := s.re/(2*Real.pi)
  have hy : 0<y := by unfold y;positivity
  let ζ := Complex.exp (-Complex.I*s.im)
  have hζ : ‖ζ‖=1 := by unfold ζ;rw [Complex.norm_exp];simp
  have hζ0 : ζ≠0 := Complex.exp_ne_zero _
  let B := fun t : ℂ=>pe (ζ*t)
  have hBm : MapsTo (fun t : ℂ=>ζ*t) (ball 0 1) (ball 0 1) := by
    intro t ht
    rw [mem_ball_zero_iff,norm_mul,hζ,one_mul]
    exact mem_ball_zero_iff.1 ht
  have hB : DifferentiableOn ℂ B (ball 0 1) := hpe.diff.comp (by fun_prop) hBm
  have hB0 : B 0=e := by unfold B;rw [mul_zero,hpe.zero]
  have hBd : deriv B 0≠0 := by
    have he := (hpe.diff.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
    have hh := he.comp_of_eq 0 ((hasDerivAt_id (0:ℂ)).const_mul ζ) (by simp)
    have hder : deriv B 0=deriv pe 0*ζ := by
      have he := hh.deriv
      change deriv B 0=_ at he
      simpa using he
    rw [hder]
    exact mul_ne_zero hpe.deriv_ne hζ0
  refine ⟨η,y,B,hη,hy,rfl,hB,hB0,hBd,?_⟩
  intro z hz
  let w := -(2*(Real.pi:ℂ)*Complex.I)*z+Complex.I*s.im
  have hw : 0<w.re := by
    have hwre : w.re=2*Real.pi*z.im := by unfold w;simp [Complex.add_re,Complex.mul_re,Complex.mul_im]
    rw [hwre];positivity
  have hpi0 := hpi_den hs hw
  have hden : z+Complex.I*y≠0 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.zero_im] at hh
    linarith
  have hyc : (2*(Real.pi:ℂ))*(y:ℂ)=s.re := by unfold y;push_cast;field_simp [Real.pi_ne_zero]
  have hs₁ : s=(s.re:ℂ)+Complex.I*s.im := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have hs₂ : conj s=(s.re:ℂ)-Complex.I*s.im := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have hNum : w-s=-(2*(Real.pi:ℂ)*Complex.I)*(z-Complex.I*y) := by
    unfold w
    calc _=-(2*(Real.pi:ℂ)*Complex.I)*z-(s.re:ℂ) := by linear_combination -hs₁
      _=_ := by rw [←hyc];linear_combination -(2*(Real.pi:ℂ)*(y:ℂ))*I_sq
  have hDen : w+conj s=-(2*(Real.pi:ℂ)*Complex.I)*(z+Complex.I*y) := by
    unfold w
    calc _=-(2*(Real.pi:ℂ)*Complex.I)*z+(s.re:ℂ) := by linear_combination hs₂
      _=_ := by rw [←hyc];linear_combination (2*(Real.pi:ℂ)*(y:ℂ))*I_sq
  have hcoord : hpi s w=(z-Complex.I*y)/(z+Complex.I*y) := by
    rw [hpi,hNum,hDen,mul_div_mul_left _ _ (by simp [Real.pi_ne_zero] : -(2*(Real.pi:ℂ)*Complex.I)≠0)]
  have he : cay η y z=η*hpi s w := by unfold cay;rw [hcoord]
  have hsmall := hpi_lt hs hw
  have hball : hpi s w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 hsmall
  refine ⟨?_,?_⟩
  · rw [he,mem_ball_zero_iff,norm_mul,hη,one_mul];exact hsmall
  · rw [he,hRot _ hball]
    unfold Q B
    rw [hp_hpi hs hw]
    unfold w ζ
    rw [←Complex.exp_add]
    congr 1
    ring

end GeneralMultibrot.UnboundedActualNormalizedCusp
