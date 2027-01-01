/-
Private GeneralMultibrot research development.
Prescribed-lift normalization of a genuine puncture cusp, matching its
specific deck cusp in a based universal disk cover.
-/
module
public import GeneralMultibrot.UnboundedActualNormalizedCusp

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
namespace GeneralMultibrot.UnboundedActualPrescribedCusp
open UnboundedCuspTheory UnboundedActualNormalizedCusp
open UnboundedCenterGeometry (cay)
set_option maxHeartbeats 1500000

/-- Given any true based disk cover and a chosen lift of its origin
through the genuine cusp chart, its normalized half-plane coordinate
has an actual cusp end η and height y=Re(s)/(2π). The first coefficient
of the physical puncture chart is nonzero. -/
theorem actual_based_cusp_chart_with_rotation {E : Set ℂ} {e : ℂ} {P pe : ℂ→ℂ}
    (hP : Univ Eᶜ P) (hpe : CuspChart E e pe) {s : ℂ}
    (hs : 0<s.re) (h0 : pe (Complex.exp (-s))=P 0) :
    ∃ η : ℂ,∃ y : ℝ,∃ B : ℂ→ℂ,‖η‖=1 ∧ 0<y ∧ y=s.re/(2*Real.pi) ∧
      DifferentiableOn ℂ B (ball 0 1) ∧ B 0=e ∧ deriv B 0≠0 ∧
      (∀ t : ℂ,B t=pe (Complex.exp (-Complex.I*s.im)*t)) ∧
      (∀ u∈ball (0:ℂ) 1,P (η*u)=pe (Complex.exp (-hp s u))) ∧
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
  refine ⟨η,y,B,hη,hy,rfl,hB,hB0,hBd,fun _=>rfl,hRot,?_⟩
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


/-- Match the true puncture chart to a specified interior point of the
disk cover, not an unspecified cusp in its deck orbit. -/
theorem actual_prescribed_cusp_chart {E : Set ℂ} {e : ℂ} {P pe : ℂ→ℂ}
    (hP : Univ Eᶜ P) (hpe : CuspChart E e pe) {s₀ a₀ : ℂ}
    (hs₀ : 0<s₀.re) (ha₀ : a₀∈ball (0:ℂ) 1)
    (he₀ : pe (Complex.exp (-s₀))=P a₀) :
    ∃ η : ℂ,∃ y : ℝ,∃ B : ℂ→ℂ,∃ z₀ : ℂ,
      ‖η‖=1 ∧ 0<y ∧
      DifferentiableOn ℂ B (ball 0 1) ∧ B 0=e ∧ deriv B 0≠0 ∧
      0<z₀.im ∧ z₀.im=s₀.re/(2*Real.pi) ∧ cay η y z₀=a₀ ∧
      (∃ ξ : ℂ,‖ξ‖=1 ∧ (∀ t : ℂ, B t=pe (ξ*t)) ∧
        ξ*Complex.exp (2*(Real.pi:ℂ)*Complex.I*z₀)=Complex.exp (-s₀)) ∧
      (∀ z : ℂ,0<z.im→cay η y z∈ball (0:ℂ) 1 ∧
        P (cay η y z)=B (Complex.exp (2*(Real.pi:ℂ)*Complex.I*z))) := by
  let Q := fun z : ℂ=>pe (Complex.exp (-hp s₀ z))
  have hQ : Univ Eᶜ Q := hpe.univ hs₀
  have hb : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
  have hQ0 : Q 0=P a₀ := by unfold Q;rw [hp_zero,he₀]
  obtain ⟨F,hF,hFm,hFe,hF0⟩ := hP.lift Q hQ.diff hQ.maps 0 hb a₀ ha₀ hQ0.symm
  obtain ⟨G,hG,hGm,hGe,hG0⟩ := hQ.lift P hP.diff hP.maps a₀ ha₀ 0 hb hQ0
  have hFG : EqOn (F ∘ G) id (ball (0:ℂ) 1) :=
    hP.lift_unique (hF.comp hG hGm) differentiableOn_id (hFm.comp hGm)
      (fun z hz=>by rw [Function.comp_apply,id_eq,hFe _ (hGm hz),hGe z hz]) ha₀ (by simp [hF0,hG0])
  let s := hp s₀ (G 0)
  have hs : 0<s.re := hp_re hs₀ (mem_ball_zero_iff.1 (hGm hb))
  have hsP : pe (Complex.exp (-s))=P 0 := hGe 0 hb
  obtain ⟨η,y,B,hη,hy,hyEq,hB,hB0,hBd,hBdef,hRot,hPhys⟩ :=
    actual_based_cusp_chart_with_rotation hP hpe hs hsP
  let ψ : ℂ→ℂ := fun z=>hpi s₀ (hp s z)
  have hψm : MapsTo ψ (ball (0:ℂ) 1) (ball (0:ℂ) 1) :=
    fun z hz=>mem_ball_zero_iff.2 (hpi_lt hs₀ (hp_re hs (mem_ball_zero_iff.1 hz)))
  have hψ : DifferentiableOn ℂ ψ (ball 0 1) := by
    intro z hz
    have hw := hp_re hs (mem_ball_zero_iff.1 hz)
    have h1 : DifferentiableAt ℂ (fun w : ℂ=>hpi s₀ w) (hp s z) := by
      unfold hpi
      exact (differentiableAt_id.sub_const _).div (differentiableAt_id.add_const _) (hpi_den hs₀ hw)
    exact (h1.comp z (hasDerivAt_hp s (mem_ball_zero_iff.1 hz)).differentiableAt).differentiableWithinAt
  have hψ0 : ψ 0=G 0 := by unfold ψ s;rw [hp_zero,hpi_hp hs₀ (mem_ball_zero_iff.1 (hGm hb))]
  have hR : DifferentiableOn ℂ (fun z : ℂ=>η*z) (ball 0 1) := by fun_prop
  have hFψ : EqOn (F ∘ ψ) (fun z : ℂ=>η*z) (ball (0:ℂ) 1) := by
    apply hP.lift_unique (hF.comp hψ hψm) hR (hFm.comp hψm) _ hb
    · rw [Function.comp_apply,hψ0,show F (G 0)=0 from hFG hb,mul_zero]
    · intro z hz
      rw [Function.comp_apply,hFe _ (hψm hz),hRot z hz]
      unfold Q ψ
      rw [hp_hpi hs₀ (hp_re hs (mem_ball_zero_iff.1 hz))]
  let z₀ : ℂ := (s₀-Complex.I*s.im)/(-(2*(Real.pi:ℂ)*Complex.I))
  have hz₀Eq : -(2*(Real.pi:ℂ)*Complex.I)*z₀+Complex.I*s.im=s₀ := by
    unfold z₀
    have hn : -(2*(Real.pi:ℂ)*Complex.I)≠0 := by simp [Real.pi_ne_zero]
    field_simp
    <;> ring
  have hz₀Im : z₀.im=s₀.re/(2*Real.pi) := by
    have h := congrArg Complex.re hz₀Eq
    simp [Complex.add_re,Complex.mul_re,Complex.mul_im] at h
    apply (eq_div_iff (by positivity : (2*Real.pi)≠0)).2
    linarith
  have hz₀ : 0<z₀.im := by rw [hz₀Im];positivity
  have hu : hpi s s₀∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (hpi_lt hs hs₀)
  have hψu : ψ (hpi s s₀)=0 := by
    unfold ψ
    rw [hp_hpi hs hs₀]
    unfold hpi
    simp
  have hangle : η*hpi s s₀=a₀ := by
    have h := hFψ hu
    change F (ψ (hpi s s₀))=η*hpi s s₀ at h
    rw [hψu,hF0] at h
    exact h.symm
  have hyc : (2*(Real.pi:ℂ))*(y:ℂ)=s.re := by
    rw [hyEq];push_cast;field_simp [Real.pi_ne_zero]
  have hs₁ : s=(s.re:ℂ)+Complex.I*s.im := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have hs₂ : conj s=(s.re:ℂ)-Complex.I*s.im := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  have hNum : s₀-s=-(2*(Real.pi:ℂ)*Complex.I)*(z₀-Complex.I*y) := by
    calc _=-(2*(Real.pi:ℂ)*Complex.I)*z₀-(s.re:ℂ) := by linear_combination -hs₁-hz₀Eq
      _=_ := by rw [←hyc];linear_combination -(2*(Real.pi:ℂ)*(y:ℂ))*I_sq
  have hDen : s₀+conj s=-(2*(Real.pi:ℂ)*Complex.I)*(z₀+Complex.I*y) := by
    calc _=-(2*(Real.pi:ℂ)*Complex.I)*z₀+(s.re:ℂ) := by linear_combination hs₂-hz₀Eq
      _=_ := by rw [←hyc];linear_combination (2*(Real.pi:ℂ)*(y:ℂ))*I_sq
  have hcoord : hpi s s₀=(z₀-Complex.I*y)/(z₀+Complex.I*y) := by
    rw [hpi,hNum,hDen,mul_div_mul_left _ _ (by simp [Real.pi_ne_zero] : -(2*(Real.pi:ℂ)*Complex.I)≠0)]
  have hmatch : cay η y z₀=a₀ := by unfold cay;rw [←hcoord,hangle]
  refine ⟨η,y,B,z₀,hη,hy,hB,hB0,hBd,hz₀,hz₀Im,hmatch,?_,hPhys⟩
  -- The normalization theorem gives the actual physical cusp chart; its
  -- rotating phase is recovered by the identity theorem on the unit disk.
  let ξ := Complex.exp (-Complex.I*s.im)
  have hξ : ‖ξ‖=1 := by unfold ξ;rw [Complex.norm_exp];simp
  refine ⟨ξ,hξ,hBdef,?_⟩
  unfold ξ
  rw [←Complex.exp_add]
  congr 1
  linear_combination -hz₀Eq

end GeneralMultibrot.UnboundedActualPrescribedCusp
