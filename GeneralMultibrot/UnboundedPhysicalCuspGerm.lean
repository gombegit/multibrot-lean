/-
Private GeneralMultibrot research development.
Exact local physical cusp inverse in the e-fold root coordinate.
The local order is proved from the actual center phase iterate;
this module supplies the analytic normalization and holomorphic
logarithmic correction without a principal-root discontinuity.
-/
module
public import GeneralMultibrot.UnboundedActualNormalizedCusp
public import GeneralMultibrot.UnboundedCenterPartialOrder
public import GeneralMultibrot.UnboundedSatelliteDescent

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedPhysicalCuspGerm
open UnboundedSatelliteDescent
set_option maxHeartbeats 1500000

/-- Local analytic logarithm at an arbitrary nonzero value. -/
theorem local_log_of_analytic_nonzero {g : ℂ→ℂ} (hg : AnalyticAt ℂ g 0) (hg0 : g 0≠0) :
    ∃ L : ℂ→ℂ,AnalyticAt ℂ L 0 ∧ ∀ᶠ x in 𝓝 (0:ℂ),Complex.exp (L x)=g x := by
  let b := g 0
  let Q := fun x=>g x/b
  have hQ : AnalyticAt ℂ Q 0 := hg.fun_div analyticAt_const hg0
  have hQ0 : Q 0=1 := div_self hg0
  have hLog : AnalyticAt ℂ (Complex.log ∘ Q) 0 :=
    hQ.clog (by rw [hQ0];simp)
  let L := fun x=>Complex.log (Q x)+Complex.log b
  refine ⟨L,hLog.fun_add analyticAt_const,?_⟩
  filter_upwards [hg.continuousAt.tendsto.eventually_ne hg0] with x hx
  have hQne : Q x≠0 := div_ne_zero hx hg0
  unfold L Q
  rw [Complex.exp_add,Complex.exp_log hQne,Complex.exp_log hg0,div_mul_cancel₀ _ hg0]

/-- Normalize a finite-order analytic germ into an invertible power
coordinate, with the exact logarithmic correction. -/
theorem inverse_power_germ {e : ℕ} (he : 0<e) {f : ℂ→ℂ}
    (hf : AnalyticAt ℂ f 0) (horder : analyticOrderAt f 0=(e:ℕ∞)) :
    ∃ X H : ℂ→ℂ,AnalyticAt ℂ X 0 ∧ AnalyticAt ℂ H 0 ∧ X 0=0 ∧
      deriv X 0≠0 ∧
      (∀ᶠ v in 𝓝 (0:ℂ),f (X v)=v^e ∧ X v=v*Complex.exp (2*(Real.pi:ℂ)*Complex.I*H v)) := by
  obtain ⟨K,hK,hK0,hfac⟩ := (hf.analyticOrderAt_eq_natCast).1 horder
  let b := powerRoot e he (K 0)
  have hb : b^e=K 0 := powerRoot_pow e he _
  have hb0 : b≠0 := by
    intro h
    exact hK0 (by rw [h,zero_pow he.ne'] at hb;exact hb.symm)
  let P := fun x : ℂ=>x^e
  have hP : AnalyticAt ℂ P b := analyticAt_id.fun_pow _
  have hPd : deriv P b≠0 := by
    rw [(hasDerivAt_pow e b).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.2 he.ne') (pow_ne_zero _ hb0)
  let B := hP.hasStrictDerivAt.localInverse P (deriv P b) b hPd
  have hB : AnalyticAt ℂ B (K 0) := hb ▸ hP.analyticAt_localInverse hPd
  have hB0 : B (K 0)=b := hb ▸ (hP.hasStrictDerivAt.eventually_left_inverse hPd).self_of_nhds
  have hBpow : ∀ᶠ u in 𝓝 (K 0),(B u)^e=u := hb ▸ hP.hasStrictDerivAt.eventually_right_inverse hPd
  let V := fun t : ℂ=>t*B (K t)
  have hBK : AnalyticAt ℂ (fun t=>B (K t)) 0 := hB.comp hK
  have hV : AnalyticAt ℂ V 0 := analyticAt_id.fun_mul hBK
  have hV0 : V 0=0 := by simp [V]
  have hVd : deriv V 0=b := by
    have h := ((hasDerivAt_id (0:ℂ)).mul hBK.differentiableAt.hasDerivAt).deriv
    change deriv V 0=1*B (K 0)+0*deriv (fun t=>B (K t)) 0 at h
    simpa [hB0] using h
  have hVne : deriv V 0≠0 := hVd ▸ hb0
  have hVpow : ∀ᶠ t in 𝓝 (0:ℂ),(V t)^e=f t := by
    filter_upwards [hfac,hK.continuousAt.tendsto.eventually hBpow] with t h1 h2
    change f t=(t-0)^e•K t at h1
    rw [sub_zero,smul_eq_mul] at h1
    unfold V
    rw [mul_pow,h2,h1]
  let X := hV.hasStrictDerivAt.localInverse V (deriv V 0) 0 hVne
  have hX : AnalyticAt ℂ X 0 := hV0 ▸ hV.analyticAt_localInverse hVne
  have hX0 : X 0=0 := by
    have h : X (V 0)=0 := (hV.hasStrictDerivAt.eventually_left_inverse hVne).self_of_nhds
    rwa [hV0] at h
  have hXd : deriv X 0=(deriv V 0)⁻¹ := by
    have hh : deriv X (V 0)=(deriv V 0)⁻¹ := (hV.hasStrictDerivAt.to_localInverse hVne).hasDerivAt.deriv
    rwa [hV0] at hh
  have hXne : deriv X 0≠0 := by rw [hXd];exact inv_ne_zero hVne
  have hXto : Tendsto X (𝓝 (0:ℂ)) (𝓝 0) := by have h := hX.continuousAt.tendsto;rwa [hX0] at h
  have hVX : ∀ᶠ v in 𝓝 (0:ℂ), V (X v)=v := hV0 ▸ hV.hasStrictDerivAt.eventually_right_inverse hVne
  let g := dslope X 0
  have hg : AnalyticAt ℂ g 0 := hX.dslope 0
  have hg0 : g 0≠0 := by unfold g;rw [dslope_same];exact hXne
  obtain ⟨L,hL,hExp⟩ := local_log_of_analytic_nonzero hg hg0
  let H := fun v=>L v/(2*(Real.pi:ℂ)*Complex.I)
  have hden : (2*(Real.pi:ℂ)*Complex.I)≠0 := by simp [Real.pi_ne_zero]
  refine ⟨X,H,hX,hL.fun_div analyticAt_const hden,hX0,hXne,?_⟩
  filter_upwards [hVX,hXto.eventually hVpow,hExp] with v hx hp he'
  refine ⟨hp.symm.trans (congrArg (fun z : ℂ=>z^e) hx),?_⟩
  rw [show 2*(Real.pi:ℂ)*Complex.I*H v=L v by unfold H;field_simp,he']
  have hh := sub_smul_dslope X 0 v
  rw [hX0,sub_zero,sub_zero,smul_eq_mul] at hh
  exact hh.symm

/-- Given actual holomorphic puncture charts at the two marks, a true
physical map of finite local order e lifts near the cusps to the
inverse expansion in v=exp(2π i z/e). -/
theorem physical_cusp_inverse_germ {e : ℕ} (he : 0<e)
    {F B₀ B₁ : ℂ→ℂ}
    (hF : AnalyticAt ℂ F (B₁ 0))
    (hB₀ : AnalyticAt ℂ B₀ 0) (hB₁ : AnalyticAt ℂ B₁ 0)
    (h₀d : deriv B₀ 0≠0) (h₁d : deriv B₁ 0≠0)
    (hmatch : F (B₁ 0)=B₀ 0)
    (horder : analyticOrderAt (fun z=>F z-F (B₁ 0)) (B₁ 0)=(e:ℕ∞)) :
    ∃ X H : ℂ→ℂ,AnalyticAt ℂ X 0 ∧ AnalyticAt ℂ H 0 ∧ X 0=0 ∧ deriv X 0≠0 ∧
      (∀ᶠ v in 𝓝 (0:ℂ),F (B₁ (X v))=B₀ (v^e) ∧ X v=v*Complex.exp (2*(Real.pi:ℂ)*Complex.I*H v)) := by
  let I := hB₀.hasStrictDerivAt.localInverse B₀ (deriv B₀ 0) 0 h₀d
  have hI : AnalyticAt ℂ I (B₀ 0) := hB₀.analyticAt_localInverse h₀d
  have hI0 : I (B₀ 0)=0 := (hB₀.hasStrictDerivAt.eventually_left_inverse h₀d).self_of_nhds
  have hId : deriv I (B₀ 0)≠0 := by
    rw [(hB₀.hasStrictDerivAt.to_localInverse h₀d).hasDerivAt.deriv]
    exact inv_ne_zero h₀d
  let G := F ∘ B₁
  let L := I ∘ G
  have hG : AnalyticAt ℂ G 0 := hF.comp hB₁
  have hG0 : G 0=B₀ 0 := hmatch
  have hL : AnalyticAt ℂ L 0 := hI.comp_of_eq hG hG0
  have hL0 : L 0=0 := by unfold L;rw [Function.comp_apply,hG0,hI0]
  have hGord : analyticOrderAt (fun t=>G t-G 0) 0=(e:ℕ∞) := by
    have hh := (show AnalyticAt ℂ (fun z=>F z-F (B₁ 0)) (B₁ 0) from hF.fun_sub analyticAt_const).analyticOrderAt_comp hB₁
    rw [horder,hB₁.analyticOrderAt_sub_eq_one_of_deriv_ne_zero h₁d] at hh
    change analyticOrderAt (fun t=>G t-G 0) 0=_ at hh
    simpa only [mul_one] using hh
  have hLord : analyticOrderAt L 0=(e:ℕ∞) := by
    have hh := (show AnalyticAt ℂ (fun z=>I z-I (G 0)) (G 0) from (hG0.symm ▸ hI).sub analyticAt_const).analyticOrderAt_comp hG
    have hIord : analyticOrderAt (fun z=>I z-I (G 0)) (G 0)=1 := by
      rw [hG0]
      exact hI.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hId
    rw [hIord,hGord,one_mul] at hh
    have heq : (fun z=>I z-I (G 0))∘G=L := by funext t;unfold L;rw [Function.comp_apply,Function.comp_apply,hG0,hI0,sub_zero]
    rwa [heq] at hh
  obtain ⟨X,H,hX,hH,hX0,hXd,hData⟩ := inverse_power_germ he hL hLord
  have hXto : Tendsto X (𝓝 (0:ℂ)) (𝓝 0) := by have hh := hX.continuousAt.tendsto;rwa [hX0] at hh
  have hGI : Tendsto (fun v=>G (X v)) (𝓝 (0:ℂ)) (𝓝 (B₀ 0)) := by rw [←hG0];exact hG.continuousAt.tendsto.comp hXto
  have hRight : ∀ᶠ z in 𝓝 (B₀ 0),B₀ (I z)=z := hB₀.hasStrictDerivAt.eventually_right_inverse h₀d
  refine ⟨X,H,hX,hH,hX0,hXd,?_⟩
  filter_upwards [hData,hGI.eventually hRight] with v hData hEq
  have hL' : I (G (X v))=v^e := hData.1
  rw [hL'] at hEq
  exact ⟨hEq.symm,hData.2⟩

end GeneralMultibrot.UnboundedPhysicalCuspGerm
