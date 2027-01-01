/- Actual round descent of a specified degree-one signed QC strip
coordinate. The branch of the logarithm is re-lifted locally at each
point, so the cut in principal log never introduces a discontinuity.
The literal Wirtinger ratio is preserved, not just an unspecified
global extension dilatation. -/
module
public import GeneralMultibrot.ActualPrimitiveCoverLocalQCGerms
public import GeneralMultibrot.ActualAnnularInterpolationMap
public import GeneralMultibrot.ActualPrimitiveQRPointwiseRatio
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Complex MeasureTheory
open scoped ComplexConjugate
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.BoundedLocalBranches GeneralMultibrot.ActualClosedAnnularQuotient
open GeneralMultibrot.ActualAnnularInterpolationMap
open GeneralMultibrot.ActualPrimitiveCoverLocalQCGerms GeneralMultibrot.RigidityBeltrami
namespace GeneralMultibrot.ActualPrimitiveRoundQCDescent
set_option maxHeartbeats 2800000

/-- Direct pointwise form of the conformal sandwich calculation. -/
theorem actual_pointwise_conformal_ratio {A B G:ℂ→ℂ}{z:ℂ}
    (hA:DifferentiableAt ℂ A z) (hB:DifferentiableAt ℂ B (G (A z)))
    (hG:DifferentiableAt ℝ G (A z)) (hAz:deriv A z≠0) (hBz:deriv B (G (A z))≠0)
    (hGz:dz G (A z)≠0):
    DifferentiableAt ℝ (B ∘ G ∘ A) z∧dz (B ∘ G ∘ A) z≠0∧
      ‖dzbar (B ∘ G ∘ A) z/dz (B ∘ G ∘ A) z‖=‖dzbar G (A z)/dz G (A z)‖:=by
  have hAr:=hA.restrictScalars ℝ
  have hBr:=hB.restrictScalars ℝ
  obtain ⟨e₁,e₂⟩:=wirtinger_comp (F:=G) (G:=A) hG hAr
  simp only[dz_eq_deriv_of_differentiableAt_complex hA,
    dzbar_eq_zero_of_differentiableAt_complex hA,map_zero,mul_zero,add_zero,zero_add] at e₁ e₂
  have hGA:DifferentiableAt ℝ (G ∘ A) z:=hG.comp z hAr
  obtain ⟨e₃,e₄⟩:=wirtinger_comp (F:=B) (G:=G ∘ A) hBr hGA
  simp only[Function.comp_apply,dz_eq_deriv_of_differentiableAt_complex hB,
    dzbar_eq_zero_of_differentiableAt_complex hB,zero_mul,add_zero] at e₃ e₄
  change dz (B ∘ G ∘ A) z=deriv B (G (A z))*dz (G ∘ A) z at e₃
  change dzbar (B ∘ G ∘ A) z=deriv B (G (A z))*dzbar (G ∘ A) z at e₄
  change dz (G ∘ A) z=_ at e₁
  change dzbar (G ∘ A) z=_ at e₂
  rw[e₁] at e₃
  rw[e₂] at e₄
  refine ⟨hBr.comp z hGA,by rw[e₃];exact mul_ne_zero hBz (mul_ne_zero hGz hAz),?_⟩
  rw[e₃,e₄,norm_div,norm_div,norm_mul,norm_mul,norm_mul,norm_mul,norm_conj]
  field_simp[norm_ne_zero_iff.2 hAz,norm_ne_zero_iff.2 hBz,norm_ne_zero_iff.2 hGz] <;> ring

/-- A specified deck-compatible map descends to the actual round
annulus with literal low-end control, local globalizable QC germs,
and the exact ratio bound on this annulus. -/
theorem actual_QC_strip_round_descent {h k κ:ℝ}(hh:0<h) (hk:0<k)
    {T:ℂ→ℂ}(hTc:ContinuousOn T (verticalStrip h))
    (hTm:MapsTo T (verticalStrip h) (verticalStrip k))
    {e:ℤ}(hDeck:∀z∈verticalStrip h,∀n:ℤ,T (z+(n:ℂ)*I)=T z+((e*n:ℤ):ℂ)*I)
    (hLow:∀ε>0,∃δ>0,∀z∈verticalStrip h,z.re<δ→(T z).re<ε)
    (hLoc:∀z∈verticalStrip h,HasLocalQC T z)
    (hRatio:∀z∈verticalStrip h,DifferentiableAt ℝ T z∧dz T z≠0∧
      ‖dzbar T z/dz T z‖≤κ):
    ∃G:ℂ→ℂ,MapsTo G (roundAnnulus h) (roundAnnulus k)∧
      (∀z∈verticalStrip h,G (annularExp z)=annularExp (T z))∧
      (∀ε>0,∃R>1,∀w∈roundAnnulus h,‖w‖<R→‖G w‖<Real.exp ε)∧
      (∀w∈roundAnnulus h,HasLocalQC G w)∧
      (∀w∈roundAnnulus h,DifferentiableAt ℝ G w∧dz G w≠0∧
        ‖dzbar G w/dz G w‖≤κ):=by
  let G:=annularExp ∘ T ∘ normalizedLog
  have hFormula:∀z∈verticalStrip h,G (annularExp z)=annularExp (T z):=by
    intro z hz
    have hw:annularExp z∈roundAnnulus h:=annularExp_maps hz
    let u:=normalizedLog (annularExp z)
    have hu:u∈verticalStrip h:=normalizedLog_open hw
    have he:annularExp u=annularExp z:=annularExp_normalizedLog
      (norm_pos_iff.1 (zero_lt_one.trans hw.1))
    obtain ⟨n,hn⟩:=annularExp_eq_imp_deck he
    change annularExp (T u)=annularExp (T z)
    conv_rhs=>rw[hn,hDeck _ hu n]
    exact (strip_period_int (fun w _=>annularExp_period w) (hTm hu) (e*n)).symm
  have hGm:MapsTo G (roundAnnulus h) (roundAnnulus k):=fun w hw=>annularExp_maps (hTm (normalizedLog_open hw))
  have hGLow:∀ε>0,∃R>1,∀w∈roundAnnulus h,‖w‖<R→‖G w‖<Real.exp ε:=by
    intro ε hε
    obtain ⟨δ,hδ,hL⟩:=hLow (ε/(2*Real.pi)) (by positivity)
    let R:=Real.exp (2*Real.pi*δ)
    refine ⟨R,Real.one_lt_exp_iff.2 (by positivity),?_⟩
    intro w hw hwR
    let z:=normalizedLog w
    have hz:z∈verticalStrip h:=normalizedLog_open hw
    have he:annularExp z=w:=annularExp_normalizedLog (norm_pos_iff.1 (zero_lt_one.trans hw.1))
    have hNorm (s:ℂ):‖annularExp s‖=Real.exp (2*Real.pi*s.re):=by simp[annularExp,Complex.norm_exp]
    have hzδ:z.re<δ:=by
      rw[←he,hNorm,show R=Real.exp (2*Real.pi*δ) from rfl,Real.exp_lt_exp] at hwR
      exact (mul_lt_mul_iff_right₀ (by positivity:0<2*Real.pi)).1 hwR
    rw[←he,hFormula _ hz,hNorm,Real.exp_lt_exp]
    simpa[mul_comm] using (lt_div_iff₀ (by positivity:0<2*Real.pi)).1 (hL z hz hzδ)
  have hExpD:Differentiable ℂ annularExp:=fun z=>(annularExp_deriv z).differentiableAt
  have hExpLoc:∀z:ℂ,HasLocalQC annularExp z:=fun z=>
    actual_holomorphic_local_QC isOpen_univ hExpD.differentiableOn (mem_univ z) (annularExp_deriv_ne z)
  refine ⟨G,hGm,hFormula,hGLow,?_,?_⟩
  all_goals
    intro w hw
    let z:=normalizedLog w
    have hz:z∈verticalStrip h:=normalizedLog_open hw
    have hw0:w≠0:=norm_pos_iff.1 (zero_lt_one.trans hw.1)
    have hEw:annularExp z=w:=annularExp_normalizedLog hw0
    let L:ℂ→ℂ:=fun v=>z+Complex.log (v/w)/(2*(Real.pi:ℂ))
    have hLw:L w=z:=by simp[L,hw0]
    have hRatio1:Tendsto (fun v:ℂ=>v/w) (𝓝 w) (𝓝 1):=by
      have ht:Tendsto (fun v:ℂ=>v/w) (𝓝 w) (𝓝 (w/w)):=(continuous_id.div_const w).continuousAt.tendsto
      rwa[div_self hw0] at ht
    have hLnear:Tendsto L (𝓝 w) (𝓝 z):=by
      simpa[L,Function.comp_def] using tendsto_const_nhds.add
        (((continuousAt_clog one_mem_slitPlane).tendsto.comp hRatio1).div_const (2*(Real.pi:ℂ)))
    have hLc:ContinuousAt L w:=by rw[ContinuousAt,hLw];exact hLnear
    have hLslit:∀ᶠ v in 𝓝 w,v/w∈slitPlane:=hRatio1.eventually (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
    have hLE:(annularExp ∘ L)=ᶠ[𝓝 w]id:=by
      filter_upwards[hLslit] with v hv
      change annularExp (z+Complex.log (v/w)/(2*(Real.pi:ℂ)))=v
      have hπ:(2*(Real.pi:ℂ))≠0:=by exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
      unfold annularExp
      rw[mul_add,exp_add,show 2*(Real.pi:ℂ)*(Complex.log (v/w)/(2*(Real.pi:ℂ)))=Complex.log (v/w) by field_simp,
        exp_log (slitPlane_ne_zero hv),show exp (2*(Real.pi:ℂ)*z)=w from hEw]
      field_simp
    have hGe:(annularExp ∘ T ∘ L)=ᶠ[𝓝 w]G:=by
      filter_upwards[hLnear.eventually ((strip_open h).mem_nhds hz),hLE] with v hv he
      change annularExp (T (L v))=G v
      change annularExp (L v)=v at he
      rw[←hFormula _ hv,he]
    have hLd:DifferentiableAt ℂ L w:=by
      unfold L
      exact (differentiableAt_const z).add (((differentiableAt_id.div_const w).clog
        (by simpa[hw0] using one_mem_slitPlane)).div_const _)
    have hLdn:deriv L w≠0:=by
      intro hn
      have hh:=((hExpD (L w)).hasDerivAt.comp _ hLd.hasDerivAt).congr_of_eventuallyEq hLE.symm
      have he:=hh.unique (hasDerivAt_id w)
      rw[hn,mul_zero] at he
      exact zero_ne_one he
    have hTd:=hRatio z hz
  · obtain ⟨b,hb⟩:=GeneralMultibrot.RigidityLocalQC.qc_affine one_ne_zero 0
    have hid:HasLocalQC (id:ℂ→ℂ) w:=⟨fun z=>1*z+0,b,hb,Eventually.of_forall (by intro;simp)⟩
    have hLg:HasLocalQC L w:=actual_local_QC_lift hLc (hLw.symm▸hExpLoc z) hid hLE
    have hTLoc:=actual_local_QC_comp hLc hLg (hLw.symm▸hLoc z hz)
    have hTc':ContinuousAt T (L w):=hLw.symm▸hTc.continuousAt ((strip_open h).mem_nhds hz)
    have hCom:ContinuousAt (T ∘ L) w:=hTc'.comp hLc
    obtain ⟨g,b,hg,hEq⟩:=actual_local_QC_comp hCom hTLoc (hExpLoc (T (L w)))
    exact ⟨g,b,hg,hEq.trans hGe⟩
  · have hTd':DifferentiableAt ℝ T (L w):=hLw.symm▸hTd.1
    have hTz:dz T (L w)≠0:=hLw.symm▸hTd.2.1
    obtain ⟨hGd,hGz,hGq⟩:=actual_pointwise_conformal_ratio hLd (hExpD _) hTd' hLdn
      (annularExp_deriv_ne _) hTz
    have hD:=hGe.fderiv_eq (𝕜:=ℝ)
    have hdz:dz (annularExp ∘ T ∘ L) w=dz G w:=by unfold dz;rw[hD]
    have hdb:dzbar (annularExp ∘ T ∘ L) w=dzbar G w:=by unfold dzbar;rw[hD]
    exact ⟨hGd.congr_of_eventuallyEq hGe.symm,hdz▸hGz,
      by rw[←hdz,←hdb,hGq,hLw];exact hTd.2.2⟩

end GeneralMultibrot.ActualPrimitiveRoundQCDescent
