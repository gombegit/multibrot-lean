/- Reconstructed real Jacobian sheet-area and normalized finite-time
QR pullback metric law. No arbitrary degree multiplier or path measure
is assumed. This rewritten recovery requires fresh validation. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRealMetric
public import GeneralMultibrot.HolomorphicImmersionArea
public import GeneralMultibrot.FoliatedRectangleFlow
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePseudoRealMetric
open GeneralMultibrot.HolomorphicImmersionArea GeneralMultibrot.LocalPathWidthTransfer
open GeneralMultibrot.GaloisMeasure GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.ActualPrimitivePseudoNormalizedMeasure
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

theorem realJacobianDensity_measurable (g:ℂ→ℂ):Measurable (realJacobianDensity g):=
  (continuous_abs.measurable.comp (((ContinuousLinearMap.continuous_det (𝕜:=ℝ) (E:=ℂ)).measurable.comp
    (measurable_fderiv ℝ g)))).ennreal_ofReal

theorem real_sheet_area_eq_jacobian {U:Set ℂ}[PolishSpace U](hU:IsOpen U)
    {g:ℂ→ℂ}(hG:DifferentiableOn ℝ g U)
    (hp:Continuous (fun z:U=>g z))(hl:locallyInjective (fun z:U=>g z)):
    localArea hp hl volume=(physicalArea U).withDensity (fun z=>realJacobianDensity g z):=by
  let p:U→ℂ:=fun z=>g z
  let D:U→ℝ≥0∞:=fun z=>realJacobianDensity g z
  have hD:Measurable D:=(realJacobianDensity_measurable g).comp measurable_subtype_coe
  ext S hS
  rw[localArea_apply hp hl volume hS,withDensity_apply D hS]
  obtain ⟨T,hT,hdis,hall,hinj⟩:=exists_pieces hl
  have hsT(i:ℕ):MeasurableSet (S∩T i):=hS.inter (hT i)
  have hJ(i:ℕ):MeasurableSet (p '' (S∩T i)):=
    (hsT i).image_of_continuousOn_injOn hp.continuousOn ((hinj i).mono inter_subset_right)
  have hsum:(fun b:ℂ=>((S∩p⁻¹'{b}).encard:ℝ≥0∞))=
      fun b=>∑'i,(p '' (S∩T i)).indicator 1 b:=
    funext (encard_eq_tsum hp hT hdis hall hinj hS)
  change (∫⁻b,((S∩p⁻¹'{b}).encard:ℝ≥0∞))=∫⁻z in S,D z ∂physicalArea U
  rw[hsum,lintegral_tsum (fun i=>(measurable_one.indicator (hJ i)).aemeasurable)]
  have hpart:S=⋃i,S∩T i:=by rw[←inter_iUnion,hall,inter_univ]
  have hpair:Pairwise (Disjoint on fun i=>S∩T i):=
    fun i j hij=>(hdis hij).mono inter_subset_right inter_subset_right
  conv_rhs => rw[hpart,lintegral_iUnion hsT hpair]
  apply tsum_congr
  intro i
  change (∫⁻b,(p '' (S∩T i)).indicator (fun _=>(1:ℝ≥0∞)) b)=_
  rw[lintegral_indicator_const (hJ i),one_mul]
  change volume (p '' (S∩T i))=∫⁻z in S∩T i,realJacobianDensity g z ∂(volume.comap Subtype.val)
  rw[setLIntegral_subtype hU.measurableSet]
  let E:Set ℂ:=Subtype.val '' (S∩T i)
  have hE:MeasurableSet E:=(MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.2 (hsT i)
  have hEsub:E⊆U:=by rintro _ ⟨w,hw,rfl⟩;exact w.2
  have he:p '' (S∩T i)=g '' E:=by
    change (g∘Subtype.val) '' (S∩T i)=g '' (Subtype.val '' (S∩T i))
    rw[Set.image_image];rfl
  have hinjE:InjOn g E:=by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ he
    exact congrArg Subtype.val (hinj i hx.2 hy.2 he)
  rw[he]
  exact (actual_real_jacobian_area hE (fun z hz=>hG.differentiableAt (hU.mem_nhds (hEsub hz))) hinjE).symm

/-- For a smooth physical map with at most D actual local fibers,
pulling a measurable metric back through the full real derivative
costs at most κD times its Euclidean area. -/
theorem actual_QR_pullback_metric_area {U:Set ℂ}[PolishSpace U](hU:IsOpen U)
    {g:ℂ→ℂ}(hG:DifferentiableOn ℝ g U)
    (hp:Continuous (fun z:U=>g z))(hl:locallyInjective (fun z:U=>g z))
    {κ:ℝ}(hκ:0≤κ)(hQR:∀z∈U,QR κ (fderiv ℝ g z))
    (D:ℕ)(hD:∀y:ℂ,((fun z:U=>g z)⁻¹'{y}).encard≤D)
    (ρ:ℂ→ℝ≥0∞)(hρ:Measurable ρ):
    ∫⁻z:U,(‖fderiv ℝ g z‖ₑ*ρ (g z))^2 ∂physicalArea U
      ≤ENNReal.ofReal κ*(D:ℝ≥0∞)*∫⁻y,ρ y^2:=by
  let p:U→ℂ:=fun z=>g z
  let J:U→ℝ≥0∞:=fun z=>realJacobianDensity g z
  have hJ:Measurable J:=(realJacobianDensity_measurable g).comp measurable_subtype_coe
  have hρP:Measurable (fun z:U=>(ρ (p z))^2):=(hρ.comp hp.measurable).pow_const 2
  have hMap:=map_localArea_le hp hl (volume:Measure ℂ) D hD
  have hArea:(∫⁻z:U,J z*(ρ (p z))^2 ∂physicalArea U)≤(D:ℝ≥0∞)*∫⁻y,ρ y^2:=by
    calc
      (∫⁻z:U,J z*(ρ (p z))^2 ∂physicalArea U)=
          ∫⁻z:U,(ρ (p z))^2 ∂((physicalArea U).withDensity J):=by
        symm
        simpa only[Pi.mul_apply] using
          (lintegral_withDensity_eq_lintegral_mul (physicalArea U) hJ hρP)
      _=∫⁻z:U,(ρ (p z))^2 ∂localArea hp hl volume:=by
        rw[real_sheet_area_eq_jacobian hU hG hp hl]
      _=∫⁻y:ℂ,ρ y^2 ∂Measure.map p (localArea hp hl volume):=by
        rw[lintegral_map (hρ.pow_const 2) hp.measurable]
      _≤∫⁻y:ℂ,ρ y^2 ∂((D:ℝ≥0∞) • volume):=lintegral_mono' hMap le_rfl
      _=_:=by rw[lintegral_smul_measure,smul_eq_mul]
  calc
    _≤∫⁻z:U,ENNReal.ofReal κ*(J z*(ρ (p z))^2) ∂physicalArea U:=by
      apply lintegral_mono
      intro z
      change (‖fderiv ℝ g z‖ₑ*ρ (g z))^2≤ENNReal.ofReal κ*(J z*(ρ (p z))^2)
      rw[mul_pow,←mul_assoc]
      gcongr
      exact actual_qr_norm_sq_le_jacobian hκ (hQR z z.2)
    _=ENNReal.ofReal κ*∫⁻z:U,J z*(ρ (p z))^2 ∂physicalArea U:=by
      rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _≤_:=by rw[mul_assoc];gcongr

/-- One global normalized physical area cancels the uniform finite QR
horizon budget Λ. Actual speed and density remain unchanged. -/
theorem actual_normalized_QR_pullback_area {U:Set ℂ}[PolishSpace U](hU:IsOpen U)
    {g:ℂ→ℂ}(hG:DifferentiableOn ℝ g U)
    (hp:Continuous (fun z:U=>g z))(hl:locallyInjective (fun z:U=>g z))
    {Λ:ℝ}(hΛ:0<Λ)(hQR:∀z∈U,QR Λ (fderiv ℝ g z))
    (D:ℕ)(hD:∀y:ℂ,((fun z:U=>g z)⁻¹'{y}).encard≤D)
    (ρ:ℂ→ℝ≥0∞)(hρ:Measurable ρ):
    ∫⁻z:U,(‖fderiv ℝ g z‖ₑ*ρ (g z))^2 ∂((ENNReal.ofReal Λ)⁻¹ • physicalArea U)
      ≤(D:ℝ≥0∞)*∫⁻y,ρ y^2:=by
  rw[lintegral_smul_measure,smul_eq_mul]
  calc
    _≤(ENNReal.ofReal Λ)⁻¹*(ENNReal.ofReal Λ*(D:ℝ≥0∞)*∫⁻y,ρ y^2):=by
      gcongr
      exact actual_QR_pullback_metric_area hU hG hp hl hΛ.le hQR D hD ρ hρ
    _=_:=by rw[←mul_assoc,←mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hΛ).ne' ENNReal.ofReal_ne_top,one_mul]

/-- Exact canonical Flow positions and speeds are retained under area
normalization; only the area coefficient changes. -/
def normalized_flow {A B:Type*}[MeasurableSpace A][MeasurableSpace B]
    {μ:Measure A}{ν:Measure B}{κ:ℝ≥0∞}(F:Flow μ ν κ)
    {Λ:ℝ≥0∞}(hΛ:Λ≠0)(hΛt:Λ≠∞):Flow μ (Λ⁻¹ • ν) (κ*Λ) where
  pos:=F.pos
  speed:=F.speed
  pos_meas:=F.pos_meas
  speed_meas:=F.speed_meas
  area_le:=fun S hS=>by
    rw[Measure.smul_apply,smul_eq_mul, mul_assoc,←mul_assoc Λ,ENNReal.mul_inv_cancel hΛ hΛt,one_mul]
    exact F.area_le S hS

theorem actual_normalized_flow_length {A B:Type*}[MeasurableSpace A][MeasurableSpace B]
    {μ:Measure A}{ν:Measure B}{κ:ℝ≥0∞}(F:Flow μ ν κ)
    {Λ:ℝ≥0∞}(hΛ:Λ≠0)(hΛt:Λ≠∞)(ρ:B→ℝ≥0∞)(a:A)(J:Set ℝ):
    (normalized_flow F hΛ hΛt).len ρ a J=F.len ρ a J:=rfl

end GeneralMultibrot.ActualPrimitivePseudoNormalizedMeasure
