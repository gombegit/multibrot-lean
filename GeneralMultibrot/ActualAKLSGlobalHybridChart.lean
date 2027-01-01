/- Actual global normalized quasiconformal extension of a true hybrid
coordinate on a neighborhood of the compact little filled set. The
extension retains the principal slope at infinity and the actual
return conjugacy on a smaller open neighborhood. -/
module
public import GeneralMultibrot.ActualAKLSNormalizedStraightening
public import GeneralMultibrot.ActualCommonMarkedInversePhaseSets
public import GeneralMultibrot.ActualGRExteriorGreenCollar

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open GeneralMultibrot GeneralMultibrot.ActualAnalyticDiskQCExtension
open GeneralMultibrot.ActualGRExteriorGreenCollar GeneralMultibrot.RigidityLocalQC
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualHybridRepellingInfiniteTransfer GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualAKLSNormalizedStraightening
namespace GeneralMultibrot.ActualAKLSGlobalHybridChart
set_option maxHeartbeats 3200000

/-- Extend a genuine normalized local hybrid chart, with its correct
orientation and affine asymptotic slope, not an arbitrary homeomorphism
chosen from the abstract little-return record. -/
theorem actual_globalize_normalized_chart {K V:Set ℂ}
    (hK:IsCompact K)(hKn:K.Nonempty)(hKV:K⊆V)(hVo:IsOpen V)(hVb:Bornology.IsBounded V)
    {ψ J:ℂ→ℂ}(hψd:DifferentiableOn ℂ ψ V)(hψb:BijOn ψ V (ball (0:ℂ) 1))
    {E:ℂ≃ₜℂ}{b:NoWanderingDomains.BeltramiCoeff}(hE:NoWanderingDomains.IsQCAnalytic E b)
    {α u:ℂ}(hα:α ≠ 0)(hForm:∀z∈V,J z=α*(E (ψ z)-u))
    (hEn:Tendsto (fun z:ℂ=>E z-z) (cobounded ℂ) (𝓝 0)):
    ∃ J':ℂ→ℂ,∃ b':NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic J' b' ∧
      Tendsto (fun z:ℂ=>J' z/z) (cobounded ℂ) (𝓝 α) ∧
      ∃ W:Set ℂ,IsOpen W ∧ K⊆W ∧ W⊆V ∧ EqOn J' J W:=by
  let φ:=Function.invFunOn ψ V
  have hφd:DifferentiableOn ℂ φ (ball (0:ℂ) 1):=by
    have h:=DifferentiableOn.invFunOn hψd hVo hψb.injOn
    rwa [hψb.image_eq] at h
  have hφb:BijOn φ (ball (0:ℂ) 1) V:=hψb.symm hψb.invOn_invFunOn.symm
  obtain ⟨v,hv,hmax⟩:=hK.exists_isMaxOn hKn (hψd.continuousOn.norm.mono hKV)
  let s:ℝ:=(‖ψ v‖+1)/2
  have hvNorm:‖ψ v‖<1:=mem_ball_zero_iff.1 (hψb.mapsTo (hKV hv))
  have hs:0<s:=by dsimp [s];linarith [norm_nonneg (ψ v)]
  have hs₁:s<1:=by dsimp [s];linarith
  have hSmall(z:ℂ)(hz:z∈K):‖ψ z‖<s:=by
    have h:=hmax hz
    dsimp [s]
    change ‖ψ z‖≤‖ψ v‖ at h
    linarith
  let r:ℝ:=(1+s⁻¹)/2
  have hr:1<r:=by dsimp [r];linarith [(one_lt_inv₀ hs).2 hs₁]
  have hsr:s*r<1:=by
    dsimp [r]
    have he:s*((1+s⁻¹)/2)=(s+1)/2:=by field_simp [hs.ne'] <;> ring
    rw [he];linarith
  let m:ℂ→ℂ:=fun z=>φ ((s:ℂ)*z)
  have hsC:(s:ℂ) ≠ 0:=by exact_mod_cast hs.ne'
  have hScale:MapsTo (fun z:ℂ=>(s:ℂ)*z) (ball (0:ℂ) r) (ball 0 1):=by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,norm_real,Real.norm_of_nonneg hs.le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) hs).trans hsr
  have hm:DifferentiableOn ℂ m (ball (0:ℂ) r):=
    hφd.comp ((differentiableOn_const (s:ℂ)).mul differentiableOn_id) hScale
  have hmi:InjOn m (ball (0:ℂ) r):=fun z hz w hw he=>
    mul_left_cancel₀ hsC (hφb.injOn (hScale hz) (hScale hw) he)
  obtain ⟨R,hR⟩:=hVb.subset_ball (0:ℂ)
  let ρ:=max (s+1) R
  have hρ:s<ρ:=(lt_add_one s).trans_le (le_max_left _ _)
  have hmap:MapsTo m (ball (0:ℂ) r) (ball 0 ρ):=fun z hz=>
    ball_subset_ball (le_max_right _ _) (hR (hφb.mapsTo (hScale hz)))
  obtain ⟨Ω,bΩ,hΩ,hΩin,hΩout⟩:=actual_qc_analytic_disk_extension hr hs hρ hm hmi hmap
  let O:=hΩ.1.1.homeomorph Ω
  obtain ⟨bO,hO⟩:=hΩ.inverse_isQCAnalytic
  have hO':NoWanderingDomains.IsQCAnalytic O.symm bO:=hO
  let W:=V∩ψ ⁻¹' ball (0:ℂ) s
  have hWo:IsOpen W:=hψd.continuousOn.isOpen_inter_preimage hVo isOpen_ball
  have hKW:K⊆W:=fun z hz=>⟨hKV hz,mem_ball_zero_iff.2 (hSmall z hz)⟩
  have hEq(z:ℂ)(hz:z∈W):O.symm z=ψ z:=by
    apply O.injective
    rw [O.apply_symm_apply]
    change z=Ω (ψ z)
    rw [hΩin _ (mem_ball_zero_iff.1 hz.2).le]
    change z=φ ((s:ℂ)*(ψ z/(s:ℂ)))
    rw [mul_comm (s:ℂ),div_mul_cancel₀ _ hsC]
    exact (hψb.injOn.leftInvOn_invFunOn hz.1).symm
  let J':ℂ→ℂ:=fun z=>α*(E (O.symm z)-u)
  obtain ⟨bEO,hEO⟩:=qc_comp hE hO'
  obtain ⟨bA,hA⟩:=qc_affine hα (-α*u)
  obtain ⟨b',hJ'⟩:=qc_comp hA hEO
  have hJEq:J'=(fun w:ℂ=>α*w+(-α*u))∘E∘O.symm:=by
    funext z;change α*(E (O.symm z)-u)=α*E (O.symm z)+(-α*u);ring
  have hNear:J'=ᶠ[cobounded ℂ](fun z=>α*(E z-u)):=by
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop ρ] with z hz
    have he:O.symm z=z:=O.injective (by
      rw [O.apply_symm_apply]
      exact (hΩout z hz).symm)
    simp only [J',he]
  have hInf:Tendsto (fun z:ℂ=>J' z/z) (cobounded ℂ) (𝓝 α):=
    (actual_straightened_slope (α:=α) (u:=u) (S:=fun z=>α*(E z-u)) hEn (fun z=>rfl)).congr'
      (hNear.symm.mono fun z hz=>congrArg (fun v:ℂ=>v/z) hz)
  refine ⟨J',b',hJEq.symm ▸ hJ',hInf,W,hWo,hKW,inter_subset_left,?_⟩
  intro z hz
  change α*(E (O.symm z)-u)=J z
  rw [hEq z hz,hForm z hz.1]

/-- A tracked actual return admits a normalized model chart whose
comparison is itself globally QC and has nonzero asymptotic slope.
We retain the already proved exact all-repelling and actual filled-set
properties by shrinking only the conjugacy neighborhood. -/
theorem actual_global_normalized_model_chart_exists {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c:ℂ}(hc:c∈RepellingInfinite d)(T:TrackedReturn d hd c n):
    ∃C:ModelChart T,∃b:NoWanderingDomains.BeltramiCoeff,∃α:ℂ,
      NoWanderingDomains.IsQCAnalytic C.J b ∧ α≠0 ∧
      Tendsto (fun z:ℂ=>C.J z/z) (cobounded ℂ) (𝓝 α):=by
  let L:=T.L
  obtain ⟨a,χ,ha,hχ0,J,V0,hJc,hJi,hVo,hKV,hVU,hConj,hχ,hAE,hOpen,hJV,
    ψ,E,b,α,u,hψd,hψb,hψne,hE,hα,hForm,hμ,hEn⟩:=
    actual_little_return_straightening_normalized hd hn L T.hU T.hVc T.hVb T.hVf T.hSkip T.h0
  have hJ0:J 0=0:=(hχ ⟨0,T.h0⟩).symm.trans hχ0
  have hImg:J '' littleFill L=filledJuliaSet d a:=by
    ext w
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (hχ ⟨z,hz⟩) ▸ (χ ⟨z,hz⟩).2
    · intro hw
      let z:=χ.symm ⟨w,hw⟩
      refine ⟨z,z.2,?_⟩
      rw [←hχ z]
      exact congrArg Subtype.val (χ.apply_symm_apply ⟨w,hw⟩)
  have hKVL:littleFill L⊆L.V:=hKV.trans (hVU.trans (subset_closure.trans L.closureIn))
  have hRep:=actual_straightened_parameter_repellingInfinite hd hn hc ha L T.h0 hJ0 hJc hJi hVo hKV hVU hConj hImg hOpen
  obtain ⟨J',b',hJ',hSlope,W,hWo,hKW,hWV,hEquiv⟩:=
    actual_globalize_normalized_chart (littleFill_isCompact L) ⟨0,T.h0⟩ hKVL L.Vopen T.hVb hψd hψb hE hα hForm hEn
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let V':Set ℂ:=V0∩W∩F⁻¹'W
  have hV'o:IsOpen V':=(hVo.inter hWo).inter (hWo.preimage (return_continuous d c n))
  have hV'K:littleFill L⊆V':=fun z hz=>⟨⟨hKV hz,hKW hz⟩,hKW (littleFill_return_invariant L hz)⟩
  have hV'U:V'⊆L.U:=inter_subset_left.trans (inter_subset_left.trans hVU)
  have hJ'0:J' 0=0:=(hEquiv (hKW T.h0)).trans hJ0
  have hC':∀z∈V',J' (F z)=criticalIter d a (J' z):=by
    intro z hz
    rw [hEquiv hz.2,hEquiv hz.1.2,hConj z hz.1.1]
  have hImg':J' '' littleFill L=filledJuliaSet d a:=
    ((hEquiv.mono hKW).image_eq).trans hImg
  exact ⟨⟨a,hRep,J',V',hJ'0,hJ'.1.1.continuous.continuousOn,hJ'.1.1.injective.injOn,
    hV'o,hV'K,hV'U,hC',hImg',fun Y hYo _=>hJ'.1.1.isOpenMap Y hYo⟩,b',α,hJ',hα,hSlope⟩

end GeneralMultibrot.ActualAKLSGlobalHybridChart
