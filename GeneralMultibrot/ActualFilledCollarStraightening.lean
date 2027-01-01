/-
Private general-degree Multibrot. Straightening the genuine
filled annular cover with a possibly NONINJECTIVE physical
projection. An actual global QC filling Ω is used only inside
and on its actual analytic collar shared with holomorphic P.
Truncate its Beltrami coefficient on a compact inner disk;
the kernel-verified principal MRMT gives E. The true local
quotient Ω∘E⁻¹ is holomorphic where coefficients match, and
E⁻¹ is holomorphic outside the support. The physical
projection on the sewn disk is genuinely locally univalent,
but is NOT assumed globally injective.
-/
module
public import GeneralMultibrot.RigidityLocalQC
public import GeneralMultibrot.ActualPrincipalStraightening

@[expose] public section
open Set Filter Topology Metric Function Complex MeasureTheory Bornology
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.ActualFilledCollarStraightening
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityWeyl
set_option maxHeartbeats 1600000

/-- Local holomorphy of the quotient of two genuine QC maps
whose actual Beltrami coefficients agree only on an open
domain, by actual inverse null transport and QC weak gradient. -/
theorem actual_local_QC_quotient_holomorphic {G:ℂ→ℂ}{E:ℂ≃ₜℂ}
    {bG bE:NoWanderingDomains.BeltramiCoeff}
    (hG:NoWanderingDomains.IsQCAnalytic G bG)
    (hE:NoWanderingDomains.IsQCAnalytic E bE)
    {U:Set ℂ}(hU:IsOpen U)
    (hSame:∀ᵐ z ∂volume,z∈U→bG.μ z=bE.μ z) :
    DifferentiableOn ℂ (G∘E.symm) (E '' U) := by
  have hhomeo:hE.1.1.homeomorph (⇑E)=E:=by
    ext z;exact IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨bI,hI⟩:=hE.inverse_isQCAnalytic
  rw [hhomeo] at hI
  obtain ⟨bQ,hQ⟩:=qc_comp hG hI
  have hGoodE:=GeneralMultibrot.RigidityMRMT.qc_good_differential hE
  have hGood:∀ᵐ z ∂volume,z∈U→DifferentiableAt ℂ (G∘E.symm) (E z):=by
    filter_upwards [hGoodE,hG.ae_differentiableAt,hG.2.2,hSame] with z hE' hG' hGμ hEq hz
    obtain ⟨he,hei,he0,hlt,heμ⟩:=hE'
    exact holomorphic_quotient_at hG' he hei he0 hlt (by rw [←hEq hz];exact hGμ) heμ
  have hAE:∀ᵐ w ∂volume,w∈E '' U→DifferentiableAt ℂ (G∘E.symm) w := by
    filter_upwards [ae_inverse_of_null_image E (GeneralMultibrot.RigidityMRMT.qc_image_null hE) hGood] with w hw hwU
    obtain ⟨z,hz,rfl⟩:=hwU
    simpa only [E.symm_apply_apply] using hw (by simpa only [E.symm_apply_apply] using hz)
  have hOpen:IsOpen (E '' U):=E.isOpenMap _ hU
  have hWeak:WeakActualGradientOn (G∘E.symm) (E '' U):=by
    intro φ hφ hc hs v
    exact qc_weakActualGradient hQ φ hφ hc (subset_univ _) v
  exact holomorphicOn_of_weakGradient_ae_complex hOpen hQ.1.1.continuous.continuousOn hWeak hAE

/-- A genuine QC coordinate straightener is conformal on the
open complement of the support of its coefficient. -/
theorem actual_zero_coefficient_inverse_holomorphic {E:ℂ≃ₜℂ}
    {bE:NoWanderingDomains.BeltramiCoeff}
    (hE:NoWanderingDomains.IsQCAnalytic E bE) {U:Set ℂ}(hU:IsOpen U)
    (hZero:∀ᵐ z ∂volume,z∈U→bE.μ z=0):
    DifferentiableOn ℂ E.symm (E '' U) := by
  have hhomeo:hE.1.1.homeomorph (⇑E)=E:=by ext z;exact IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨bI,hI⟩:=hE.inverse_isQCAnalytic
  rw [hhomeo] at hI
  have hAE:∀ᵐ w ∂volume,w∈E '' U→DifferentiableAt ℂ E.symm w:=by
    have hGood:∀ᵐ z ∂volume,z∈U→DifferentiableAt ℂ E.symm (E z):=by
      filter_upwards [GeneralMultibrot.RigidityMRMT.qc_good_differential hE,hZero] with z hG hz0 hz
      obtain ⟨he,hei,he0,hlt,heμ⟩:=hG
      have hFμ:dzbar (id:ℂ→ℂ) z=bE.μ z*dz (id:ℂ→ℂ) z:=by
        rw [hz0 hz,zero_mul]
        exact dzbar_eq_zero_of_differentiableAt_complex differentiableAt_id
      exact holomorphic_quotient_at differentiableAt_id he hei he0 hlt hFμ heμ
    filter_upwards [ae_inverse_of_null_image E (GeneralMultibrot.RigidityMRMT.qc_image_null hE) hGood] with w hw hwU
    obtain ⟨z,hz,rfl⟩:=hwU
    simpa only [E.symm_apply_apply] using hw (by simpa only [E.symm_apply_apply] using hz)
  have hWeak:WeakActualGradientOn E.symm (E '' U):=by
    intro φ hφ hc hs v
    exact qc_weakActualGradient hI φ hφ hc (subset_univ _) v
  exact holomorphicOn_of_weakGradient_ae_complex (E.isOpenMap _ hU) E.symm.continuous.continuousOn hWeak hAE

/-- Actual principal solution of the compactly truncated true
inner QC filling coefficient, with local analytic quotient
on the disk extending past the cutoff seam. -/
theorem actual_truncated_collar_MRMT {Ω:ℂ≃ₜℂ}{bΩ:NoWanderingDomains.BeltramiCoeff}
    (hΩ:NoWanderingDomains.IsQCAnalytic Ω bΩ) {r R:ℝ}(hr:0<r)(hrR:r<R)
    (hHol:DifferentiableOn ℂ Ω {z:ℂ|r<‖z‖∧‖z‖<R}) :
    ∃ E:ℂ≃ₜℂ,∃ b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic E b∧
      (∀z,r<‖z‖→b.μ z=0)∧
      DifferentiableOn ℂ (Ω∘E.symm) (E '' ball (0:ℂ) R)∧
      DifferentiableOn ℂ E.symm (E '' {z:ℂ|r<‖z‖}) := by
  let μ:ℂ→ℂ:= (closedBall (0:ℂ) r).indicator bΩ.μ
  have hμ:∀ᵐ z ∂volume,‖μ z‖≤bΩ.normInf:=by
    filter_upwards [GeneralMultibrot.RigidityMRMT.ae_norm_le_normInf bΩ] with z hz
    by_cases he:z∈closedBall (0:ℂ) r
    · simpa [μ,he] using hz
    · simpa [μ,he] using bΩ.normInf_nonneg
  let b:NoWanderingDomains.BeltramiCoeff:=
    ⟨μ,bΩ.measurable.indicator isClosed_closedBall.measurableSet,(eLpNormEssSup_le_of_ae_bound hμ).trans_lt (ENNReal.ofReal_lt_one.mpr bΩ.normInf_lt_one)⟩
  have hZero(z:ℂ)(hz:r<‖z‖):b.μ z=0:=by
    change μ z=0
    apply indicator_of_notMem
    simpa [mem_closedBall_zero_iff] using hz.not_ge
  obtain ⟨e,he⟩:=NoWanderingDomains.exists_isPrincipalSolution b hZero
  let E:=he.isQCAnalytic.1.1.homeomorph e
  have hEq:(⇑E:ℂ→ℂ)=e:=funext (fun z=>IsHomeomorph.homeomorph_apply _ _ _)
  have hE:NoWanderingDomains.IsQCAnalytic E b:=by rw [hEq];exact he.isQCAnalytic
  have hO:IsOpen {z:ℂ|r<‖z‖∧‖z‖<R}:=(isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hSame:∀ᵐ z∂volume,z∈ball (0:ℂ) R→bΩ.μ z=b.μ z:=by
    filter_upwards [hΩ.2.2,GeneralMultibrot.RigidityMRMT.qc_good_differential hΩ] with z hz hG hzR
    by_cases hzr:‖z‖≤r
    · change bΩ.μ z=μ z
      exact (indicator_of_mem (mem_closedBall_zero_iff.mpr hzr) _).symm
    have ho:z∈{z:ℂ|r<‖z‖∧‖z‖<R}:=⟨lt_of_not_ge hzr,mem_ball_zero_iff.mp hzR⟩
    have hF:=hHol.differentiableAt (hO.mem_nhds ho)
    have he0:dzbar Ω z=0:=dzbar_eq_zero_of_differentiableAt_complex hF
    have hμ0:bΩ.μ z=0:= (mul_eq_zero.mp (hz.symm.trans he0)).resolve_right hG.2.2.1
    rw [hμ0,hZero z ho.1]
  exact ⟨E,b,hE,hZero,actual_local_QC_quotient_holomorphic hΩ hE isOpen_ball hSame,
    actual_zero_coefficient_inverse_holomorphic hE (isOpen_lt continuous_const continuous_norm) (Eventually.of_forall hZero)⟩

end GeneralMultibrot.ActualFilledCollarStraightening

namespace GeneralMultibrot.ActualFilledCollarStraightening

/-- Actual sewn physical projection in the MRMT source chart.
Using one choice on the seam is immaterial: both original
physical maps agree on a genuine open overlap. -/
def sewnProjection (Ω E:ℂ≃ₜℂ) (P:ℂ→ℂ)(s:ℝ)(w:ℂ):ℂ:=
  if ‖E.symm w‖≤s then Ω (E.symm w) else P (E.symm w)

/-- Genuine filled-cover chart for an arbitrary possibly
many-to-one holomorphic annular projection with an actual QC
inner filling on a true open collar. The resulting source
domain is a physical chart of a topological disk. Its
projection is holomorphic locally univalent, without any
assertion of global projection injectivity. -/
theorem actual_filled_annular_projection {Ω:ℂ≃ₜℂ}{bΩ:NoWanderingDomains.BeltramiCoeff}
    (hΩ:NoWanderingDomains.IsQCAnalytic Ω bΩ) {P:ℂ→ℂ}
    {r R T:ℝ}(hr:0<r)(hrR:r<R)(hRT:R<T)
    (hP:DifferentiableOn ℂ P {z:ℂ|r<‖z‖∧‖z‖<T})
    (hPne:∀ z,z∈{z:ℂ|r<‖z‖∧‖z‖<T}→deriv P z≠0)
    (hEq:EqOn Ω P {z:ℂ|r<‖z‖∧‖z‖<R}) :
    ∃ E:ℂ≃ₜℂ,∃ Q:ℂ→ℂ,∃ D:Set ℂ,
      D=E '' ball (0:ℂ) T∧IsOpen D∧IsBounded D∧
      DifferentiableOn ℂ Q D∧(∀w∈D,deriv Q w≠0)∧
      (∀z∈ball (0:ℂ) R,Q (E z)=Ω z)∧
      ∀z∈{z:ℂ|r<‖z‖∧‖z‖<T},Q (E z)=P z := by
  let V:Set ℂ:={z|r<‖z‖∧‖z‖<R}
  let W:Set ℂ:={z|r<‖z‖∧‖z‖<T}
  have hVo:IsOpen V:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hWo:IsOpen W:=(isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hΩd:DifferentiableOn ℂ Ω V:=(hP.mono (show V⊆W from fun z hz=>⟨hz.1,hz.2.trans hRT⟩)).congr hEq
  obtain ⟨E,b,hE,hZero,hInner,hInv⟩:=actual_truncated_collar_MRMT hΩ hr hrR hΩd
  let s:=(r+R)/2
  have hrs:r<s:=by dsimp [s];linarith
  have hsR:s<R:=by dsimp [s];linarith
  let D:=E '' ball (0:ℂ) T
  let Q:=sewnProjection Ω E P s
  have hD:IsOpen D:=E.isOpenMap _ isOpen_ball
  have hDb:IsBounded D:=((isCompact_closedBall (0:ℂ) T).image E.continuous).isBounded.subset
    (image_mono ball_subset_closedBall)
  have hQInner:EqOn Q (Ω∘E.symm) (E '' ball (0:ℂ) R):=by
    rintro w ⟨z,hz,rfl⟩
    have hzr:‖z‖<R:=mem_ball_zero_iff.mp hz
    change (if ‖E.symm (E z)‖≤s then Ω (E.symm (E z)) else P (E.symm (E z)))=
      Ω (E.symm (E z))
    rw [E.symm_apply_apply]
    split_ifs with hzS
    · rfl
    · exact (hEq ⟨hrs.trans (lt_of_not_ge hzS),hzr⟩).symm
  have hQOuter:EqOn Q (P∘E.symm) (E '' W):=by
    rintro w ⟨z,hz,rfl⟩
    change (if ‖E.symm (E z)‖≤s then Ω (E.symm (E z)) else P (E.symm (E z)))=
      P (E.symm (E z))
    rw [E.symm_apply_apply]
    split_ifs with hzS
    · exact hEq ⟨hz.1,hzS.trans_lt hsR⟩
    · rfl
  have hInnerO:IsOpen (E '' ball (0:ℂ) R):=E.isOpenMap _ isOpen_ball
  have hOuterO:IsOpen (E '' W):=E.isOpenMap _ hWo
  have hOuterD:DifferentiableOn ℂ (P∘E.symm) (E '' W):=
    hP.comp (hInv.mono (image_mono (fun z hz=>hz.1))) (by
      rintro _ ⟨z,hz,rfl⟩;rw [E.symm_apply_apply];exact hz)
  have hCover:D⊆(E '' ball (0:ℂ) R)∪(E '' W):=by
    rintro _ ⟨z,hz,rfl⟩
    by_cases hz':‖z‖<R
    · exact Or.inl ⟨z,mem_ball_zero_iff.mpr hz',rfl⟩
    · have hzW:z∈W:=⟨hrR.trans_le (le_of_not_gt hz'),mem_ball_zero_iff.mp hz⟩
      exact Or.inr ⟨z,hzW,rfl⟩
  have hQ:DifferentiableOn ℂ Q D:=by
    intro w hw
    rcases hCover hw with hi|ho
    · exact ((hInner.differentiableAt (hInnerO.mem_nhds hi)).congr_of_eventuallyEq
        (hQInner.eventuallyEq_of_mem (hInnerO.mem_nhds hi))).differentiableWithinAt
    · exact ((hOuterD.differentiableAt (hOuterO.mem_nhds ho)).congr_of_eventuallyEq
        (hQOuter.eventuallyEq_of_mem (hOuterO.mem_nhds ho))).differentiableWithinAt
  have hQne(w:ℂ)(hw:w∈D):deriv Q w≠0:=by
    have hQa:AnalyticAt ℂ Q w:=hQ.analyticOnNhd hD w hw
    apply (TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hQa).mp
    rcases hCover hw with hi|ho
    · exact ⟨E '' ball (0:ℂ) R,hInnerO.mem_nhds hi,fun u hu v hv he=>
        E.symm.injective (Ω.injective ((hQInner hu).symm.trans (he.trans (hQInner hv))))⟩
    · obtain ⟨z,hz,rfl⟩:=ho
      have hPa:AnalyticAt ℂ P z:=hP.analyticOnNhd hWo z hz
      obtain ⟨U,hU,hUinj⟩:=(TauCeti.exists_injOn_nhds_iff_deriv_ne_zero hPa).mpr (hPne z hz)
      have hUnh:E '' (U∩W)∈𝓝 (E z):=by
        have he:E '' (U∩W)=E.symm ⁻¹'(U∩W):=by
          ext w;constructor
          · rintro ⟨u,hu,rfl⟩;simpa only [mem_preimage,E.symm_apply_apply] using hu
          · intro hw;exact ⟨E.symm w,hw,E.apply_symm_apply w⟩
        rw [he]
        exact E.symm.continuous.continuousAt (by simpa using inter_mem hU (hWo.mem_nhds hz))
      refine ⟨E '' (U∩W),hUnh,?_⟩
      rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ he
      apply congrArg E (hUinj hu.1 hv.1 _)
      have he1:Q (E u)=P u:=by simpa using hQOuter (mem_image_of_mem E hu.2)
      have he2:Q (E v)=P v:=by simpa using hQOuter (mem_image_of_mem E hv.2)
      exact he1.symm.trans (he.trans he2)
  exact ⟨E,Q,D,rfl,hD,hDb,hQ,hQne,fun z hz=>by simpa using hQInner (mem_image_of_mem E hz),
    fun z hz=>by simpa using hQOuter (mem_image_of_mem E hz)⟩

end GeneralMultibrot.ActualFilledCollarStraightening
