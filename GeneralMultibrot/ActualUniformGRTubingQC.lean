/- Local quantitative QC control for physical GR fundamental-annulus tubing.
The small ambient corrections below are derived from actual Fréchet derivative
bounds, rather than assuming their quasiconformality. The basic Wirtinger
estimate and contraction argument use the already verified SmoothLocalPatch
and RigidityLocalQC constructions. -/
module
public import GeneralMultibrot.ActualAnalyticDiskQCExtension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityBeltrami
namespace GeneralMultibrot.ActualUniformGRTubingQC
set_option maxHeartbeats 1700000

/-- A genuine coefficient with the indicated a.e. pointwise bound has the
same bound on its essential supremum. -/
theorem normInf_le_of_ae {b:NoWanderingDomains.BeltramiCoeff} {r:ℝ} (hr:0≤r)
    (h:∀ᵐ z ∂volume,‖b.μ z‖≤r) : b.normInf≤r := by
  have he:eLpNormEssSup b.μ volume≤ENNReal.ofReal r:=eLpNormEssSup_le_of_ae_bound h
  rw [NoWanderingDomains.BeltramiCoeff.normInf,←ENNReal.toReal_ofReal hr]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top he

lemma K_le_of_normInf {b:NoWanderingDomains.BeltramiCoeff} {K:ℝ}(hK:1≤K)
    (h:b.normInf≤(K-1)/(K+1)):b.K≤K:=by
  have he: b.normInf*(K+1)≤K-1:=(le_div_iff₀ (by linarith)).mp h
  rw [NoWanderingDomains.BeltramiCoeff.K,div_le_iff₀ (sub_pos.mpr b.normInf_lt_one)]
  nlinarith

lemma geom_of_analytic {f:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (h:NoWanderingDomains.IsQCAnalytic f b):NoWanderingDomains.IsQCGeometric f b.K:=by
  have hden:0<1-b.normInf:=sub_pos.mpr b.normInf_lt_one
  have hsum:0<b.K+1:=by linarith[b.one_le_K]
  have hK:b.K*(1-b.normInf)=1+b.normInf:=by
    rw [NoWanderingDomains.BeltramiCoeff.K,div_mul_cancel₀ _ hden.ne']
  apply NoWanderingDomains.isQCGeometric_of_isQCAnalytic b.one_le_K ?_ h
  rw [le_div_iff₀ hsum]
  nlinarith

/-- Quantitative closure of actual QC composition. -/
theorem actual_qc_comp_bound {f g:ℂ→ℂ}{b1 b2:NoWanderingDomains.BeltramiCoeff}
    (hf:NoWanderingDomains.IsQCAnalytic f b1)(hg:NoWanderingDomains.IsQCAnalytic g b2):
    ∃ b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (f∘g) b ∧ b.K≤b1.K*b2.K:=by
  have hc:NoWanderingDomains.IsQCGeometric (f∘g) (b1.K*b2.K):=(geom_of_analytic hf).comp (geom_of_analytic hg)
  obtain ⟨b,hb,h⟩:=NoWanderingDomains.isQCAnalytic_of_isQCGeometric hc.1 hc
  exact ⟨b,h,K_le_of_normInf hc.1 hb⟩

/-- A C¹ correction has an actual small QC extension, with the numerical
bound 2 on its maximal dilatation. No analytic-QC premise on the moving
family enters the estimate. -/
theorem actual_small_ambient_correction {g:ℂ→ℂ}(hg:ContDiff ℝ 1 g)
    (hsmall:∀z,‖fderiv ℝ g z‖≤1/4):
    ∃ b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic (fun z:ℂ=>z+g z) b ∧ b.K≤2:=by
  let F:ℂ→ℂ:=fun z=>z+g z
  obtain ⟨b,hb⟩:=qc_smallPerturbation hg hsmall
  have he(z:ℂ):dz F z=1+dz g z ∧ dzbar F z=dzbar g z:=by
    have hf:=((hasFDerivAt_id (𝕜:=ℝ) z).add ((hg.differentiable (by norm_num) z).hasFDerivAt)).fderiv
    change fderiv ℝ F z=_ at hf
    unfold dz dzbar
    rw [hf]
    simp only [_root_.add_apply,ContinuousLinearMap.id_apply]
    constructor
    · linear_combination -(1/2:ℂ)*Complex.I_mul_I
    · linear_combination (1/2:ℂ)*Complex.I_mul_I
  have hnorm(z:ℂ):‖dz g z‖≤1/4∧‖dzbar g z‖≤1/4:=by
    have h1:‖fderiv ℝ g z 1‖≤1/4:=by
      have hh:=(fderiv ℝ g z).le_opNorm (1:ℂ)
      simpa using hh.trans (mul_le_mul_of_nonneg_right (hsmall z) (norm_nonneg (1:ℂ)))
    have hI:‖fderiv ℝ g z I‖≤1/4:=by
      have hh:=(fderiv ℝ g z).le_opNorm I
      simpa using hh.trans (mul_le_mul_of_nonneg_right (hsmall z) (norm_nonneg I))
    unfold dz dzbar
    constructor
    · rw [norm_mul,show ‖(1/2:ℂ)‖=1/2 by norm_num [norm_div]]
      have hh:=norm_sub_le (fderiv ℝ g z 1) (I*fderiv ℝ g z I)
      rw [norm_mul,Complex.norm_I,one_mul] at hh
      linarith
    · rw [norm_mul,show ‖(1/2:ℂ)‖=1/2 by norm_num [norm_div]]
      have hh:=norm_add_le (fderiv ℝ g z 1) (I*fderiv ℝ g z I)
      rw [norm_mul,Complex.norm_I,one_mul] at hh
      linarith
  have hlower(z:ℂ):3/4≤‖dz F z‖:=by
    rw [(he z).1]
    have h:=norm_sub_le (1+dz g z) (dz g z)
    rw [add_sub_cancel_right,norm_one] at h
    linarith [(hnorm z).1]
  have hratio(z:ℂ):‖dzbar F z‖≤(1/3:ℝ)*‖dz F z‖:=by
    rw [(he z).2]
    linarith [(hnorm z).2,hlower z]
  have hbound:∀ᵐ z ∂volume,‖b.μ z‖≤(1/3:ℝ):=by
    filter_upwards [hb.2.2] with z hz
    change dzbar F z=b.μ z*dz F z at hz
    have h:=hratio z
    rw [hz,norm_mul] at h
    exact le_of_mul_le_mul_right h (by linarith [hlower z])
  refine ⟨b,hb,K_le_of_normInf (by norm_num:1≤(2:ℝ)) ?_⟩
  norm_num
  exact normInf_le_of_ae (by norm_num) hbound

/-- The smooth truncation is chosen once in physical coordinates. Every
sufficiently C¹-small holomorphic correction on the fixed compact collar
extends by zero with one common derivative bound. -/
theorem actual_uniform_cutoff_patch {U V K:Set ℂ}(hU:IsOpen U)(hV:IsOpen V)
    (hVcomp:IsCompact (closure V))(hVU:closure V⊆U)(hK:IsCompact K)(hKV:K⊆V):
    ∃ δ>0,∀ a:ℂ→ℂ,DifferentiableOn ℂ a U→
      (∀z∈closure V,‖a z‖≤δ∧‖fderiv ℝ a z‖≤δ)→
      ∃ g:ℂ→ℂ, ContDiff ℝ 1 g∧(∀z∈K,g z=a z)∧
        (∀z∉closure V,g z=0)∧(∀z,‖fderiv ℝ g z‖≤1/4):=by
  obtain ⟨χ,hχ,hχrange,hχsupp,hχone⟩:=
    exists_contDiff_support_eq_eq_one_iff (n:=1) hV hK.isClosed hKV
  have hχ' : ContDiff ℝ 1 χ:=hχ
  have hts:tsupport χ=closure V:=by simp [tsupport,hχsupp]
  have hCS:HasCompactSupport χ:=by rw [HasCompactSupport,hts];exact hVcomp
  have hD:Continuous (fderiv ℝ χ):=hχ'.continuous_fderiv (by norm_num)
  obtain ⟨C,hC⟩:=hD.bounded_above_of_compact_support (hCS.fderiv ℝ)
  have hC0:0≤C:=(norm_nonneg _).trans (hC 0)
  let δ:ℝ:=1/(4*(1+C))
  have hδ:0<δ:=by dsimp [δ];positivity
  refine ⟨δ,hδ,?_⟩
  intro a ha hsmall
  let g:ℂ→ℂ:=fun z=>χ z • a z
  have hgs:tsupport g⊆closure V:= by
    rw [←hts]
    exact tsupport_smul_subset_left χ a
  have hg0:∀z∉closure V,g z=0:=fun z hz=>notMem_support.1 (fun ht=>hz (hgs (subset_closure ht)))
  have hg:ContDiff ℝ 1 g:=by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz:z∈U
    · exact hχ'.contDiffAt.smul (((ha.contDiffOn hU).contDiffAt (hU.mem_nhds hz)).restrict_scalars ℝ)
    · have hz':z∉tsupport g:=fun hz'=>hz (hVU (hgs hz'))
      have he:=notMem_tsupport_iff_eventuallyEq.mp hz'
      exact (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq he
  refine ⟨g,hg,(fun z hz=>by simp [g,(hχone z).mp hz]),hg0,?_⟩
  intro z
  by_cases hz:z∈closure V
  · have hda:=((ha.differentiableAt (hU.mem_nhds (hVU hz))).restrictScalars ℝ).hasFDerivAt
    have he:fderiv ℝ g z=χ z • fderiv ℝ a z+(fderiv ℝ χ z).smulRight (a z):=
      ((hχ'.differentiable (by norm_num) z).hasFDerivAt.smul hda).fderiv
    have hrange:=hχrange (mem_range_self z)
    have hn:‖χ z‖≤1:=by rw [Real.norm_eq_abs,abs_of_nonneg hrange.1];exact hrange.2
    rw [he]
    calc
      _≤‖χ z • fderiv ℝ a z‖+‖(fderiv ℝ χ z).smulRight (a z)‖:=norm_add_le _ _
      _≤δ+C*δ:=by
        rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
        · exact add_le_add (by simpa using mul_le_mul hn (hsmall z hz).2 (norm_nonneg _) (by norm_num:0≤(1:ℝ)))
            (mul_le_mul (hC z) (hsmall z hz).1 (norm_nonneg _) hC0)
      _=1/4:=by dsimp [δ];field_simp <;> ring
  · have hfz:fderiv ℝ g z=0:=fderiv_of_notMem_tsupport ℝ (fun h=>hz (hgs h))
    rw [hfz,norm_zero];norm_num
end GeneralMultibrot.ActualUniformGRTubingQC
