/- Local quantitative QC control for physical GR fundamental-annulus tubing.
The small ambient corrections below are derived from actual Fréchet derivative
bounds, rather than assuming their quasiconformality. The basic Wirtinger
estimate and contraction argument use the already verified SmoothLocalPatch
and RigidityLocalQC constructions. -/
module
public import GeneralMultibrot.ActualUniformGRTubingQC
public import GeneralMultibrot.ActualAnalyticDiskQCExtension
public import Mathlib.Geometry.Manifold.PartitionOfUnity
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualUniformGRTubingQC
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityBeltrami
namespace GeneralMultibrot.ActualUniformGRTubingFixedCutoff
set_option maxHeartbeats 1800000
theorem actual_uniform_cutoff_patch_fixed {U V K:Set ℂ}(hU:IsOpen U)(hV:IsOpen V)
    (hVcomp:IsCompact (closure V))(hVU:closure V⊆U)(hK:IsCompact K)(hKV:K⊆V):
    ∃ (χ:ℂ→ℝ) (δ:ℝ),0<δ∧(∀z,‖χ z‖≤1)∧(∀z∉closure V,χ z=0)∧
      ∀ a:ℂ→ℂ,DifferentiableOn ℂ a U→
      (∀z∈closure V,‖a z‖≤δ∧‖fderiv ℝ a z‖≤δ)→
      let g:ℂ→ℂ:=fun z=>χ z•a z
      ContDiff ℝ 1 g∧(∀z∈K,g z=a z)∧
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
  have hχB(z:ℂ):‖χ z‖≤1:=by
    have h:=hχrange (mem_range_self z)
    rw[Real.norm_eq_abs,abs_of_nonneg h.1];exact h.2
  have hχOff:∀z∉closure V,χ z=0:=fun z hz=>notMem_support.1 (fun ht=>hz (subset_closure (hχsupp ▸ ht)))
  refine ⟨χ,δ,hδ,hχB,hχOff,?_⟩
  intro a ha hsmall
  dsimp only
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
  refine ⟨hg,(fun z hz=>by simp [g,(hχone z).mp hz]),hg0,?_⟩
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
end GeneralMultibrot.ActualUniformGRTubingFixedCutoff
