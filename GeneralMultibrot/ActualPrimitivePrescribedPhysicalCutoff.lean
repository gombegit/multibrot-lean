/- Derivative bounds for a prescribed smooth cutoff on a fixed
compact collar, as opposed to existentially choosing it anew.
This is the degree-one localization estimate applied to the
same cutoff. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveAnalyticPhysicalInterpolation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPrimitivePrescribedPhysicalCutoff
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem actual_prescribed_physical_cutoff {K V W:Set ℂ}
    (hV:IsOpen V)(hW:IsOpen W)(hVC:IsCompact (closure V))(hVW:closure V⊆W)
    {χ:ℂ→ℝ}(hχ:ContDiff ℝ 1 χ)
    (hχI:∀z,χ z∈Icc (0:ℝ) 1)(hχK:∀z∈K,χ z=1)
    (hχ0:∀z∉closure V,χ z=0):
    ∃B:ℝ,1≤B∧
    ∀h:ℂ→ℂ,DifferentiableOn ℂ h W→ContDiff ℝ 1 (fun z=>χ z • h z)∧
      (∀z∈K,χ z • h z=h z)∧(∀z∉closure V,χ z • h z=0)∧
      ∀{ε:ℝ},0≤ε→
        (∀z∈closure V,‖h z‖≤ε∧‖fderiv ℝ h z‖≤ε)→
        ∀z,‖fderiv ℝ (fun w=>χ w • h w) z‖≤B*ε:=by
  have hχS:tsupport χ⊆closure V:=closure_minimal (fun z hz=>by
    by_contra hn
    exact (mem_support.1 hz) (hχ0 z hn)) isClosed_closure
  have hχcomp:HasCompactSupport χ:=hVC.of_isClosed_subset isClosed_closure hχS
  have hBcont:Continuous (fderiv ℝ χ):=hχ.continuous_fderiv (by norm_num)
  obtain ⟨M,hM⟩:=hBcont.bounded_above_of_compact_support (hχcomp.fderiv ℝ)
  have hM0:0≤M:=(norm_nonneg _).trans (hM 0)
  let B:=1+M
  have hB:1≤B:=by dsimp[B];linarith
  refine ⟨B,hB,?_⟩
  intro h hh
  let g:ℂ→ℂ:=fun z=>χ z • h z
  have hgS:tsupport g⊆closure V:=(tsupport_smul_subset_left χ h).trans hχS
  have hg0:∀z∉closure V,g z=0:=fun z hz=>notMem_support.1 (fun he=>hz (hgS (subset_closure he)))
  have hg:ContDiff ℝ 1 g:=by
    rw[contDiff_iff_contDiffAt]
    intro z
    by_cases hz:z∈W
    · exact hχ.contDiffAt.smul (((hh.contDiffOn hW).contDiffAt (hW.mem_nhds hz)).restrict_scalars ℝ)
    · have hn:z∉tsupport g:=fun he=>hz (hVW (hgS he))
      exact (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hn)
  refine ⟨hg,fun z hz=>by simp[g,hχK z hz],hg0,?_⟩
  intro ε hε he z
  by_cases hz:z∈closure V
  · have hdH:=((hh.differentiableAt (hW.mem_nhds (hVW hz))).restrictScalars ℝ).hasFDerivAt
    have hD:fderiv ℝ g z=χ z • fderiv ℝ h z+(fderiv ℝ χ z).smulRight (h z):=
      ((hχ.differentiable (by norm_num) z).hasFDerivAt.smul hdH).fderiv
    have hn:‖χ z‖≤1:=by rw[Real.norm_eq_abs,abs_of_nonneg (hχI z).1];exact (hχI z).2
    change ‖fderiv ℝ g z‖≤B*ε
    rw[hD]
    calc _≤‖χ z • fderiv ℝ h z‖+‖(fderiv ℝ χ z).smulRight (h z)‖:=norm_add_le _ _
      _≤ε+M*ε:=by
        rw[norm_smul,ContinuousLinearMap.norm_smulRight_apply]
        exact add_le_add (by simpa using mul_le_mul hn (he z hz).2 (norm_nonneg _) (by norm_num:0≤(1:ℝ)))
          (mul_le_mul (hM z) (he z hz).1 (norm_nonneg _) hM0)
      _=B*ε:=by dsimp[B];ring
  · change ‖fderiv ℝ g z‖≤B*ε
    rw[fderiv_of_notMem_tsupport ℝ (fun he'=>hz (hgS he')),norm_zero]
    exact mul_nonneg (zero_le_one.trans hB) hε
end GeneralMultibrot.ActualPrimitivePrescribedPhysicalCutoff
