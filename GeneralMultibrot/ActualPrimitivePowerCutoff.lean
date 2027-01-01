/- Actual rotationally compatible compact cutoff in the d-th-power
plane. The derivative bound is for the literal globally defined
perturbation on the original normalized plane. -/
module
public import GeneralMultibrot.ActualPrimitivePowerNeighborhood
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.CauchyIntegral
@[expose] public section
noncomputable section
open Set Function Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitivePowerNeighborhood
namespace GeneralMultibrot.ActualPrimitivePowerCutoff
set_option maxHeartbeats 2500000

theorem actual_power_cutoff {d:ℕ}(hd:0<d){K V O:Set ℂ}
    (hK:IsCompact K) (hV:IsOpen V) (hO:IsOpen O)
    (hKV:((fun z:ℂ=>z^d) '' K)⊆V) (hVC:IsCompact (closure V)) (hVO:closure V⊆O):
    let P:=fun z:ℂ=>z^d
    let C:=P⁻¹'closure V
    IsCompact C∧∃χ:ℂ→ℝ,∃B:ℝ,1≤B∧ContDiff ℝ 1 χ∧
      (∀z,χ z∈Icc (0:ℝ) 1)∧
      (∀z∈K,χ z=1)∧(∀z∉C,χ z=0)∧
      (∀ω z:ℂ,ω^d=1→χ (ω*z)=χ z)∧
      (∀h:ℂ→ℂ,DifferentiableOn ℂ h (P⁻¹'O)→
        ContDiff ℝ 1 (fun z=>χ z • h z)∧
        (∀z∈K,χ z • h z=h z)∧(∀z∉C,χ z • h z=0)∧
        ∀{ε:ℝ},0≤ε→
          (∀z∈C,‖h z‖≤ε∧‖fderiv ℝ h z‖≤ε)→
          ∀z,‖fderiv ℝ (fun w=>χ w • h w) z‖≤B*ε):=by
  let P:ℂ→ℂ:=fun z=>z^d
  let C:=P⁻¹'closure V
  have hP:ContDiff ℝ 1 P:=by unfold P;fun_prop
  have hPc:Continuous P:=hP.continuous
  have hPK:IsCompact (P '' K):=hK.image hPc
  have hC:IsCompact C:=actual_power_compact_preimage hd hVC
  obtain ⟨ψ,hψ,hψrange,hψsupp,hψone⟩:=
    exists_contDiff_support_eq_eq_one_iff (n:=1) hV hPK.isClosed hKV
  let χ:ℂ→ℝ:=ψ∘P
  have hχ:ContDiff ℝ 1 χ:=hψ.comp hP
  have hχK:∀z∈K,χ z=1:=fun z hz=>(hψone (P z)).mp (mem_image_of_mem _ hz)
  have hχI:∀z,χ z∈Icc (0:ℝ) 1:=fun z=>hψrange (mem_range_self (P z))
  have hχ0:∀z∉C,χ z=0:=by
    intro z hz
    have hn:P z∉Function.support ψ:=fun h=>hz (by rw[hψsupp] at h;exact subset_closure h)
    exact notMem_support.1 hn
  have hχR:∀ω z:ℂ,ω^d=1→χ (ω*z)=χ z:=by
    intro ω z hω; simp[χ,P,Function.comp_apply,mul_pow,hω]
  have hχS:tsupport χ⊆C:=closure_minimal (fun z hz=>by
    by_contra hn
    exact (mem_support.1 hz) (hχ0 z hn)) hC.isClosed
  have hχcomp:HasCompactSupport χ:=hC.of_isClosed_subset isClosed_closure hχS
  have hBcont:Continuous (fderiv ℝ χ):=hχ.continuous_fderiv (by norm_num)
  obtain ⟨M,hM⟩:=hBcont.bounded_above_of_compact_support (hχcomp.fderiv ℝ)
  have hM0:0≤M:=(norm_nonneg _).trans (hM 0)
  let B:=1+M
  have hB:1≤B:=by dsimp[B];linarith
  refine ⟨hC,χ,B,hB,hχ,hχI,hχK,hχ0,hχR,?_⟩
  intro h hh
  let g:ℂ→ℂ:=fun z=>χ z • h z
  have hgS:tsupport g⊆C:=(tsupport_smul_subset_left χ h).trans hχS
  have hg0:∀z∉C,g z=0:=fun z hz=>notMem_support.1 (fun he=>hz (hgS (subset_closure he)))
  have hU:IsOpen (P⁻¹'O):=hO.preimage hPc
  have hCU:C⊆P⁻¹'O:=preimage_mono hVO
  have hg:ContDiff ℝ 1 g:=by
    rw[contDiff_iff_contDiffAt]
    intro z
    by_cases hz:z∈P⁻¹'O
    · exact hχ.contDiffAt.smul (((hh.contDiffOn hU).contDiffAt (hU.mem_nhds hz)).restrict_scalars ℝ)
    · have hn:z∉tsupport g:=fun he=>hz (hCU (hgS he))
      exact (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp hn)
  refine ⟨hg,fun z hz=>by simp[g,hχK z hz],hg0,?_⟩
  intro ε hε he z
  by_cases hz:z∈C
  · have hdH:=((hh.differentiableAt (hU.mem_nhds (hCU hz))).restrictScalars ℝ).hasFDerivAt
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
end GeneralMultibrot.ActualPrimitivePowerCutoff
