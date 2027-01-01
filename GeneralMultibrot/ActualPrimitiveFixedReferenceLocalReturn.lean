/- True degree-d reference return is holomorphic on the actual
image of its fixed invariant open trap (and at the sole critical
point), not globally. The coefficient may fail invariance on the
outer seed band; no global straightening is assumed.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedReferenceGreenGaps
public import GeneralMultibrot.ActualPrimitiveMatingReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ComplexConjugate
open NoWanderingDomains hiding dz dzbar
open GeneralMultibrot
open GeneralMultibrot.RigidityBeltrami GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityWeyl
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.ActualPrimitiveFixedFirstExitLinear
open GeneralMultibrot.ActualPrimitiveFixedReferencePrincipal
open GeneralMultibrot.ActualPrimitiveFixedReferenceGreenGaps
open GeneralMultibrot.ActualPrimitivePrincipalJointExterior
open GeneralMultibrot.ActualMRMTL2Operators
namespace GeneralMultibrot.ActualPrimitiveFixedReferenceLocalReturn
set_option autoImplicit false
set_option maxHeartbeats 4500000

/-- Local exact recurrence implies the actual Wirtinger invariance
at every point in the open return domain, including the critical
point where both sides are zero. -/
theorem actual_tower_polynomial_invariance {d:ℕ}(hd:2≤d)(a:ℂ)
    {A:Set ℂ}{b μ:ℂ→ℂ}
    (hT:Tower (criticalIter d a) A (refRotation (criticalIter d a)) b μ):
    ∀z∈A,μ (criticalIter d a z)*conj ((d:ℂ)*z^(d-1))=μ z*((d:ℂ)*z^(d-1)):=by
  intro z hz
  have he:=hT.inn z hz
  rw[refRotation,(hasDerivAt_criticalIter d a z).deriv] at he
  by_cases hzero:(d:ℂ)*z^(d-1)=0
  · simp[hzero]
  · rw [he, mul_comm (_ / _) (μ (criticalIter d a z)), mul_assoc, div_mul_cancel₀ _ hzero]

/-- Local version of qc_invariant_conjugate_holomorphic. The
a.e. Cauchy–Riemann argument is localized in E '' A and removes
only the actual unique critical point. -/
theorem actual_local_invariant_conjugate {d:ℕ}(hd:2≤d){a:ℂ}
    {D:ℂ≃ₜℂ}{β:BeltramiCoeff}(hD:IsQCAnalytic D β)
    {A:Set ℂ}(hA:IsOpen A)
    (hInv:∀z∈A,β.μ (criticalIter d a z)*conj ((d:ℂ)*z^(d-1))=
      β.μ z*((d:ℂ)*z^(d-1))):
    DifferentiableOn ℂ (conjugateIter d a D) (D '' A):=by
  let G:=conjugateIter d a D
  have hGood:=GeneralMultibrot.RigidityMRMT.qc_good_differential hD
  have hAEd:∀ᵐ z:ℂ,z∈A→DifferentiableAt ℂ G (D z):=by
    filter_upwards[hGood,ae_criticalIter d (by omega:0<d) a hGood] with z hz hz' hza
    have hμ:dzbar (fun u=>D (criticalIter d a u)) z=
        β.μ z*dz (fun u=>D (criticalIter d a u)) z:=by
      obtain ⟨hZ,hBar⟩:=wirtinger_precompose_criticalIter d a z hz'.1
      have hEq:dzbar (⇑D) (criticalIter d a z)=β.μ (criticalIter d a z)*dz (⇑D) (criticalIter d a z):=hz'.2.2.2.2
      rw[hZ,hBar,hEq]
      linear_combination dz D (criticalIter d a z)*hInv z hza
    exact holomorphic_quotient_at (hz'.1.comp z ((hasDerivAt_criticalIter d a z).differentiableAt.restrictScalars ℝ))
      hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hμ hz.2.2.2.2
  have hAE:∀ᵐ w:ℂ,w∈D '' A→DifferentiableAt ℂ G w:=by
    filter_upwards[ae_inverse_of_null_image D (GeneralMultibrot.RigidityMRMT.qc_image_null hD) hAEd]
      with w hw hwA
    obtain ⟨z,hz,rfl⟩:=hwA
    simpa only[D.symm_apply_apply] using hw (by simpa only[D.symm_apply_apply] using hz)
  have hDhome:hD.1.1.homeomorph (⇑D)=D:=Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨βI,hI⟩:=hD.inverse_isQCAnalytic
  rw[hDhome] at hI
  have hGo:IsOpen (D '' A):=D.isOpenMap _ hA
  have hReg:∀w∈D '' A,w≠D 0→DifferentiableAt ℂ G w:=by
    intro w hw hw0
    let z:=D.symm w
    have hz:z≠0:=by intro e;exact hw0 (by rw[←e];exact (D.apply_symm_apply w).symm)
    have hf:ContDiff ℂ 1 (criticalIter d a):=by unfold criticalIter;fun_prop
    have hDer:deriv (criticalIter d a) z≠0:=by
      rw[(hasDerivAt_criticalIter d a z).deriv]
      exact mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hz)
    obtain ⟨F,γ,hF,hLocal⟩:=qc_extend_holomorphic_germ hf hDer
    obtain ⟨γ₁,hFI⟩:=qc_comp hF hI
    obtain ⟨γ₂,hW⟩:=qc_comp hD hFI
    let W:=D∘F∘D.symm
    have hEq:W=ᶠ[𝓝 w]G:=by
      filter_upwards[hLocal.comp_tendsto (D.symm.continuous.continuousAt.tendsto (x:=w))] with u hu
      exact congrArg D hu
    obtain ⟨O,hEqO,hOo,hwO⟩:=_root_.mem_nhds_iff.mp hEq
    let V:=O∩D '' A
    have hVo:IsOpen V:=hOo.inter hGo
    have hwV:w∈V:=⟨hwO,hw⟩
    have hWAe:∀ᵐ u:ℂ,u∈V→DifferentiableAt ℂ W u:=by
      filter_upwards[hAE] with u hu huv
      have hLocal':W=ᶠ[𝓝 u]G:=Filter.eventually_of_mem (hOo.mem_nhds huv.1) hEqO
      exact (hu huv.2).congr_of_eventuallyEq hLocal'
    have hWeak:WeakActualGradientOn W V:=fun φ hφ hcs hs v=>qc_weakActualGradient hW φ hφ hcs (subset_univ _) v
    have hHolo:=holomorphicOn_of_weakGradient_ae_complex hVo hW.1.1.continuous.continuousOn hWeak hWAe
    exact (hHolo.differentiableAt (hVo.mem_nhds hwV)).congr_of_eventuallyEq hEq.symm
  intro w hw
  by_cases hn:w=D 0
  · subst w
    have hGc:Continuous G:=continuous_conjugateIter d a D
    have hAt:AnalyticAt ℂ G (D 0):=analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (by filter_upwards[self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hGo.mem_nhds hw)] with z hz hzo
          exact hReg z hzo hz) hGc.continuousAt
    exact hAt.differentiableAt.differentiableWithinAt
  · exact (hReg w hw hn).differentiableWithinAt

/-- Refined support, principal joint exterior, and literal holomorphic
local reference return hold for the SAME actual Beltrami family.
Coarse support is used only to ensure MRMT existence; it is never
used for contour separation. -/
theorem actual_fixed_green_reference_family
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    {d:ℕ}(hd:2≤d)(a:ℂ){b c h:ℝ}(h0:0<h)(hhb:h<b)(hbc:b≤c)(hcd:c<(d:ℝ)*h)
    {K:Set ℂ}(hK:IsCompact K)(hKB:K⊆{z:ℂ|greenPotential d a z∈Icc b c})
    {P:Set E}(hP:IsOpen P):
    letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
    ∀{μ:E→C(K,ℂ)},DifferentiableOn ℂ μ P→(∀p∈P,‖μ p‖<1)→
    ∃β:E→BeltramiCoeff,∃F:E→ℂ→ℂ,∃D:E→ℂ≃ₜℂ,
      (∀p∈P,IsPrincipalSolution (β p) (F p)∧(⇑(D p):ℂ→ℂ)=F p)∧
      (∀p∈P,DifferentiableOn ℂ (conjugateIter d a (D p))
        ((D p) '' {z:ℂ|greenPotential d a z<h}))∧
      AnalyticOnNhd ℂ (fun q:E × ℂ=>F q.1 q.2)
        (P×ˢ({z:ℂ|greenPotential d a z∈Icc 0 (c/(d:ℝ))∪Icc b c}ᶜ)):=
by
  letI:CompactSpace K:=isCompact_iff_compactSpace.1 hK
  intro μ hμ hsmall
  let A:={z:ℂ|greenPotential d a z<h}
  let L₀:={z:ℂ|greenPotential d a z∈Icc 0 c}
  let L:={z:ℂ|greenPotential d a z∈Icc 0 (c/(d:ℝ))∪Icc b c}
  have hA:IsOpen A:=isOpen_lt ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hL₀:IsCompact L₀:=ExteriorCovering.isCompact_greenSet hd a isCompact_Icc
  have hAL:A⊆L₀:=fun z hz=>⟨greenPotential_nonneg d hd a z, (lt_trans hz hhb).le.trans hbc⟩
  have hKL:K⊆L₀:=fun z hz=>⟨greenPotential_nonneg d hd a z,(hKB hz).2⟩
  have hQ:Measurable (criticalIter d a):=(by unfold criticalIter;fun_prop:Continuous (criticalIter d a)).measurable
  obtain ⟨β,F,hβ,hF,hT,hSupp₀⟩:=actual_fixed_reference_principal hQ hA.measurableSet hK hL₀ hAL hKL hμ hsmall
  have hL:IsCompact L:=ExteriorCovering.isCompact_greenSet hd a (isCompact_Icc.union isCompact_Icc)
  have hSupp:∀p∈P,∀z∉L,(β p).μ z=0:=by
    intro p hp z hz
    by_contra hn
    exact hz (actual_green_seed_support hd a (μ p) hKB (hT p hp) z hn)
  classical
  let D(p:E):ℂ≃ₜℂ:=if hp:p∈P then (hF p hp).isQCAnalytic.1.1.homeomorph (F p) else Homeomorph.refl ℂ
  have hDF:∀p∈P,(⇑(D p):ℂ→ℂ)=F p:=by
    intro p hp;dsimp[D];rw[dite_eq_left hp];funext z;exact IsHomeomorph.homeomorph_apply _ _ _
  have hDQ:∀p∈P,IsQCAnalytic (D p) (β p):=fun p hp=> (hDF p hp).symm ▸ (hF p hp).isQCAnalytic
  refine ⟨β,F,D,fun p hp=>⟨hF p hp,hDF p hp⟩,?_,actual_principal_joint_exterior hP β F hF hβ hL hSupp⟩
  intro p hp
  exact actual_local_invariant_conjugate hd (hDQ p hp) hA
    (actual_tower_polynomial_invariance hd a (hT p hp))

end GeneralMultibrot.ActualPrimitiveFixedReferenceLocalReturn
