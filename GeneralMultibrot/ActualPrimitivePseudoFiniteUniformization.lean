/- Reconstructed finite actual Stoilow factorization. The weak-gradient
argument is local on genuine noncritical QC germs; the finite actual
critical set is removed by the ordinary Riemann theorem. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFinitePrincipal
public import GeneralMultibrot.ActualPrimitivePseudoLocalQCGerm
public import Mathlib.Analysis.Complex.RemovableSingularity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.RigidityBeltrami
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.RigidityWeyl
open GeneralMultibrot.ActualPrimitivePseudoFinitePrincipal
open GeneralMultibrot.ActualPrimitivePseudoLocalQCGerm
open GeneralMultibrot.ActualPrimitivePseudoQR
open GeneralMultibrot.ActualPrimitivePseudoRegularCover
namespace GeneralMultibrot.ActualPrimitivePseudoFiniteUniformization
set_option maxHeartbeats 3200000

/-- Finite locally removable sets can be removed without assuming
measure-zero implies holomorphy. -/
theorem actual_removable_finite {G:ℂ→ℂ}(hG:Continuous G){S:Set ℂ}(hS:S.Finite)
    (hD:DifferentiableOn ℂ G Sᶜ):Differentiable ℂ G:=by
  classical
  induction S,hS using Set.Finite.induction_on with
  |empty=>simpa[differentiableOn_univ] using hD
  | @insert a T ha hT ih =>
    have hO:IsOpen Tᶜ:=hT.isClosed.isOpen_compl
    have hSub:Tᶜ\{a}=(insert a T)ᶜ:=by ext z;simp[and_comm]
    have hd:DifferentiableOn ℂ G Tᶜ:=by
      intro z hz
      by_cases he:z=a
      · subst z
        exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
          (hO.mem_nhds hz)).1 ⟨by rwa[hSub],hG.continuousAt⟩ a hz
      · have hz':z∈(insert a T)ᶜ:=by simp[he,show z∉T from hz]
        exact (hD.differentiableAt ((hT.insert a).isClosed.isOpen_compl.mem_nhds hz')).differentiableWithinAt
    exact ih hd

theorem actual_finite_QR_uniformization {G:ℂ→ℂ}{κ:ℝ}(hκ:1≤κ)
    (hGD:Differentiable ℝ G)(hQR:∀z,QR κ (fderiv ℝ G z)){S:Set ℂ}(hS:IsCompact S)
    (hOut:∀z∉S,QR 1 (fderiv ℝ G z))
    {C:Set ℂ}(hC:C.Finite)
    (hLocal:∀z∉C,∃H:ℂ→ℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H b∧H=ᶠ[𝓝 z]G):
    ∃E:ℂ≃ₜℂ,∃b:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic E b∧b.K≤κ∧
      NoWanderingDomains.IsPrincipalSolution b E∧Differentiable ℂ (G∘E.symm):=by
  obtain ⟨E,b,hE,hK,hPrincipal,hEq,hOff⟩:=actual_finite_QR_principal hκ hQR hS hOut
  have hAE:∀ᵐ w:ℂ ∂volume,DifferentiableAt ℂ (G∘E.symm) w:=by
    refine ae_complex_differentiable_quotient (E:=E) (μ:=b.μ)
      (GeneralMultibrot.RigidityMRMT.qc_image_null hE) ?_
    filter_upwards[GeneralMultibrot.RigidityMRMT.qc_good_differential hE] with z hz
    exact ⟨hGD z,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2.1,hEq z,hz.2.2.2.2⟩
  have hEeq:hE.1.1.homeomorph (⇑E)=E:=
    Homeomorph.ext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨bI,hI⟩:=hE.inverse_isQCAnalytic
  rw[hEeq] at hI
  have hH:DifferentiableOn ℂ (G∘E.symm) (E '' C)ᶜ:=by
    intro w hw
    have hz:E.symm w∉C:=fun he=>hw ⟨E.symm w,he,E.apply_symm_apply w⟩
    obtain ⟨H,β,hH,hHE⟩:=hLocal _ hz
    obtain ⟨γ,hA⟩:=qc_comp hH hI
    let A:=H∘E.symm
    have hEq:A=ᶠ[𝓝 w](G∘E.symm):=hHE.comp_tendsto E.symm.continuous.continuousAt
    obtain ⟨O,hO,hOo,hwO⟩:=_root_.mem_nhds_iff.mp hEq
    have hAE':∀ᵐ z:ℂ ∂volume,z∈O→DifferentiableAt ℂ A z:=by
      filter_upwards[hAE] with z hz hzO
      exact hz.congr_of_eventuallyEq (Filter.eventually_of_mem (hOo.mem_nhds hzO) hO)
    have hWeak:WeakActualGradientOn A O:=by
      intro φ hφ hcs _ v
      exact qc_weakActualGradient hA φ hφ hcs (subset_univ _) v
    have hHol:=holomorphicOn_of_weakGradient_ae_complex hOo hA.1.1.continuous.continuousOn hWeak hAE'
    exact ((hHol.differentiableAt (hOo.mem_nhds hwO)).congr_of_eventuallyEq hEq.symm).differentiableWithinAt
  exact ⟨E,b,hE,hK,hPrincipal,actual_removable_finite (hGD.continuous.comp E.symm.continuous) (hC.image E) hH⟩

end GeneralMultibrot.ActualPrimitivePseudoFiniteUniformization
