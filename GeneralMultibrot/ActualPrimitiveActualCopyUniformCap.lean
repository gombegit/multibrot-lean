/- Uniform actual normalized-critical parameter cap from the
identity-corrected physical return. Nonroot original copies
use the SAME measured height, true phase-safe annular collars,
and exact order-d normalization. The exceptional root extends
by compact continuum density and continuity of the actual
parameter polynomial; no arbitrary cap root census is assumed. -/
module
public import GeneralMultibrot.ActualPrimitiveUniformOriginalCopyPhaseSafe
public import GeneralMultibrot.ActualPrimitiveInnerCollarTransport
public import GeneralMultibrot.ActualPrimitiveBoundaryRootOmission
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Polynomial Bornology
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveUniformOriginalCopyPhaseSafe
open GeneralMultibrot.ActualPrimitiveInnerCollarTransport
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualPrimitiveBoundaryRootOmission
namespace GeneralMultibrot.ActualPrimitiveActualCopyUniformCap
set_option maxHeartbeats 2500000

theorem actual_original_normalized_cap_from_actual_copy {d:ℕ}(hd:2≤d)
    :
    ∃C:ℝ,0<C∧∀{n:ℕ}(hp:2≤n+1){c a σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)
      (hc:c∈multibrotSet d)(Copy:PrimitiveCopyMember (p:=n+1) hd a)(R:MarkedReturnData d (n+1) c)
      (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))
      (hLink:∀W:Set ℂ,IsOpen W→littleFill R.L⊆W→Linked d (n+1) c W a),
      ‖(normalizedCriticalPolynomial d n σ).eval c‖<C:=by
  obtain ⟨s,hs,hSafe⟩:=actual_uniform_original_copy_phase_safe hd
  obtain ⟨C,hC,hCap⟩:=actual_normalized_value_bound_from_ring_height hd hs
  refine ⟨C,hC,?_⟩
  intro n hp c a σ hσ hc Copy R hSep hLink
  obtain ⟨R',hFill,hUJ,hVJ,hBound,hPhase,C₀,hC₀,C₁,hC₁,C₂,hC₂⟩:=hSafe hp hc R hSep hLink Copy
  obtain ⟨D₁,D₂,ω,hω,hNormal⟩:=actual_little_return_disk_power hd (by omega) R'.L R'.component
    R'.connected R'.bounded R'.full R'.skip R'.zero
  obtain ⟨hK,hKc,hKf,hKn⟩:=actual_little_fill_geometry hd (by omega) R.L R.component R.bounded R.full R.skip R.zero
  have hKV:littleFill R.L⊆R'.L.V:=by
    rw[←hFill]
    exact (littleFill_subset_U R'.L).trans (subset_closure.trans R'.L.closureIn)
  exact hCap hσ R'.L D₁ D₂ hω hNormal R'.zero R'.bounded hK hKc hFill.subset hKV C₁ hC₁.ge

/-- Extend the uniform original normalized cap to the actual
whole compact connected copy, including its unique attaching
root. The actual same-center link and phase-safe returns are
needed only on the nonroot copy points. -/
theorem actual_whole_actual_copy_normalized_cap {d:ℕ}(hd:2≤d)
    :
    ∃L:ℝ,0<L∧∀{n:ℕ}(hp:2≤n+1){σ a root:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)
      (Copy:PrimitiveCopyMember (p:=n+1) hd a)
      {N:Set ℂ}(hN:IsCompact N)(hNc:IsPreconnected N)(hNon:N.Nontrivial)
      (hRoot:root∈frontier N)(hNM:N⊆multibrotSet d)
      (hActual:∀c∈N\{root},∃R:MarkedReturnData d (n+1) c,
        (∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
          ((criticalIter d c)^[j] ''littleFill R.L))∧
        ∀W:Set ℂ,IsOpen W→littleFill R.L⊆W→Linked d (n+1) c W a),
      ∀c∈N,‖(normalizedCriticalPolynomial d n σ).eval c‖<L:=by
  obtain ⟨C,hC,hCap⟩:=actual_original_normalized_cap_from_actual_copy hd
  refine ⟨C+1,by linarith,?_⟩
  intro n hp σ a root hσ Copy N hN hNc hNon hRoot hNM hActual c hc
  let F:ℂ→ℂ:=fun z=>(normalizedCriticalPolynomial d n σ).eval z
  have hF:Continuous F:=(normalizedCriticalPolynomial d n σ).continuous
  let S:Set ℂ:={z|‖F z‖≤C}
  have hS:IsClosed S:=isClosed_le hF.norm continuous_const
  have hOff:N\{root}⊆S:=by
    intro z hz
    obtain ⟨R,hSep,hLink⟩:=hActual z hz
    exact (hCap hp hσ (hNM hz.1) Copy R hSep hLink).le
  have hRootS:root∈S:=
    (hS.closure_subset_iff.2
      (show frontier N\{root}⊆S from fun z hz=>hOff ⟨hN.isClosed.closure_eq ▸ frontier_subset_closure hz.1,hz.2⟩))
      (actual_frontier_no_isolated_point hN hNc hNon hRoot)
  have hCS:c∈S:=by
    by_cases he:c=root
    · exact he.symm ▸ hRootS
    · exact hOff ⟨hc,he⟩
  exact hCS.trans_lt (by linarith)
end GeneralMultibrot.ActualPrimitiveActualCopyUniformCap
