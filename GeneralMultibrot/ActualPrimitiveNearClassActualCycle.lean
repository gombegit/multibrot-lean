/- Recovered exact actual compact cycle record. The original
existence proof of actual_near_class_primitive_cycle has NOT yet
been reconstructed in this isolated source delta. No existence
theorem is postulated. -/
module
public import GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
public import Mathlib.Analysis.Calculus.ContDiff.Operations
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
namespace GeneralMultibrot.ActualPrimitiveNearClassActualCycle

structure ActualCycle (d p:ℕ)(c:ℂ)(D:AdmissibleSource d p c)(Z:ℂ)(K:Set ℂ)(b e:ℝ) where
  φ:ℂ≃ₜℂ
  Q:ℂ→ℂ
  C:Set ℂ
  compact:IsCompact C
  source:C⊆D.E
  close:C⊆(fun z:ℂ=>Z*z) ''thickening b K
  fix:φ 0=0
  eq:∀z,φ z=z+Q z
  smooth:ContDiff ℝ 1 Q
  derivative:∀z,‖fderiv ℝ Q z‖≤e
  off:∀z∉C,φ z=z
  equiv:∀ω z:ℂ,ω^d=1→φ (ω*z)=ω*φ z
  phaseCompact:∀i,IsCompact (((criticalIter d c∘φ)^[i]) ''((fun z:ℂ=>Z*z) ''K))
  phaseConnected:∀i,IsPreconnected (((criticalIter d c∘φ)^[i]) ''((fun z:ℂ=>Z*z) ''K))
  phaseFull:∀i<p,IsPreconnected ((((criticalIter d c∘φ)^[i]) ''((fun z:ℂ=>Z*z) ''K))ᶜ)
  phaseNontrivial:∀i<p,(((criticalIter d c∘φ)^[i]) ''((fun z:ℂ=>Z*z) ''K)).Nontrivial
  phaseDisjoint:∀i<p,∀j<p,i≠j→Disjoint (((criticalIter d c∘φ)^[i]) ''((fun z:ℂ=>Z*z) ''K))
    (((criticalIter d c∘φ)^[j]) ''((fun z:ℂ=>Z*z) ''K))
  returnEq:((criticalIter d c∘φ)^[p]) ''((fun z:ℂ=>Z*z) ''K)=((fun z:ℂ=>Z*z) ''K)
  complete:(criticalIter d c∘φ)⁻¹'((criticalIter d c∘φ) ''((fun z:ℂ=>Z*z) ''K))=((fun z:ℂ=>Z*z) ''K)
  distortion:∀(z:ℂ)(L n:ℕ),n≤L*p→∃A:ℝ,0≤A∧∀v:ℂ,
    A*(1-e)^L*‖v‖≤‖fderiv ℝ ((criticalIter d c∘φ)^[n]) z v‖∧
    ‖fderiv ℝ ((criticalIter d c∘φ)^[n]) z v‖≤A*(1+e)^L*‖v‖

end GeneralMultibrot.ActualPrimitiveNearClassActualCycle
