/- Core upper semicontinuity for the entire genuine linked graph.
The graph compactness proof alone is not enough for localization: a
nearby point may be represented by a different domain. We retain its
actual normalized fill in the raw-frame limit, then use uniqueness of
the marked return's true core. No own-copy identification or global
Kiwi impression theorem is used.

Jaswal, The size of primitive copies of the Multibrot sets and local
connectivity, DOI 10.5281/zenodo.25428419, Lemma 4.2. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
public import GeneralMultibrot.ActualPrimitiveGlobalLinkedGraphCompact
public import GeneralMultibrot.ActualPrimitiveMarkedSameCoreFromHybrid
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveCenterRadius GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveGlobalLinkedGraph GeneralMultibrot.ActualPrimitiveGlobalLinkedGraphCompact
open GeneralMultibrot.ActualPrimitiveMarkedSameCoreFromHybrid
open GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
namespace GeneralMultibrot.ActualPrimitiveGlobalLinkedGraphUpperCore
set_option autoImplicit false
set_option maxHeartbeats 4500000

def GlobalLinkedWitness {d p:ℕ}{a:ℂ}(q:ℂ × ℂ)
    (R:MarkedReturnData d p q.1):Prop:=
    (∀i<p,∀j<p,i≠j→Disjoint ((criticalIter d q.1)^[i] ''littleFill R.L)
      ((criticalIter d q.1)^[j] ''littleFill R.L))∧
    (∀V:Set ℂ,IsOpen V→littleFill R.L⊆V→Linked d p q.1 V a)∧
    ∃J:ℂ≃ₜℂ,∃β:BeltramiCoeff,IsQCAnalytic J β∧J 0=0∧
      J ''littleFill R.L=filledJuliaSet d q.2∧
      ∃O:Set ℂ,IsOpen O∧littleFill R.L⊆O∧
        (∀z∈O,J ((criticalIter d q.1)^[p] z)=criticalIter d q.2 (J z))∧
        (∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ J z)

theorem actual_global_linked_core_upper_local {d n:ℕ}(hd:2≤d)(hp:2≤n+1)
    (σ:ℂ)(hσ:σ^(d-1)=(d:ℂ)^n)(a:ℂ)(hFrames:FixedCenterFrameProvider d n a)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀y∈Y,y∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d y b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    {q₀:ℂ × ℂ}(hGraph:q₀∈GlobalLinkedGraph d (n+1) a Y)
    (R₀:MarkedReturnData d (n+1) q₀.1)
    {Q:Set ℂ}(hQ:IsOpen Q)
    (hK:(fun z:ℂ=>(scalePolynomial d n σ).eval q₀.1*z) ''littleFill R₀.L⊆Q):
    ∀ᶠ q in 𝓝 q₀,q∈GlobalLinkedGraph d (n+1) a Y→
      ∀R:MarkedReturnData d (n+1) q.1,GlobalLinkedWitness (a:=a) q R→
        (fun z:ℂ=>(scalePolynomial d n σ).eval q.1*z) ''littleFill R.L⊆Q:=by
  let A:ℂ→ℂ:=fun c=>(scalePolynomial d n σ).eval c
  let B:Set (ℂ × ℂ):={q|q∈GlobalLinkedGraph d (n+1) a Y∧
    ∃R:MarkedReturnData d (n+1) q.1,GlobalLinkedWitness (a:=a) q R∧
      ¬(fun z:ℂ=>A q.1*z) ''littleFill R.L⊆Q}
  by_contra hNo
  have hFr:∃ᶠ q in 𝓝 q₀,q∈B:=by
    by_contra hNoB
    have hEv:=not_frequently.1 hNoB
    apply hNo
    filter_upwards[hEv] with q hq hG R hR
    by_contra hBad
    exact hq (show q∈B from ⟨hG,R,hR,hBad⟩)
  obtain ⟨q,hq,hLim⟩:=mem_closure_iff_seq_limit.1
    (mem_closure_iff_frequently.2 hFr)
  have hRData(j:ℕ):∃R:MarkedReturnData d (n+1) (q j).1,
      GlobalLinkedWitness (a:=a) (q j) R∧
        ¬(fun z:ℂ=>A (q j).1*z) ''littleFill R.L⊆Q:=(hq j).2
  choose R hR hBad using hRData
  obtain ⟨Rlim,hGlim,hUpper⟩:=actual_global_linked_graph_limit_and_core hd hp σ hσ a hFrames hY hYM hClass hLim R
      (fun j=>⟨(hq j).1.1,(hq j).1.2.1,hR j⟩)
  obtain ⟨hy₀,hc₀,Rref,hSep,hLink,J,β,hJ,hJ0,hJImg,O,hO,hKO,hConj,hAE⟩:=hGraph
  have hRef:=actual_same_marked_core_from_one_hybrid hd (by omega:0<n+1) hc₀ (hYM hy₀)
    Rref R₀ J hJImg hO hKO hConj
  have hLimEq:=actual_same_marked_core_from_one_hybrid hd (by omega:0<n+1) hc₀ (hYM hy₀)
    Rref Rlim J hJImg hO hKO hConj
  have hFit:(fun z:ℂ=>A q₀.1*z) ''littleFill Rlim.L⊆Q:=by
    rw[←hLimEq,hRef]
    exact hK
  obtain ⟨j,hgood⟩:=(hUpper Q hQ hFit).exists
  exact hBad j hgood

end GeneralMultibrot.ActualPrimitiveGlobalLinkedGraphUpperCore
