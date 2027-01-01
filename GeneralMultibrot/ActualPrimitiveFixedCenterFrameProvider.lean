/- A true primitive defining center provides a uniform family of
original linked returns for ALL elements of its global marked class.
The fixed-center copy record is used only to certify the center's
absolute primitive basin geometry, NEVER to infer that the candidate
parameter being framed belongs to that copy.
This isolates the geometric data needed by global compact census
without asserting an excessive height law for arbitrary centers. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalCopyLinkedCorridorFrameProvider
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
open GeneralMultibrot.ActualPrimitiveOriginalCopyLinkedCorridorFrameProvider
open GeneralMultibrot.ActualPrimitiveLinkedCenterFromNarrowCopy
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
namespace GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
set_option autoImplicit false

def FixedCenterFrameProvider (d n:ℕ)(a:ℂ):Prop:=
    ∃b B C ρ:ℝ,0<b∧0<B∧0<C∧0≤ρ∧ρ<1∧
      ∀{b' B' C' ρ':ℝ}(hb':b'≤b)(hB':B≤B')(hC':C≤C')(hρ':ρ≤ρ'),
      ∀{Ymodel:Set ℂ}(hp:2≤n+1){c σ:ℂ}(hσ:σ^(d-1)=(d:ℂ)^n)(hc:c∈multibrotSet d)
      (R:MarkedReturnData d (n+1) c)
      (hSep:∀i<n+1,∀j<n+1,i≠j→Disjoint ((criticalIter d c)^[i] ''littleFill R.L)
        ((criticalIter d c)^[j] ''littleFill R.L))
      (hLink:∀U:Set ℂ,IsOpen U→littleFill R.L⊆U→Linked d (n+1) c U a)
      {m:ℂ}(hm:m∈Ymodel)
      (H:ℂ≃ₜℂ)(βH:BeltramiCoeff)(hH:IsQCAnalytic H βH)(hH0:H 0=0)
      (hHmap:H ''littleFill R.L=filledJuliaSet d m)
      {U:Set ℂ}(hU:IsOpen U)(hKU:littleFill R.L⊆U)
      (hHconj:∀z∈U,H ((criticalIter d c)^[n+1] z)=criticalIter d m (H z))
      (hHhy:∀ᵐ z:ℂ,z∈littleFill R.L→DifferentiableAt ℂ H z),
      ∃T:CorridorFrame d Ymodel b' B' C' ρ',∃R':MarkedReturnData d (n+1) c,
        let α:=(scalePolynomial d n σ).eval c
        α≠0∧T.P=actualReturn d n σ c∧T.a=m∧
        T.L.U=(fun z:ℂ=>α*z) ''R'.L.U∧T.L.V=(fun z:ℂ=>α*z) ''R'.L.V∧
        fill T.L=(fun z:ℂ=>α*z) ''littleFill R'.L∧littleFill R'.L=littleFill R.L∧
        R'.L.V⊆ball (0:ℂ) 8∧
        (∀i,0 < i → i<n+1→Disjoint ((criticalIter d c)^[i] ''R'.L.U) R'.L.V)∧
        (∀U:Set ℂ,IsOpen U→littleFill R'.L⊆U→Linked d (n+1) c U a)

theorem actual_fixed_center_frame_provider_of_primitive_copy {d n:ℕ}(hd:2≤d)
    {a:ℂ}(Copy:PrimitiveCopyMember (p:=n+1) hd a):
    FixedCenterFrameProvider d n a:=by
  obtain ⟨b,B,C,ρ,hb,hB,hC,hρ,hρ1,hFrame⟩:=actual_uniform_original_copy_linked_corridor_frames hd
  refine ⟨b,B,C,ρ,hb,hB,hC,hρ,hρ1,?_⟩
  intro b' B' C' ρ' hb' hB' hC' hρ' Ymodel hp c σ hσ hc R hSep hLink m hm H βH hH hH0 hHmap U hU hKU hHconj hHhy
  exact hFrame hb' hB' hC' hρ' hp hσ hc R hSep hLink Copy hm H βH hH hH0 hHmap hU hKU hHconj hHhy

end GeneralMultibrot.ActualPrimitiveFixedCenterFrameProvider
