/- Uniform height bound on the exact corrected prepared diagram, from
its actual fully specified Cover candidate and the remaining genuine
corrected retained alignment. The finite distortion factor is fixed
before p. No scalar height premise is introduced. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFullCover
public import GeneralMultibrot.ActualPrimitiveNonemptyAlignmentAmplification
public import GeneralMultibrot.ActualPrimitivePseudoActualCoverExists
public import GeneralMultibrot.ActualPrimitiveDegreeOnlyCorrection
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveWalkLossFull
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitiveRetainedAlignment GeneralMultibrot.PrimitiveWalkRetentionFull
open GeneralMultibrot.ActualPrimitiveGeneralAlignmentAmplification GeneralMultibrot.ActualPrimitiveDegreeOnlyCorrection
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoFrameSelection GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
open GeneralMultibrot.ActualPrimitivePseudoFrameChart GeneralMultibrot.ActualPrimitivePseudoFullCover
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData GeneralMultibrot.ActualPrimitiveNonemptyAlignmentAmplification
open GeneralMultibrot.ActualPrimitivePseudoActualCoverExists
open GeneralMultibrot.ActualPrimitiveCycleIndex
namespace GeneralMultibrot.ActualPrimitivePseudoHeightFromNonemptyAlignment
set_option autoImplicit false
set_option maxHeartbeats 4000000

variable {d p:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:GeneralMultibrot.CanonicalIdeal.Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {Λ w Wout:ℝ}{B:Arcs p Λ w Wout 53}{b:B.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=horizon d) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D B b hneq)
local notation "BB"=>PseudoPrepared.base hd C H D B b hneq Q (actual_horizon_degree_bound d)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)

/-- Generic exact retained nonempty input. The actual center alignment
produced by the transported-center route satisfies this, with no
assertion that A.M equals the corrected-map sphere Sys. -/
def NonemptyRetainedUpper:Prop:=
  ∀(C' r:ℕ)(c₀ am:ℝ)(R:Set (BB).Leaf),Retained BB C' r c₀ am R→R.Nonempty→100≤c₀*w→
    ∃A:SegmentAlign (BB).toArcs (BB).Leaf (p*horizon d),Nonempty (RawMeasuredSegments BB A R)

/-- Reduction to the source's exact four losses, selecting a single
positive amplification constant before all periods and corrections. -/
theorem actual_uniform_height_from_nonempty_upper (d:ℕ)(hd:2≤d):
    ∃ν:ℝ,0<ν∧∀{p:ℕ}[NeZero p](hp:2≤p){c:ℂ}{φ:ℂ≃ₜℂ}{U:Set ℂ}
      {K:Fin p→Set ℂ}{C:PhysicalHoles U K}
      {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
      {H:GeneralMultibrot.CanonicalIdeal.Sys (physicalDomain U K) (physicalF U K) P h}
      {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
      {Λ w Wout:ℝ}{B:Arcs p Λ w Wout 53}{b:B.Arc→Arc P h}
      {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
      (Q:PseudoPrepared (τ:=horizon d) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D B b hneq)
      (Ex:EndExhaustion (U:=U) (K:=K) P h)
      (hR:NonemptyRetainedUpper Q)
      (hOut:Wout=1/h none)(hOuter:1/h none≤(2*Real.pi)/Real.log 2)
      (κ:ℝ)(hκ:1≤κ)(hκ':κ≤1.05)
      (hWidth:w=(1/h (some (phase 0)))/κ),
      ν≤h (some (phase 0)):=by
  obtain ⟨C₀,hC₀,hAmp⟩:=actual_primitive_amplification_from_nonempty_alignment d hd
    (fun D v e=>GeneralMultibrot.RouteOrder.actualTraceClassBound D (horizon d) v e) (Cerr:=53) (by norm_num)
  let Wcap:ℝ:=(2*Real.pi)/Real.log 2
  let ν:ℝ:=C₀/(1.05*(1+Wcap))
  have hcap:0≤Wcap:=by dsimp[Wcap];positivity
  have hν:0<ν:=div_pos hC₀ (by positivity)
  refine ⟨ν,hν,?_⟩
  intro p _ hp c φ U K C P h H m a D Λ w Wout B b hneq Q Ex hR hOut hOuter κ hκ hκ' hWidth
  obtain ⟨E⟩:=PseudoPrepared.actual_extra hd C H D B b hneq Q (actual_horizon_degree_bound d)
  obtain ⟨Cov⟩:=actual_cover_exists Q Ex
  have hBound:C₀*((p:ℝ)*w)-(p:ℝ)≤Wout:=by
    apply hAmp p hp Λ w Wout (PseudoPrepared.base hd C H D B b hneq Q (actual_horizon_degree_bound d)) E Cov
    exact hR
  have hh:0<h (some (phase 0)):=H.pos _
  have hScale:h (some (phase 0))*(κ*w)=1:=by rw[hWidth];field_simp [hh.ne',show κ≠0 by linarith]
  exact actual_height_from_uniform_width_amplification (by omega:0<p) hC₀ B.w_pos hcap
    (hOut.symm ▸ hOuter) hκ hκ' hh hScale hBound

end GeneralMultibrot.ActualPrimitivePseudoHeightFromNonemptyAlignment
