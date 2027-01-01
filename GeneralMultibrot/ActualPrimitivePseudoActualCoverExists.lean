/- Uniform height bound on the exact corrected prepared diagram, from
its actual fully specified Cover candidate and the remaining genuine
corrected retained alignment. The finite distortion factor is fixed
before p. No scalar height premise is introduced. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoFullCover
public import GeneralMultibrot.ActualPrimitiveGeneralAlignmentAmplification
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
open GeneralMultibrot.ActualPrimitivePseudoCycleMarkData
open GeneralMultibrot.ActualPrimitiveCycleIndex
namespace GeneralMultibrot.ActualPrimitivePseudoActualCoverExists
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem actual_horizon_degree_bound (d:ℕ):d^horizon d ≤ islandDegreeBound d:=by
  let m:=d^horizon d
  have hF:1≤m.factorial:=Nat.factorial_pos m
  have hP:1≤m.factorial^horizon d:=one_le_pow₀ hF
  unfold islandDegreeBound
  calc m≤m.factorial:=Nat.self_le_factorial m
       _=m.factorial^1:=by simp
       _≤m.factorial^(m.factorial^horizon d):=pow_le_pow_right₀ hF hP

variable {d p:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable {H:GeneralMultibrot.CanonicalIdeal.Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {Λ w Wout:ℝ}{B:Arcs p Λ w Wout 53}{b:B.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=horizon d) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D B b hneq)
local notation "BB"=>PseudoPrepared.base hd C H D B b hneq Q (actual_horizon_degree_bound d)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)

include Ex in
/-- There exists an actual Cover on the literal prepared Base. This
does not yet assert the upper retained alignment; the construction is
only the corrected source-level full Cover candidate. -/
theorem actual_cover_exists:
    Nonempty (Cover BB (fun D v e=>GeneralMultibrot.RouteOrder.actualTraceClassBound D (horizon d) v e)):=by
  let O:=Q.O.outer
  obtain ⟨n,u,⟨W⟩⟩:=actual_pseudo_measured_galois_frame_exists (τ:=horizon d) O hd
  obtain ⟨T,hT⟩:=actual_frame_factor_charts O hd u W
  let z₀:=(baseRegEquiv (P:=π (τ:=horizon d) O) (x₀:=commonPoint (τ:=horizon d) O)
    (m:=n) (covered (τ:=horizon d) O hd) u 1).val
  exact ⟨actualCover Q Ex u W T hT z₀ (actual_horizon_degree_bound d)⟩

end GeneralMultibrot.ActualPrimitivePseudoActualCoverExists
