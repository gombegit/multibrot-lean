/- The two exact radial tails of the canonical attached path approach
the true original end filters uniformly, including non-locally
connected compact source holes. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalRawAttachment
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveCanonicalRawAttachment
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (revJ)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J)
namespace GeneralMultibrot.ActualPrimitiveCanonicalAttachmentEnds
set_option maxHeartbeats 2400000
variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)
variable (a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)
variable (β:J→trimmed H L (fun _=>0))
variable (e:ι)(he:0<a e)(z:ℂ)
include ha he in
theorem actual_canonical_low_end
    (hTail:∀t:J,(t:ℝ)≤1/3→(β t:ℂ)=P e (originalZ a e z (3*(t:ℝ)))):
    ∀O∈N e,∃δ>0,∀t:J,(t:ℝ)<δ→(β t:ℂ)∈O:=by
  intro O hO
  obtain ⟨η,hη,hL⟩:=(H.af e).low O hO
  let δ:=min (1/3:ℝ) (η/(3*a e))
  have hp:0<3*a e:=mul_pos (by norm_num) he
  refine ⟨δ,lt_min (by norm_num) (div_pos hη hp),fun t ht=>?_⟩
  have ht₀:(t:ℝ)≤1/3:=ht.le.trans (min_le_left _ _)
  rw [hTail t ht₀]
  apply hL
  · exact S_mono ((L.half e).trans (half_le_self (H.pos e).le))
      (originalZ_low H L a ha e z he (mul_pos (by norm_num) t.property.1) (by linarith))
  · have he':(t:ℝ)<η/(3*a e):=ht.trans_le (min_le_right _ _)
    have hh: (t:ℝ)*(3*a e)<η:=(lt_div_iff₀ hp).1 he'
    simpa [originalZ,mul_assoc,mul_comm,mul_left_comm] using hh
include ha he in
theorem actual_canonical_high_end
    (hTail:∀t:J,2/3≤(t:ℝ)→(β t:ℂ)=P e (originalZ a e z (3*(1-(t:ℝ))))):
    ∀O∈N e,∃δ>0,∀t:J,1-δ<(t:ℝ)→(β t:ℂ)∈O:=by
  have hTail':∀t:J,(t:ℝ)≤1/3→(β (revJ t):ℂ)=P e (originalZ a e z (3*(t:ℝ))):=by
    intro t ht
    rw [hTail (revJ t) (by change 2/3≤1-(t:ℝ);linarith)]
    congr 2
    change 3*(1-(1-(t:ℝ)))=3*(t:ℝ);ring
  intro O hO
  obtain ⟨δ,hδ,hL⟩:=actual_canonical_low_end H L a ha (β∘revJ) e he z hTail' O hO
  refine ⟨δ,hδ,fun t ht=>?_⟩
  have hh:=hL (revJ t) (by change 1-(t:ℝ)<δ;linarith)
  change (β (revJ (revJ t)):ℂ)∈O at hh
  have he':revJ (revJ t)=t:=Subtype.ext (by change 1-(1-(t:ℝ))=t;ring)
  rwa [he'] at hh
end GeneralMultibrot.ActualPrimitiveCanonicalAttachmentEnds
#print axioms GeneralMultibrot.ActualPrimitiveCanonicalAttachmentEnds.actual_canonical_low_end
#print axioms GeneralMultibrot.ActualPrimitiveCanonicalAttachmentEnds.actual_canonical_high_end
