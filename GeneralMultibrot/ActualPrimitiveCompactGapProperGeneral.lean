/- Genuine open restriction of an actual compact positive gap is a
proper map of the actual thin exterior. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactProperOpenGeneral
public import GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
public import GeneralMultibrot.ActualPrimitiveAttachedClassRecovery
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveCompactProperOpenGeneral
open GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (actual_proper_open_tail)
namespace GeneralMultibrot.ActualPrimitiveCompactGapProperGeneral
variable {F:Set ℂ}
theorem actual_compact_gap_proper(a:C(I₀,ℂ))(ha:Proper F a):IsProperMap (openGap a ha):=by
  let H:C(I₀×I₀,ℂ):=⟨a∘Prod.snd,a.continuous.comp continuous_snd⟩
  have hH:∀s,Proper F (H.curry s):=fun s=>ha
  have hp:=actual_compact_family_proper H hH
  apply actual_proper_open_tail _ ((openFamily_cont H hH).comp (continuous_const.prodMk continuous_id))
  intro C hC
  obtain ⟨δ,hδ,hA⟩:=proper_avoids_uniform (openFamily H hH) hp hC
  exact ⟨δ,hδ,fun t ht=>hA 0 t ht⟩
end GeneralMultibrot.ActualPrimitiveCompactGapProperGeneral
#print axioms GeneralMultibrot.ActualPrimitiveCompactGapProperGeneral.actual_compact_gap_proper
