/- One open physical reference neighborhood of the two actual
whole parent materials in all genuine sewn charts. Every
reference point there lifts by precisely the previously
chosen physical H's; near/far and short/long may use their
own actual source embeddings while sharing the target. -/
module
public import GeneralMultibrot.ActualDLH4BothFatPhasesCommonEarlier
public import GeneralMultibrot.ActualDLH4LiteralMatchedSewnHalfActual
@[expose] public section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualDLRealAttachment
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection

variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N:ℕ}(A:PhysicalLagContext G V A₀ N)

theorem actual_H4_common_physical_reference_neighborhood (t:ℕ)
    (Lt:LagEmbeddedDisk A t)(L₀:LagEmbeddedDisk A 0)
    {Y B P:Set ℂ}(Aprev:FilledEnd Y B)
    (hP₀:P⊆G.K 0)(hPB:P⊆B):
    ∃W:Set ℂ,IsOpen W∧P⊆W∧W⊆Aprev.V∧W⊆(A.time.A t).V∧W⊆(A.time.A 0).V∧
      MapsTo (A.time.A t).H W (Lt.O A)∧MapsTo (A.time.A 0).H W (L₀.O A):=by
  let Bt:=A.time.A t
  let B₀:=A.time.A 0
  let W:=(((Aprev.V∩Bt.V)∩B₀.V)∩Bt.H⁻¹'(Lt.O A))∩B₀.H⁻¹'(L₀.O A)
  have hW:IsOpen W:=((((Aprev.Vjordan.isOpen.inter Bt.Vjordan.isOpen).inter B₀.Vjordan.isOpen).inter
    (Lt.openO.preimage Bt.H.continuous)).inter (L₀.openO.preimage B₀.H.continuous))
  have hPt:P⊆G.K t:=hP₀.trans (G.nested_caps (Nat.zero_le _))
  have hPW:P⊆W:=by
    intro z hz
    exact ⟨⟨⟨⟨Aprev.KV (hPB hz),Bt.KV (hPt hz)⟩,B₀.KV (hP₀ hz)⟩,
      Lt.cap (Bt.HC ▸ mem_image_of_mem _ (hPt hz))⟩,
      L₀.cap (B₀.HC ▸ mem_image_of_mem _ (hP₀ hz))⟩
  exact ⟨W,hW,hPW,fun z hz=>hz.1.1.1.1,fun z hz=>hz.1.1.1.2,fun z hz=>hz.1.1.2,
    fun z hz=>hz.1.2,fun z hz=>hz.2⟩

end GeneralMultibrot.ActualALMeasuredSelection
