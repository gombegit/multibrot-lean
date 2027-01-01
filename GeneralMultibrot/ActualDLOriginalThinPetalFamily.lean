/-
The full genuine inverse-petal partition of BOTH selected
thin bouquets. Count every marked sheet in the old normalized
p-return, giving r*d^s per bouquet, never d^(p*s).
Every thin source petal receives its true absolute next-level
value phase and an actual eventual-divider attachment.
Source-only recovery.
-/
module
public import GeneralMultibrot.ActualDLOriginalThinComponents
public import GeneralMultibrot.ActualDLContextThinInversePetals
@[expose] public section
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualDLContextChainAttachments GeneralMultibrot.ActualDLContextThinInversePetals
open GeneralMultibrot.ActualDLPreimageAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLThinTargetFlowerIndex GeneralMultibrot.ActualDLPhysicalNoSpiralRegistry
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 3300000

structure OriginalThinPetalFamily {d n p q r s:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    {Z:MarkedReturnData d ((p*q)*r) c}
    {F:OriginalFatStagePacket (hd:=hd) O N}{k:Fin p}
    {B K Ephys:Set ℂ}{Tr:OriginalPrunedTargets (n:=n) O N Z F k B}
    (V:OriginalThinComponents (s:=s) (K:=K) (Ephys:=Ephys) F k Tr) where
  ι:Fin 2→Type
  finite:∀v,Finite (ι v)
  index:∀v,ι v→Fin r
  U:∀v,ι v→Set ℂ
  card:∀v,Nat.card (ι v)≤r*d^s
  whole:∀v,V.E v=⋃i:ι v,U v i
  facts:∀v i,U v i⊆V.E v∧IsCompact (U v i)∧IsConnected (U v i)∧IsPreconnected (U v i)ᶜ∧
    (U v i).Nontrivial∧U v i⊆filledJuliaSet d c∧AttachedMarked hd c Tr.y' (U v i)∧
    ((criticalIter d c)^[p*s]) ''U v i=(criticalIter d c)^[(index v i).val*(p*q)+V.target.val+1] ''littleFill Z.L∧
    ∀z∈U v i,U v i=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'
      ((criticalIter d c)^[(index v i).val*(p*q)+V.target.val+1] ''littleFill Z.L)) z

theorem actual_original_thin_petals {d n p q r s:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    {Z:MarkedReturnData d ((p*q)*r) c}
    {F:OriginalFatStagePacket (hd:=hd) O N}{k:Fin p}
    {B K Ephys:Set ℂ}{Tr:OriginalPrunedTargets (n:=n) O N Z F k B}
    (V:OriginalThinComponents (s:=s) (K:=K) (Ephys:=Ephys) F k Tr)
    (hc:c∈RepellingInfinite d):Nonempty (OriginalThinPetalFamily V):=by
  classical
  let f:=criticalIter d c
  let C:=F.C k
  let B':Fin r→Set ℂ:=fun l=>f^[l.val*(p*q)+V.target.val+1] ''littleFill Z.L
  have hMu:cycleMultiplier d c Tr.y' (p*q)≠0:=
    norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ Tr.per.periodic)).ne')
  have hB(l:Fin r):IsCompact (B' l)∧IsConnected (B' l)∧IsPreconnected (B' l)ᶜ∧(B' l).Nontrivial∧
      B' l⊆filledJuliaSet d c∧AttachedMarked hd c Tr.y' (B' l):=by
    obtain ⟨a,b,c,d,e,g,_⟩:=actual_arbitrary_marked_child_phase hc.1 Z Tr.level Tr.per hMu Tr.phaseFixed
      (l.val*(p*q)+V.target.val+1)
    exact ⟨a,b,c,d,e,g⟩
  have hOne(v:Fin 2):∃ι:Type,∃hι:Finite ι,∃I:ι→Fin r,∃U:ι→Set ℂ,
      Nat.card ι≤r*d^s∧V.E v=⋃i:ι,U i∧
      ∀i:ι,U i⊆V.E v∧IsCompact (U i)∧IsConnected (U i)∧IsPreconnected (U i)ᶜ∧
        (U i).Nontrivial∧U i⊆filledJuliaSet d c∧AttachedMarked hd c Tr.y' (U i)∧
        f^[p*s] ''U i=B' (I i)∧∀z∈U i,U i=connectedComponentIn ((f^[p*s])⁻¹'B' (I i)) z:=by
    have hWK:V.E v⊆C.K:=(V.geom v).1.trans ((F.fat k).physicalP _).2.2.2.2
    exact actual_context_thin_inverse_petals C hWK B' hB Tr.level.avoidOrbit Tr.level.pos
      Tr.per hMu Tr.level.gap.1 Tr.phaseFixed (fun z hz=>by simpa only [B',actualFlower] using V.comp v z hz)
  choose ι hι I U hCard hWhole hFacts using hOne
  exact ⟨⟨ι,hι,I,U,hCard,hWhole,hFacts⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
