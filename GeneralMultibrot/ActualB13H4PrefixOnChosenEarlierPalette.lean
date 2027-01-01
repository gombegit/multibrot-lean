/- The decision at the two physical depths may need the old
and new native rings before positivity of the split is proved.
Consequently materialization must accept the already chosen
actual palette, rather than call a fresh earlier chart producer
after zero split is excluded. This theorem preserves that
literal chart, the exact prior geometry and the retained labels. -/
module
public import GeneralMultibrot.ActualB13SelectedH4SameEarlierPalette
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3100000

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
attribute [local instance] selectedPeriodNonzero
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k
local notation "a" => Sel.selection.selected.Ref.ref.Dmod.arc.e
local notation "Kb" => relativeCoarsePhysical Sel.A Sel.Rel

theorem actual_H4_prefix_on_chosen_earlier_palette
    (t:ℕ)(ht:t≤l){u:ℕ}
    (Tst:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x u)
    {Y B V L:Set ℂ}(Aprev:FilledEnd Y B)
    (Pal:CoherentDoubleSewnPalette (Sel.A.time.A t) Aprev V L)
    (hB:Kb a⊆B)
    (RetL:Set ℝ)(hRet:RetL⊆TL)
    (Gap:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ∀x:RetL,ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
          ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩)
    (hPositive:∀x:RetL,0<((Gap x).st.1:ℝ)):
    letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
    let R₀:=Sel.A.time.A t
    let T₀:=Sel.A.time.A 0
    let I₀:=Sel.A.time.incAt 0 t (Nat.zero_le _)
    ∃Seed:PrefixSeed (r:=(R).D.X k) (q:=(R).D.q k) (B₀:=Kb a) R₀ T₀ I₀
      (actualNativeDoubleSewnCap Pal),
    ∃G:RetL→SelectedLaggedPrefix R₀ T₀ I₀ (actualNativeDoubleSewnCap Pal) Seed,
      (∀x,(G x).x=x.val)∧(∀x,(G x).p∈B)∧
      (∀x:RetL,∀v:ℝ,(G x).v v=
        actualSelectedDepthPath Sel.A ht
          ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γ
          ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γmem
          (Set.projIcc 0 1 zero_le_one v))∧
    ∃J:∀x,LiteralSecondPrefix (G x),∀x:RetL,(G x).s=((Gap x).st.1:ℝ):=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  have hBK:B⊆(X.G j).K t:=fun z hz=>Pal.oldCap.symm ▸ (Pal.earlierSub hz).1
  have hZ:(Sel.A.time.A t).D \ (Sel.A.time.A t).H ''((X.G j).K t∩L)
      ⊆(Sel.A.time.A t).D:=diff_subset
  exact actual_selected_record_literal_prefix_family Sel RetL hRet t ht Tst Gap hPositive
      (actualNativeDoubleSewnCap Pal) hBK hB hZ

end GeneralMultibrot.ActualNormalizedFilledEnd
