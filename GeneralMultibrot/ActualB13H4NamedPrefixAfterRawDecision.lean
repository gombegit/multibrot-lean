/- All objects needed for the two-depth raw decision, including
the marked fine middle, are chosen before the split is known
positive. After the actual winning native zero obstruction,
materialize the literal G/J on that already chosen Aprev/Pal.
Transport the same raw middle and the measured width to the
named reindexed source used by short/long registry consumers.
No second choice of a palette, gap, fine middle, or leaf. -/
module
public import GeneralMultibrot.ActualB13H4PrefixOnChosenEarlierPalette
public import GeneralMultibrot.ActualB13H4NamedLiteralRecordPrefix
public import GeneralMultibrot.ActualDLRawSplitPositive
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLDoubleSewnPrefixSeed GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualDLLaggedPhysicalRecord
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

/-- Changing only the dependent indexing of an actual middle
does not change the proper lift β or its upper split parameter.
Retain both fields explicitly for the native contact theorem. -/
theorem actual_H4_reindex_raw_middle_literal
    {ι κ:Type*}{YS YC:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{h':κ→ℝ}
    {α:Arc P h}{β:Arc Q h'}{F:ℂ→ℂ}
    (C:MarkedCoverIso (P α.e) (Q β.e) F (h α.e) (h' β.e))
    {HT:Sys YC N' Q h'}(MR:MarkedFlower HT β)
    {v v':ℝ→ℂ}{s s':ℝ}(hV:v'=v)(hS:s'=s)
    (Mid:LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=v) C MR s):
    ∃Mid':LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=v') C MR s',
      Mid'.β=Mid.β∧Mid'.t=Mid.t:=by
  cases hV
  cases hS
  exact ⟨Mid,rfl,rfl⟩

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

theorem actual_H4_named_prefix_after_raw_decision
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
    {ι κ:Type*}{YS YC:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{h':κ→ℝ}
    {α:Arc P h}{β:Arc Q h'}{F:ℂ→ℂ}
    (C₁:MarkedCoverIso (P α.e) (Q β.e) F (h α.e) (h' β.e))
    {HT:Sys YC N' Q h'}(MR:MarkedFlower HT β)
    (hr:(R).D.X k=MR.R.W-2)
    (MidRaw:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ∀x:RetL,LiteralLaggedMiddle (N:=N) (YS:=YS)
        (v:=fun v:ℝ=>actualSelectedDepthPath Sel.A ht
          ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γ
          ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γmem
          (Set.projIcc 0 1 zero_le_one v))
        C₁ MR ((Gap x).st.1:ℝ))
    (hZero:∀x:RetL,(Gap x).st.1=0→False):
    letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
    let R₀:=Sel.A.time.A t
    let T₀:=Sel.A.time.A 0
    let I₀:=Sel.A.time.incAt 0 t (Nat.zero_le _)
    let R':=reindexFilled Pal.oldDomain Pal.oldCap R₀
    let I':=reindexNestedInclusion Pal.oldDomain Pal.oldCap rfl rfl I₀
    ∃Seed:PrefixSeed (r:=MR.R.W-2) (q:=(R).D.q k) (B₀:=Kb a) R' T₀ I' Pal.C,
    ∃G:RetL→SelectedLaggedPrefix R' T₀ I' Pal.C Seed,
      (∀x,(G x).x=x.val)∧(∀x,(G x).p∈B)∧
    ∃J:∀x,LiteralSecondPrefix (G x),
    ∃Mid:∀x,LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G x).v) C₁ MR (G x).s,
      (∀x:RetL,(Mid x).β=(MidRaw x).β∧(Mid x).t=(MidRaw x).t)∧
      (∀x:RetL,(G x).s=((Gap x).st.1:ℝ))∧
      (∀x:RetL,∀v:ℝ,(G x).v v=
        actualSelectedDepthPath Sel.A ht
          ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γ
          ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γmem
          (Set.projIcc 0 1 zero_le_one v)):=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  have hp:∀x:RetL,0<((Gap x).st.1:ℝ):=
    fun x=>actual_H4_raw_positive_split_of_zero_impossible (Gap x).st (hZero x)
  obtain ⟨Seed,G,hG,hPB,hv,J,hs⟩:=
    actual_H4_prefix_on_chosen_earlier_palette Sel t ht Tst Aprev Pal hB RetL hRet Gap hp
  have Mid(x:RetL):LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G x).v) C₁ MR (G x).s:=by
    have he:(G x).v=fun v:ℝ=>actualSelectedDepthPath Sel.A ht
      ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γ
      ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γmem
      (Set.projIcc 0 1 zero_le_one v):=funext (hv x)
    rw[he,hs x]
    exact MidRaw x
  obtain ⟨Seed',G',hG',_,J',_,hExact⟩:=actual_H4_named_literal_record_prefix (N:=N)
    Pal (Sel.A.time.A 0) (Sel.A.time.incAt 0 t (Nat.zero_le _)) C₁ MR hr RetL Seed G hG J Mid
  have hSameV(x:RetL):(G' x).v=fun v:ℝ=>actualSelectedDepthPath Sel.A ht
      ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γ
      ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γmem
      (Set.projIcc 0 1 zero_le_one v):=(hExact x).2.2.2.1.trans (funext (hv x))
  have hSameS(x:RetL):(G' x).s=((Gap x).st.1:ℝ):=(hExact x).2.1.trans (hs x)
  have hMiddle(x:RetL):=actual_H4_reindex_raw_middle_literal (N:=N) C₁ MR (hSameV x) (hSameS x) (MidRaw x)
  choose Mid' hMiddle' using hMiddle
  exact ⟨Seed',G',hG',fun x=>(hExact x).2.2.1.symm ▸ hPB x,J',Mid',hMiddle',
    hSameS,
    fun x v=>(congrFun (hExact x).2.2.2.1 v).trans (hv x v)⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
