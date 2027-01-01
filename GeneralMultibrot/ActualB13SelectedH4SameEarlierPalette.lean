/- One selected depth test, its literal low coarse phase and its
actual earlier filled-cap chart determine the same double-sewn
palette AND all retained positive prefix leaves. In particular
the native second prefix is constructed with the cap of this
very palette, and not with an independently chosen filled end.
All degree and reservoir bounds depend only on the original
bounded tower and its exact selected lag width. -/
module
public import GeneralMultibrot.ActualB13SelectedPhysicalEarlierCapBudget
public import GeneralMultibrot.ActualB13SelectedRecordLiteralPrefix
public import GeneralMultibrot.ActualB13H4LiteralDoubleSewnReindex
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology MeasureTheory unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLUniformPhysicalRegistrySize
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower (MarkedReturn)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4700000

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

theorem actual_selected_H4_same_earlier_palette
    (hED:∀z,E.chart z=parameterPhi d hd z)
    (hc:c∈RepellingInfinite d)(hb:∀n,T.q n≤b)
    (s:ℕ)(hs:s≤10*b)(hShort:s≤4*T.q (j+i+2)+10)
    (ht:s*p≤l){u:ℕ}
    (Tst:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x u)
    (RetL:Set ℝ)(hRet:RetL⊆TL)
    (Gap:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ∀x:RetL,ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect (s*p) ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
          ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩)
    (hPositive:∀x:RetL,0<((Gap x).st.1:ℝ)):
    letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
    let W:=max (actualShiftedModelWidth M (j+i)+actualShiftedModelWidth M j)
      (actualShiftedModelWidth M (j+i+2))
    let Gp:=X.G (j+i)
    let Gn:=X.G (j+i+1)
    let Ga:=X.G (j+i+2)
    let t:=s*T.q (j+i+1)*towerPeriod 1 T.q (j+i+1)
    let F:=(criticalIter d c)^[t]
    let Bbase:=Kb a
    let V:=F⁻¹'{z:ℂ|greenPotential d c z<1}
    let L:=F⁻¹'(⋃r,actualFlower Gp.R.L r)
    let R₀:=Sel.A.time.A (s*p)
    let T₀:=Sel.A.time.A 0
    let I₀:=Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)
    ∃k':Fin (towerPeriod 1 T.q (j+i+2)),Bbase=actualFlower Gn.R.L k'∧
    ∃r:Fin (towerPeriod 1 T.q (j+i+1)),Bbase⊆actualFlower Gp.R.L r∧
    let B:=connectedComponentIn (F⁻¹'actualFlower Gp.R.L r) ((criticalIter d c)^[r.val] Gp.y)
    ∃Aprev:FilledEnd (F⁻¹'ActualPhaseAGlobalStarWidths.flowerComplement Gp.R.L 1) B,
      Nonempty (MarkedReturn Aprev (X.marked (j+i) r) F (d^(s*T.q (j+i+1))))∧
      Bbase⊆B∧
      (∃ν:Fin Tst.S.P.m,Tst.S.P.index ν=a∧Bbase⊆Tst.S.P.D ν∧Tst.S.P.D ν⊆B)∧
      ∃Ring:RingCoordinates Aprev.D (Aprev.H ''Bbase),
        Ring.h⁻¹≤(degreeMax d b:ℝ)*W∧
        ((X.marked (j+i) r).h)⁻¹≤W∧
        ((X.marked (j+i+2) Ga.center).h)⁻¹≤W∧
      ∃Pal:CoherentDoubleSewnPalette R₀ Aprev V L,
      ∃Seed:PrefixSeed (r:=(R).D.X k) (q:=(R).D.q k) (B₀:=Bbase) R₀ T₀ I₀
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
  dsimp only
  obtain ⟨k',hk',r,hr,Aprev,Ret,hB,hFine,Ring,hRing,hPrev,hNext,⟨Pal⟩⟩:=
    actual_selected_physical_earlier_cap_budget X hED hc hb Sel s hs hShort Tst.S a
  let F:ℂ→ℂ:=(criticalIter d c)^[s*T.q (j+i+1)*towerPeriod 1 T.q (j+i+1)]
  let B:=connectedComponentIn (F⁻¹'actualFlower (X.G (j+i)).R.L r)
    ((criticalIter d c)^[r.val] (X.G (j+i)).y)
  let L:=F⁻¹'(⋃v,actualFlower (X.G (j+i)).R.L v)
  have hBK:B⊆(X.G j).K (s*p):=fun z hz=>Pal.oldCap.symm ▸ (Pal.earlierSub hz).1
  have hZ:(Sel.A.time.A (s*p)).D \ (Sel.A.time.A (s*p)).H ''((X.G j).K (s*p)∩L)
      ⊆(Sel.A.time.A (s*p)).D:=diff_subset
  obtain ⟨Seed,G,hG,hP,hv,J,hJ⟩:=
    actual_selected_record_literal_prefix_family Sel RetL hRet (s*p) ht Tst Gap hPositive
      (actualNativeDoubleSewnCap Pal) hBK hB hZ
  exact ⟨k',hk',r,hr,Aprev,Ret,hB,hFine,Ring,hRing,hPrev,hNext,Pal,Seed,G,hG,hP,hv,J,hJ⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
