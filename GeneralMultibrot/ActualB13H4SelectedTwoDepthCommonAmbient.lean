/- The two exact selected native stage packs share a physical
old parent Flower. Choose one common physical ambient ball
containing both complete earlier/lagged filled charts, the true
old Fat host, and any already chosen compact reference ranges.
The one old ordinary ring is retained for both depths. -/
module
public import GeneralMultibrot.ActualB13H4NativeStageExactLagSpecific
public import GeneralMultibrot.ActualB13H4SelectedStageAmbientBounds
public import GeneralMultibrot.ActualB13H4CommonTwoDepthAmbientRings
public import GeneralMultibrot.ActualPhaseAGlobalStarWidths
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex Metric Bornology unitInterval
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDLPhysicalMarkContext
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4400000
variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k
variable [NeZero (towerPeriod 1 Sel.T'.relative (i+1))]
variable (s₀ s₁:ℕ)(ht₀:s₀*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))(ht₁:s₁*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))
    (Tst₀:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s₀*(towerPeriod 1 Sel.T'.relative (i+1))) ht₀ (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x s₀)
    (Tst₁:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s₁*(towerPeriod 1 Sel.T'.relative (i+1))) ht₁ (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x s₁)
    (Gap₀:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s₀*(towerPeriod 1 Sel.T'.relative (i+1))) ht₀ (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst₀
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
    (Gap₁:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s₁*(towerPeriod 1 Sel.T'.relative (i+1))) ht₁ (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst₁
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
    (Ls₀:ActualH4LagSpecific Sel s₀ ht₀ Tst₀ Gap₀)(Ls₁:ActualH4LagSpecific Sel s₁ ht₁ Tst₁ Gap₁)
    (St₀:ActualH4NativeStageExact Sel s₀ ht₀ Tst₀ Gap₀ Ls₀)(St₁:ActualH4NativeStageExact Sel s₁ ht₁ Tst₁ Gap₁ Ls₁)
local notation "Gp" => X.G (j+i)
local notation "Gn" => X.G (j+i+1)
local notation "Bbase" => actualFlower (GeneralMultibrot.ActualGRLocalReturnShrink.MarkedReturnData.L (GeneralMultibrot.ActualALMeasuredSelection.StageCyclicData.R Gn)) St₀.phase
local notation "E₀" => Tst₀.S.P.D Ls₀.lo
local notation "E₁" => Tst₁.S.P.D Ls₁.lo
local notation "G" => X.G j
local notation "f₀" => (criticalIter d c)^[towerPeriod 1 T.q (j+i+2)*s₀]
local notation "f₁" => (criticalIter d c)^[towerPeriod 1 T.q (j+i+2)*s₁]

theorem actual_H4_selected_two_depth_common_ambient
    (hc:c∈RepellingInfinite d)(Fat:OriginalFatStagePacket (hd:=hd) (Gp).R (Gn).R)
    {Extra:Set ℂ}(hExtra:IsBounded Extra):
    ∃V:Set ℂ,TauCeti.IsJordanDomain V∧IsOpen V∧IsBounded V∧IsPreconnected Vᶜ∧
      ((G).Y {z:ℂ|greenPotential d c z<1} (s₀*p)∪(G).K (s₀*p))⊆V∧((G).Y {z:ℂ|greenPotential d c z<1} (s₁*p)∪(G).K (s₁*p))⊆V∧
      ((G).Y {z:ℂ|greenPotential d c z<1} 0∪(G).K 0)⊆V∧
      (f₀⁻¹'flowerComplement (Gp).R.L 1∪St₀.B)⊆V∧
      (f₁⁻¹'flowerComplement (Gp).R.L 1∪St₁.B)⊆V∧
      (Fat.C St₀.phase).K⊆V∧Extra⊆V∧
      St₁.phase=St₀.phase∧
      ∃Ao:RingCoordinates V Bbase,
      ∃RAo:ReflectedOrdinaryEnd Ao.theta Ao.P Ao.h,
      ∃Eg:EndTransport (Sel.Rel.marked.B.S.P ((R).a k).e) Ao.P (Sel.A.time.A 0).Q
        (Sel.Rel.marked.B.S.h ((R).a k).e) Ao.h,
      Nonempty (RingCoordinates V E₀)∧Nonempty (RingCoordinates V E₁)∧
      Nonempty (RingCoordinates (Sel.A.time.A 0).D ((Sel.A.time.A 0).H ''Bbase))∧
      Nonempty (RingCoordinates (Sel.A.time.A (s₀*p)).D ((Sel.A.time.A (s₀*p)).H ''E₀))∧
      Nonempty (RingCoordinates (Sel.A.time.A (s₁*p)).D ((Sel.A.time.A (s₁*p)).H ''E₁)):=by
  classical
  let kNear:=(R).selected.Ref.ref.Dmod.arc.e
  have hPh:St₁.phase=St₀.phase:=Fin.ext (St₁.phaseExact.trans St₀.phaseExact.symm)
  obtain ⟨_,hTD,_,hR₀,hT,hA₀⟩:=actual_H4_selected_stage_ambient_bounds Sel hc s₀ Tst₀.S kNear Ls₀.lo
    St₀.parent St₀.Aprev St₀.fineIn
  obtain ⟨_,_,_,hR₁,_,hA₁⟩:=actual_H4_selected_stage_ambient_bounds Sel hc s₁ Tst₁.S kNear Ls₁.lo
    St₁.parent St₁.Aprev St₁.fineIn
  have hFat:IsBounded (Fat.C St₀.phase).K:=(Fat.C St₀.phase).Kgeom.1.isBounded
  have hBase:Bbase⊆(G).K 0:=St₀.baseEq ▸ Sel.Rel.marked.coarseSub kNear
  obtain ⟨V,hJV,hVo,hVb,hVf,hR₀V,hR₁V,hTV,hA₀V,hA₁V,hExV,⟨Ao⟩,Do₀,Do₁,⟨Told⟩,Rnew₀,Rnew₁⟩:=
    actual_H4_common_two_depth_ambient_rings (Sel.A.time.A (s₀*p)) (Sel.A.time.A (s₁*p))
      (Sel.A.time.A 0) St₀.Aprev St₁.Aprev hR₀ hR₁ hT hA₀ hA₁ (hFat.union hExtra)
      hBase (Tst₀.S.P.sub Ls₀.lo) (Tst₁.S.P.sub Ls₁.lo)
      ((Gn).compact St₀.phase) ((Gn).conn St₀.phase) ((Gn).full St₀.phase) ((Gn).nontrivial St₀.phase)
      (Tst₀.S.P.compact Ls₀.lo) (Tst₀.S.P.conn Ls₀.lo) (Tst₀.S.P.full Ls₀.lo) (Tst₀.S.P.nontrivial Ls₀.lo)
      (Tst₁.S.P.compact Ls₁.lo) (Tst₁.S.P.conn Ls₁.lo) (Tst₁.S.P.full Ls₁.lo) (Tst₁.S.P.nontrivial Ls₁.lo)
  let T₀:=Sel.A.time.A 0
  let YT:=physicalDomain T₀.D (fun idx=>T₀.H ''relativeCoarsePhysical Sel.A Sel.Rel idx)
  have hY₀:YT⊆T₀.D\T₀.H ''Bbase:=by
    intro z hz
    exact ⟨hz.1,fun h=>hz.2 (mem_iUnion.2 ⟨kNear,St₀.baseEq.symm ▸ h⟩)⟩
  let U₀:UniversalEnd YT (𝓝ˢ (T₀.H ''Bbase)) (Sel.Rel.marked.B.S.θ kNear)
    (Sel.Rel.marked.B.S.P ((R).a k).e) (Sel.Rel.marked.B.S.h ((R).a k).e):=by
    rw[(R).selected.Ref.near,←St₀.baseEq]
    exact Sel.Rel.marked.B.S.Uend kNear
  obtain ⟨Eg⟩:=actual_H4_canonical_sewn_to_original_ring T₀ hTD hBase
    (fun z hz=>hTV (Or.inl hz)) (fun z hz=>hTV (Or.inr hz)) Told Ao U₀ hY₀
  obtain ⟨RAo⟩:=actual_ordinary_reflected_log (Y:=V \ Bbase) Ao.exteriorPair (fun _ hz=>hz.2) Ao.chart
  exact ⟨V,hJV,hVo,hVb,hVf,hR₀V,hR₁V,hTV,hA₀V,hA₁V,
    (fun z hz=>hExV (Or.inl hz)),(fun z hz=>hExV (Or.inr hz)),hPh,
    Ao,RAo,Eg,Do₀,Do₁,⟨Told⟩,Rnew₀,Rnew₁⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
