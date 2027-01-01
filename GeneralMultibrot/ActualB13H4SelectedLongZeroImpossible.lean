/- Apply the raw zero-inclusive access mechanism directly to
one ORIGINAL selected literal leaf, before any positive prefix
or second-sewn initial lift exists. The endpoint is the same
base flower of the already chosen earlier palette. Both exact
canonical old/new projections are retained for the short/long
zero contradiction, with the identical raw proper β. -/
module
public import GeneralMultibrot.ActualB13H4NamedPrefixAfterRawDecision
public import GeneralMultibrot.ActualB13H4SelectedDomainExclusions
public import GeneralMultibrot.ActualDLH4RawZeroLaggedMiddleAccess
public import GeneralMultibrot.ActualB13H4SelectedZeroAccess
public import GeneralMultibrot.ActualDLH4FixedFatShortRawZero
public import GeneralMultibrot.ActualDLH4FixedFatLongRawZero
public import GeneralMultibrot.ActualDLH4RawZeroSelectedShortContact
public import GeneralMultibrot.ActualDynamicalBoettcher
public import GeneralMultibrot.ActualPhaseAFlowerGrowth
public import GeneralMultibrot.ActualPhaseAGlobalStarWidths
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
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalQuadCore (S bx_pt)
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
open GeneralMultibrot.ActualPhaseAGlobalStarWidths (flowerComplement)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000
local notation "Ipar"=>Ioo (0:ℝ) 1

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

theorem actual_H4_selected_long_zero_impossible
    (t:ℕ)(ht:t≤l){u:ℕ}
    (Tst:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x u)
    {V L Ephys B:Set ℂ}
    (Gp:StageCyclicData T (j+i))(Gn:StageCyclicData T (j+i+1))(Ga:StageCyclicData T (j+i+2))
    (Fat:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (hED:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)
    (k':Fin (towerPeriod 1 T.q (j+i+2)))(i':Fin (towerPeriod 1 T.q (j+i+1)))
    (hBaseEq:Kb a=actualFlower Gn.R.L k')
    (hParent:actualFlower Gn.R.L k'⊆actualFlower Gp.R.L i')
    {sRet:ℕ}{xRoot yRoot:ℂ}
    (hK:B=connectedComponentIn (((criticalIter d c)^[towerPeriod 1 T.q (j+i+2)*sRet])⁻¹'actualFlower Gp.R.L i') xRoot)
    (hRoot:((criticalIter d c)^[towerPeriod 1 T.q (j+i+2)*sRet]) xRoot∈actualFlower Gp.R.L i')
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[towerPeriod 1 T.q (j+i+2)*sRet])⁻¹'actualFlower Gn.R.L k') yRoot)
    (hEc:IsCompact Ephys)(hEp:IsPreconnected Ephys)
    (Aprev:FilledEnd (((criticalIter d c)^[towerPeriod 1 T.q (j+i+2)*sRet])⁻¹'flowerComplement Gp.R.L 1) B)
    (Bprev:FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L i'))
    (Rret:MarkedReturn Aprev Bprev ((criticalIter d c)^[towerPeriod 1 T.q (j+i+2)*sRet]) (d^(sRet*T.q (j+i+1))))
    (Pal:CoherentDoubleSewnPalette (Sel.A.time.A t) Aprev V L)
    (hBE:Kb a⊆Ephys)(hEB:Ephys⊆B)
    (RetL:Set ℝ)(hRet:RetL⊆TL)(x:RetL)
    (Gap:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
        (R).D (R).Mrect t ht (R).initial (R).returns (R).H1 (R).Good (R).Leaf (R).Wset (R).GC (R).x Tst
          ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩)
    (hZero:Gap.st.1=0)
    {ι κ:Type*}{YS YC:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{h':κ→ℝ}
    (HS:Sys YS N P h)(HT:Sys YC N' Q h')
    (α:Arc P h)(β:Arc Q h'){F:ℂ→ℂ}
    (C₁:MarkedCoverIso (P α.e) (Q β.e) F (h α.e) (h' β.e))
    (MR:MarkedFlower HT β)
    (hx:x.val∈Ioo 0 (MR.R.W-2))
    (hBase:∀w∈FoliatedRectangleFlow.Bx (MR.R.W-2),(R).D.q k w=Q β.e (MR.R.Φ (w+1)))
    (hYS:YS⊆(Sel.A.time.A t).D\(Sel.A.time.A t).H ''Ephys)
    (MidRaw:letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
      LiteralLaggedMiddle (N:=N) (YS:=YS)
        (v:=fun v:ℝ=>actualSelectedDepthPath Sel.A ht
          ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γ
          ((R).Leaf ⟨(k,x.val),((R).selected.sub (hRet x.property)).1.1⟩).γmem
          (Set.projIcc 0 1 zero_le_one v))
        C₁ MR (Gap.st.1:ℝ))

    (hb:∀n,T.q n≤b)
    (hsDiv:T.q (j+i+2)∣sRet)(hsLo:3*T.q (j+i+2)+10≤sRet)
    (hsHi:sRet<4*T.q (j+i+2)+10)(hD:36<d^sRet)
    (Bnext:∀r:Fin (towerPeriod 1 T.q (j+i+3)),FilledEnd (flowerComplement Ga.R.L 1) (actualFlower Ga.R.L r))
    {W:ℝ}(hW:0≤W)(hPrev:Bprev.h⁻¹≤W)(hNext:(Bnext Ga.center).h⁻¹≤W)
    (Aold:RingCoordinates Aprev.D (Aprev.H ''actualFlower Gn.R.L k'))
    (Anew:RingCoordinates Aprev.D (Aprev.H ''Ephys))
    (NR:NativeReturnData (d:=d) (t:=towerPeriod 1 T.q (j+i+2)*sRet) (e:=d^sRet) (c:=c) Aprev Anew Aold)
    (RD:ReflectedOrdinaryEnd Anew.theta Anew.P Anew.h)
    (R₀:ReflectedOrdinaryEnd NR.source.theta NR.source.P NR.source.h)
    (R₁:ReflectedOrdinaryEnd NR.target.theta NR.target.P NR.target.h)
    {uRef:ℂ}(ΓRef:Path ((Fat.C k').H.symm ((Fat.fat k').V (sRet+1)).x) uRef)
    (hΓRef:∀t:I,0<t→ΓRef t∈Ephysᶜ)
    (hΓRefi:InjOn ΓRef (Icc (0:I) ⟨1/8,by norm_num,by norm_num⟩))
    {η₀:ℝ}(hOrd:Tendsto (Anew.theta∘Aprev.H∘ΓRef.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase η₀)))
    {Wnew Enew:Set ℂ}(Do:RingCoordinates Wnew Enew)
    (Et:EndTransport Anew.P Do.P Aprev.Q Anew.h Do.h)
    (Ep:EndTransport (P α.e) Do.P (Sel.A.time.A t).Q (h α.e) Do.h)
    {η:ℝ}(hη:Et.k η=Ep.k (MidRaw.β.path 0).re)
    (hNear:|NR.ν η-NR.ν η₀|≤(18:ℝ)):False:=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  obtain ⟨z,hz,_,r₀,hr₀,q,Γ,hEmb,hOff,hNew,hOld⟩:=
    actual_H4_selected_zero_access_on_chosen_palette Sel t ht Tst Aprev Pal hBE hEB
      RetL hRet x Gap hZero HS HT α β C₁ MR hx hBase hYS MidRaw
  have hB:actualFlower Gn.R.L k'⊆Ephys:=hBaseEq ▸ hBE
  have hzB:z∈actualFlower Gn.R.L k':=hBaseEq ▸ hz
  exact (actual_H4_fixed_fat_long_raw_off_base Gp Gn Ga Fat hED hc hb k' i' hParent
    sRet hsDiv hsLo hsHi hD hK hRoot hE hEc hEp hB hEB Aprev Bprev Rret Bnext
    hW hPrev hNext Aold Anew NR RD R₀ R₁ ΓRef hΓRef hΓRefi hOrd
    HS α Do Et Ep MidRaw.β Γ (hBE hz) hOff
    (show ContinuousOn (fun v:ℝ=>r₀*v) Ipar from by fun_prop)
    (fun v hv=>⟨mul_pos hr₀.1 hv.1,
        (mul_le_of_le_one_right hr₀.1.le hv.2.le).trans_lt hr₀.2⟩)
    (actual_positive_scale_lower_nhds hr₀.1) hNew hη hNear) hzB

end GeneralMultibrot.ActualNormalizedFilledEnd
