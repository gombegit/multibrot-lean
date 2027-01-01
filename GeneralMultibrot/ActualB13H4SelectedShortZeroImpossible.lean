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

theorem actual_H4_selected_short_zero_impossible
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
    {xRoot yRoot:ℂ}
    (hK:B=connectedComponentIn (((criticalIter d c)^[towerPeriod 1 T.q (j+i+2)])⁻¹'actualFlower Gp.R.L i') xRoot)
    (hRoot:((criticalIter d c)^[towerPeriod 1 T.q (j+i+2)]) xRoot∈actualFlower Gp.R.L i')
    (hE:Ephys=connectedComponentIn (((criticalIter d c)^[towerPeriod 1 T.q (j+i+2)])⁻¹'actualFlower Gn.R.L k') yRoot)
    (hEc:IsCompact Ephys)(hEp:IsPreconnected Ephys)
    (Aprev:FilledEnd (((criticalIter d c)^[towerPeriod 1 T.q (j+i+2)])⁻¹'flowerComplement Gp.R.L 1) B)
    (Bprev:FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L i'))
    (Rret:MarkedReturn Aprev Bprev ((criticalIter d c)^[towerPeriod 1 T.q (j+i+2)]) (d^(T.q (j+i+1))))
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

    {Dmax m:ℕ}(heM:d^(T.q (j+i+1))≤Dmax)(heDy:((d^(T.q (j+i+1)):ℕ):ℝ)≤2^m)
    (hWaveM:d^(2*(T.q (j+i+1)*T.q (j+i+2)))≤Dmax)
    (hWaveDy:((d^(2*(T.q (j+i+1)*T.q (j+i+2))):ℕ):ℝ)≤2^m)
    {W:ℝ}(hW:0≤W)(hPrev:Bprev.h⁻¹≤W)
    (Aold:RingCoordinates Aprev.D (Aprev.H ''actualFlower Gn.R.L k'))
    (Anew:RingCoordinates Aprev.D (Aprev.H ''Ephys))
    (RA:ReflectedOrdinaryEnd Aold.theta Aold.P Aold.h)
    (RD:ReflectedOrdinaryEnd Anew.theta Anew.P Anew.h)
    (NR:NativeReturnData (d:=d) (t:=towerPeriod 1 T.q (j+i+2)) (e:=d) (c:=c) Aprev Anew Aold)
    {Vold Bold Vnew Bnew:Set ℂ}(Ao:RingCoordinates Vold Bold)(Do:RingCoordinates Vnew Bnew)
    (Es:EndTransport Aold.P Ao.P Aprev.Q Aold.h Ao.h)
    (Et:EndTransport Anew.P Do.P Aprev.Q Anew.h Do.h)
    (Eg:EndTransport (Q β.e) Ao.P (Sel.A.time.A 0).Q (h' β.e) Ao.h)
    (Ep:EndTransport (P α.e) Do.P (Sel.A.time.A t).Q (h α.e) Do.h)
    {J Jg ℒ:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (CanonicalQuadCore.S Anew.h))
    (Jm:MapsTo J (CanonicalQuadCore.S Anew.h) (CanonicalQuadCore.S Aold.h))
    (Ji:InjOn J (CanonicalQuadCore.S Anew.h))
    (Je:∀z∈CanonicalQuadCore.S Anew.h,Aold.P (J z)=Anew.P z)
    (Jp:∀z∈CanonicalQuadCore.S Anew.h,J (z+1)=J z+1)
    (JIm:J '' CanonicalQuadCore.S Anew.h=CanonicalQuadCore.S Aold.h∩(Aold.P ⁻¹'(Aprev.H ''Ephys))ᶜ)
    (hSq₀:∀z∈CanonicalQuadCore.S (h α.e),Eg.T (Jg z)=ℒ (Ep.T z))
    (hSq₁:∀z∈CanonicalQuadCore.S Anew.h,Es.T (J z)=ℒ (Et.T z))
    {a₀ η₀:ℝ}{w₀:ℂ}(hOcc:MixedContactLabel (T:=Aprev.H ''Ephys) Aold RA a₀ w₀)
    (hw₀:w₀∈CanonicalQuadCore.S Aold.h)
    {g₀ ξ₀:ℝ→ℂ}(gc₀:ContinuousOn g₀ (Icc 0 1))
    (hg₀:∀t∈Ipar,ξ₀ t∈CanonicalQuadCore.S Anew.h∧g₀ t=J (ξ₀ t))
    (hC₀:ContactWitness Aold.h Anew.h J a₀ (g₀ 0))
    (hη₀:Tendsto ξ₀ (𝓝[>] (0:ℝ)) (𝓝 (η₀:ℂ)))
    {uRaw xRaw η:ℝ}(hu:MR.lower uRaw=x.val+1)
    (hX:Es.k xRaw=Eg.k uRaw)(hη:Et.k η=Ep.k (MidRaw.β.path 0).re)
    (hMid:∀r∈Ipar,Eg.T (Jg ((actualProperPath MidRaw.β).extend r))=
      Eg.T (MR.R.Φ (linePt x.val (r*MidRaw.t)+1)))
    (hSpiral:(17<xRaw-a₀∧NR.ν η-NR.ν η₀≤xRaw-a₀+1)∨
      (xRaw-a₀< -17∧xRaw-a₀-1≤NR.ν η-NR.ν η₀)):False:=by
  classical
  letI:NeZero p:=⟨by have:=Sel.hp;omega⟩
  obtain ⟨z,hz,_,r₀,hr₀,q,Γ,hEmb,hOff,hNew,hOld⟩:=
    actual_H4_selected_zero_access_on_chosen_palette Sel t ht Tst Aprev Pal hBE hEB
      RetL hRet x Gap hZero HS HT α β C₁ MR hx hBase hYS MidRaw
  have hB:actualFlower Gn.R.L k'⊆Ephys:=hBaseEq ▸ hBE
  have hzB:z∈actualFlower Gn.R.L k':=hBaseEq ▸ hz
  have hZ:(Gap.st.1:ℝ)=0:=by simpa using congrArg (fun v:I=>(v:ℝ)) hZero
  have htPos:0<MidRaw.t:=by simpa only[hZ] using MidRaw.st
  obtain ⟨g,ξ,gc,h0,hPair,hLim⟩:=
    actual_H4_raw_zero_selected_short_contact HS HT α β MR Aold Anew RA RD Ao Do Es Et Eg Ep
      Jd Jm Je hSq₀ hSq₁ Aprev.Dopen ((Gn.compact k').image Aprev.H.continuous)
      (hEc.image Aprev.H.continuous) (image_mono hB) MidRaw.β hx htPos MidRaw.endLe
      hu hX hη hMid Γ (mem_image_of_mem Aprev.H hzB) (fun v hv=>hOff v hv.1)
      hr₀ hOld hNew
  exact actual_H4_fixed_fat_short_raw_zero_impossible (b:=b) Gp Gn Ga Fat hED hc k' i' hParent
    hK hRoot hE hEc hEp hB hEB Aprev Bprev Rret heM heDy hWaveM hWaveDy hW hPrev
    Aold Anew RA NR Jd Jm Ji Je Jp JIm hOcc hw₀ gc₀ hg₀ hC₀ hη₀ gc hPair h0 hLim hSpiral

end GeneralMultibrot.ActualNormalizedFilledEnd
