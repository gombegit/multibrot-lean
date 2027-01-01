/- Actual short selected depth: native raw sign excludes ZERO,
then materialize SAME raw earlier prefix, derive completed
physical contacts and obtain the final uniform VerifiedRecordData.
All choices made before the numerical decision are retained. -/
module
public import GeneralMultibrot.ActualB13H4NativeReferenceOnExactStage
public import GeneralMultibrot.ActualB13H4SelectedRawRetainedMiddle
public import GeneralMultibrot.ActualB13H4SelectedShortZeroExactIndices
public import GeneralMultibrot.ActualB13H4NamedContactsAfterRawDecision
public import GeneralMultibrot.ActualB13H4NamedShortContactsExactIndices
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLUniformPhysicalRegistrySize GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALRetainedTransverseMass GeneralMultibrot.ActualDLVerifiedRecordGain
open GeneralMultibrot.ActualDLLaggedPhysicalRecord
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.CanonicalJointOpenLift
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option autoImplicit false
set_option maxHeartbeats 6500000
local notation "Ipar"=>Ioo (0:ℝ) 1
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
local notation "MR" => GeneralMultibrot.CanonicalIdeal.FullMarkedFlower.M (Sel.selection.Mrect k)
local notation "W" => max (actualShiftedModelWidth M (j+i)+actualShiftedModelWidth M j) (actualShiftedModelWidth M (j+i+2))
variable [NeZero (towerPeriod 1 Sel.T'.relative (i+1))]
variable (F:OriginalFatStagePacket (hd:=hd) (X.G (j+i)).R (X.G (j+i+1)).R)
variable (Droot:ActualH4FatRootData Sel F)
variable (ht:1*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))
    (Tst:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (1*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x 1)
    (Gap:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (1*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
    (Ls:ActualH4LagSpecific Sel 1 ht Tst Gap)
    (St:ActualH4NativeStageExact Sel 1 ht Tst Gap Ls)
    (Pair:ActualH4LagFatPair Sel 1 ht Tst Gap Ls F Droot)
    (Common:ActualH4TargetCommon Sel)
    (Tar:ActualH4LagTarget Sel F Droot 1 ht Tst Gap Ls Pair Common)
    (Ready:ActualH4LagReady Sel F Droot 1 ht Tst Gap Ls Pair Common Tar)
    (Ref:ActualH4NativeReferenceExact Sel F Droot 1 ht Tst Gap Ls St Pair Common Tar Ready)
local notation "Xf" => actualSewnFineDomain Sel.A Sel.Rel (1*p) Tst.S

theorem actual_H4_selected_short_record_from_native
    (hED:∀z,E.chart z=parameterPhi d hd z)(hc:c∈RepellingInfinite d)(hb:∀n,T.q n≤b)
    (hδ:0<δ)(hδ':δ<1/8)
    (RetL:Set ℝ)(hRet:RetL⊆TL)
    (hMass:ENNReal.ofReal ((1-2*δ)*((MR).R.W-2))≤volume RetL)
    (MidRaw:∀x:RetL,LiteralLaggedMiddle (N:=physicalF (Sel.A.time.A (1*p)).D (actualSewnFineHole Sel.A Sel.Rel (1*p) Tst.S)) (YS:=Xf)
      (v:=fun r:ℝ=>actualH4RawSelectedV Sel 1 ht ⟨x.val,hRet x.property⟩
        (Set.projIcc 0 1 zero_le_one r))
      Ls.Cnear MR ((Gap ⟨x.val,hRet x.property⟩).st.1:ℝ))
    (hMidExact:∀x:RetL,(MidRaw x).β=Ls.α ⟨x.val,hRet x.property⟩∧
      (MidRaw x).t=((Gap ⟨x.val,hRet x.property⟩).st.2:ℝ))
    (uRaw xRaw ηRaw:RetL→ℝ)(hRaw:∀x,(MR).lower (uRaw x)=x.val+1)
    (hRawX:∀x,Ref.Es.k (xRaw x)=Ref.Eg.k (uRaw x))
    (hRawη:∀x,Ref.Et.k (ηRaw x)=Ref.Ep.k ((MidRaw x).β.path 0).re)
    (hSp:∀x,(17<xRaw x-Ref.xRef∧St.retNative.ν (ηRaw x)-St.retNative.ν Ref.ηRef≤xRaw x-Ref.xRef+1)∨
      (xRaw x-Ref.xRef< -17∧xRaw x-Ref.xRef-1≤St.retNative.ν (ηRaw x)-St.retNative.ν Ref.ηRef)):
    Nonempty (VerifiedRecordData ((MR).R.W-2) W (2*δ) (registryMax d b)
      (degreeMax d b) (dyadicMax d b) (3*(degreeMax d b:ℝ))):=by
  classical
  obtain ⟨hW,hX,hBase,hTL,hTLmass⟩:=actual_selected_record_original_rectangle Sel hδ hδ'
  have hBase':∀w∈FoliatedRectangleFlow.Bx ((MR).R.W-2),(R).D.q k w=Sel.Rel.marked.B.S.P ((R).a k).e ((MR).R.Φ (w+1)):=by simpa [hX] using hBase
  have hTL':RetL⊆Ioo 0 ((MR).R.W-2):=hRet.trans (by simpa [hX] using hTL)
  have hW₀:0≤W:=le_trans (actual_shifted_model_width_nonnegative M (j+i+2)) (le_max_right _ _)
  have hb₀:0<b:=by
    have hq:2≤T.q (j+i+1):=(T.stage (j+i+1)).S.q_ge
    have hqb:=hb (j+i+1);omega
  have hTime:=actual_uniform_relative_time_bound (s:=1) hb₀ (hb (j+i+1)) (hb (j+i+2)) (hb (j+i+3)) (by omega)
  obtain ⟨heM,hdy⟩:=actual_relative_dyadic_bound (d:=d) (by omega) (show T.q (j+i+1)≤localTimeMax b by simpa using hTime.1)
  obtain ⟨hWaveM,_⟩:=actual_relative_dyadic_bound (d:=d) (by omega)
    (show 2*(T.q (j+i+1)*T.q (j+i+2))≤localTimeMax b by simpa only[Nat.mul_assoc] using hTime.2.1)
  have heDy:((d^(T.q (j+i+1)):ℕ):ℝ)≤2^(dyadicMax d b):=
    (show ((d^(T.q (j+i+1)):ℕ):ℝ)≤(degreeMax d b:ℝ) from by exact_mod_cast heM).trans hdy
  have hWaveDy:((d^(2*(T.q (j+i+1)*T.q (j+i+2))):ℕ):ℝ)≤2^(dyadicMax d b):=
    (show ((d^(2*(T.q (j+i+1)*T.q (j+i+2))):ℕ):ℝ)≤(degreeMax d b:ℝ) from by exact_mod_cast hWaveM).trans hdy
  have hZero:∀x:RetL,(Gap ⟨x.val,hRet x.property⟩).st.1=0→False:=by
    intro x hx
    let z:TL:=⟨x.val,hRet x.property⟩
    have hxR:((Gap z).st.1:ℝ)=0:=by simpa using congrArg (fun v:I=>(v:ℝ)) hx
    have hMid:∀r∈Ipar,Ref.Eg.T (Ready.Jg ((actualProperPath (MidRaw x).β).extend r))=
      Ref.Eg.T ((MR).R.Φ (linePt x.val (r*(MidRaw x).t)+1)):=by
      intro r hr
      rw [(hMidExact x).1,(hMidExact x).2,Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
      have he:=Ready.rawPin z ⟨r,hr.1.le,hr.2.le⟩ hr
      rw [hxR,zero_add,sub_zero] at he
      exact congrArg Ref.Eg.T he
    exact actual_H4_selected_short_zero_impossible_exact_indices (tab:=towerPeriod 1 T.q (j+i+2)*1) (deg:=d^(1*T.q (j+i+1))) (eNative:=d^1) Sel (1*p) ht Tst
      (X.G (j+i)) (X.G (j+i+1)) (X.G (j+i+2)) F hED hc St.phase St.parent
      St.baseEq St.parentIn (Nat.mul_one _) (by simp only[Nat.one_mul]) (Nat.pow_one _) St.capEq St.root St.fineEq St.fineCompact St.fineConn
      St.Aprev (X.marked (j+i) St.parent) St.Ret St.Pal St.baseIn St.fineIn
      RetL hRet x (Gap z) hx Tst.S.S.S Sel.Rel.marked.B.S.S Ls.a ((R).a k) Ls.Cnear MR
      (hTL' x.property) hBase' Ref.fineDomain (MidRaw x)
      heM heDy hWaveM hWaveDy hW₀ St.prevBound St.old St.new Ref.RA Ref.RD St.retNative
      Ref.Ao Ref.Do Ref.Es Ref.Et Ref.Eg Ref.Ep Ref.Jnd Ref.Jnm Ref.Jni Ref.Jne Ref.Jnp Ref.JnIm
      Ref.square₀ Ref.square₁ Ref.refOcc Ref.refWS Ref.refGc Ref.refPair Ref.refContact Ref.refLimit
      (hRaw x) (hRawX x) (hRawη x) hMid (hSp x)
  obtain ⟨Seed,G,J,Mid,hG,hMid,hContact⟩:=actual_H4_named_contacts_after_raw_decision Sel 1 ht Tst Gap Ls St hc F
    hδ hδ' RetL hRet MidRaw hMidExact hZero Ref.RA Ref.RD Ref.Ao Ref.Do Ref.Es Ref.Et Ref.Eg Ref.Ep
    Ref.Jnd Ref.Jnm Ref.Jne Ref.Jnp Ref.square₀ Ref.square₁ Ready.rawPin uRaw xRaw ηRaw hRaw hRawX hRawη
  exact actual_H4_named_short_from_actual_contacts_exact_indices (tab:=towerPeriod 1 T.q (j+i+2)*1) (deg:=d^(1*T.q (j+i+1))) (eNative:=d^1) (X.G (j+i)) (X.G (j+i+1)) (X.G (j+i+2)) F hED hc hb
    St.phase St.parent St.parentIn (Nat.mul_one _) (by simp only[Nat.one_mul]) (Nat.pow_one _) St.capEq St.root St.fineEq St.fineCompact St.fineConn
    (St.baseEq ▸ St.baseIn) St.fineIn St.Aprev (X.marked (j+i) St.parent) St.Ret St.Pal
    (Sel.A.time.A 0) (Sel.A.time.incAt 0 (1*p) (Nat.zero_le _))
    Tst.S.S.S Sel.Rel.marked.B.S.S Ls.Cnear Ls.Cfar Ls.square MR hW
    (by rw[←hX];exact (R).D.rect.inj k) hBase' RetL hTL' Seed G hG J Mid
    hW₀ (by linarith) St.prevBound St.old St.new Ref.RA St.retNative St.oldBound hMass
    Ref.Jnd Ref.Jnm Ref.Jni Ref.Jne Ref.Jnp Ref.JnIm Ref.refOcc Ref.refWS Ref.refGc Ref.refPair Ref.refContact Ref.refLimit
    xRaw ηRaw hSp hContact

end GeneralMultibrot.ActualNormalizedFilledEnd
