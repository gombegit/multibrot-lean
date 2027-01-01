/- Once the selected raw signed branch excludes split zero,
materialize the SAME positive named prefix and its completed
contacts. No new measured leaf, Fat stage, ring or canonical
middle is selected. All hContact fields needed by either final
VerifiedRecordData branch are discharged together. -/
module
public import GeneralMultibrot.ActualB13H4NativeStageExactLagSpecific
public import GeneralMultibrot.ActualB13H4SelectedRawRetainedMiddle
public import GeneralMultibrot.ActualB13H4ReindexNamedPrefixOriginalBase
public import GeneralMultibrot.ActualB13H4ExactRawMiddlePinToTransport
public import GeneralMultibrot.ActualB13H4SelectedDomainExclusions
public import GeneralMultibrot.ActualDLH4FatSelectedAttachmentRegions
public import GeneralMultibrot.ParameterRaysCore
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
open GeneralMultibrot.ActualDLContextFatBundle GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALRetainedTransverseMass GeneralMultibrot.ActualDLLaggedPhysicalRecord
open GeneralMultibrot.ActualDLDoubleSewnPrefixSeed GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5200000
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
variable [NeZero (towerPeriod 1 Sel.T'.relative (i+1))]
variable (s:ℕ)(ht:s*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))
    (Tst:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x s)
    (Gap:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
    (Ls:ActualH4LagSpecific Sel s ht Tst Gap)
    (St:ActualH4NativeStageExact Sel s ht Tst Gap Ls)
local notation "Gp" => X.G (j+i)
local notation "Gn" => X.G (j+i+1)
local notation "Bbase" => actualFlower (GeneralMultibrot.ActualGRLocalReturnShrink.MarkedReturnData.L (GeneralMultibrot.ActualALMeasuredSelection.StageCyclicData.R Gn)) St.phase
local notation "Ephys" => Tst.S.P.D Ls.lo
local notation "Wf" => St.B
local notation "MR" => GeneralMultibrot.CanonicalIdeal.FullMarkedFlower.M (Sel.selection.Mrect k)
local notation "b₀" => Sel.selection.a k
local notation "a₀" => Ls.a
local notation "P" => Tst.S.S.P
local notation "Q" => Sel.Rel.marked.B.S.P
local notation "h" => Tst.S.S.h
local notation "k₀" => Sel.Rel.marked.B.S.h
local notation "Xf" => actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S
local notation "R₀" => Sel.A.time.A (s*p)
local notation "T₀" => Sel.A.time.A 0
local notation "Inc" => Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)
local notation "R'" => reindexFilled St.Pal.oldDomain St.Pal.oldCap R₀
local notation "I'" => reindexNestedInclusion St.Pal.oldDomain St.Pal.oldCap rfl rfl Inc

theorem actual_H4_named_contacts_after_raw_decision
    (hc:c∈RepellingInfinite d)
    (Fat:OriginalFatStagePacket (hd:=hd) (Gp).R (Gn).R)
    (hδ:0<δ)(hδ':δ<1/8)
    (RetL:Set ℝ)(hRet:RetL⊆TL)
    (MidRaw:∀x:RetL,LiteralLaggedMiddle (N:=physicalF (Sel.A.time.A (s*p)).D (actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S)) (YS:=Xf)
      (v:=fun r:ℝ=>actualH4RawSelectedV Sel s ht ⟨x.val,hRet x.property⟩
        (Set.projIcc 0 1 zero_le_one r))
      Ls.Cnear MR ((Gap ⟨x.val,hRet x.property⟩).st.1:ℝ))
    (hMidExact:∀x:RetL,(MidRaw x).β=Ls.α ⟨x.val,hRet x.property⟩∧
      (MidRaw x).t=((Gap ⟨x.val,hRet x.property⟩).st.2:ℝ))
    (hZero:∀x:RetL,(Gap ⟨x.val,hRet x.property⟩).st.1=0→False)
    (RA:ReflectedOrdinaryEnd St.old.theta St.old.P St.old.h)
    (RD:ReflectedOrdinaryEnd St.new.theta St.new.P St.new.h)
    {V₀ V₁:Set ℂ}(Ao:RingCoordinates V₀ Bbase)(Do:RingCoordinates V₁ Ephys)
    (Es:EndTransport St.old.P Ao.P St.Aprev.Q St.old.h Ao.h)
    (Et:EndTransport St.new.P Do.P St.Aprev.Q St.new.h Do.h)
    (Eg:EndTransport (Q (b₀).e) Ao.P (T₀).Q (k₀ (b₀).e) Ao.h)
    (Ep:EndTransport (P (a₀).e) Do.P (R₀).Q (h (a₀).e) Do.h)
    {Jn Jg ℒ:ℂ→ℂ}(Jnd:DifferentiableOn ℂ Jn (CanonicalQuadCore.S St.new.h))
    (Jnm:MapsTo Jn (CanonicalQuadCore.S St.new.h) (CanonicalQuadCore.S St.old.h))
    (Jne:∀z∈CanonicalQuadCore.S St.new.h,St.old.P (Jn z)=St.new.P z)
    (Jnp:∀z∈CanonicalQuadCore.S St.new.h,Jn (z+1)=Jn z+1)
    (hSq₀:∀z∈CanonicalQuadCore.S (h (a₀).e),Eg.T (Jg z)=ℒ (Ep.T z))
    (hSq₁:∀z∈CanonicalQuadCore.S St.new.h,Es.T (Jn z)=ℒ (Et.T z))
    (hPin:∀x:TL,∀r∈Ioo (0:I) 1,Jg ((Ls.α x).path r)=
      (MR).R.Φ (linePt x.val (((Gap x).st.1:ℝ)+(r:ℝ)*(((Gap x).st.2:ℝ)-((Gap x).st.1:ℝ)))+1))
    (uRaw xRaw ηRaw:RetL→ℝ)(hRaw:∀x,(MR).lower (uRaw x)=x.val+1)
    (hRawX:∀x,Es.k (xRaw x)=Eg.k (uRaw x))
    (hRawη:∀x,Et.k (ηRaw x)=Ep.k ((MidRaw x).β.path 0).re):
    ∃Seed:PrefixSeed (r:=(MR).R.W-2) (q:=(R).D.q k) (B₀:=Bbase) R' T₀ I' St.Pal.C,
    ∃G:RetL→SelectedLaggedPrefix R' T₀ I' St.Pal.C Seed,
    ∃J:∀x,LiteralSecondPrefix (G x),
    ∃Mid:∀x,LiteralLaggedMiddle (N:=physicalF (Sel.A.time.A (s*p)).D (actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S)) (YS:=Xf) (v:=(G x).v) Ls.Cnear MR (G x).s,
    (∀x,(G x).x=x.val)∧
    (∀x,(Mid x).β=(MidRaw x).β∧(Mid x).t=(MidRaw x).t)∧
    ∀x:RetL,Full G J x→
      ∃Z:SpiralCompletedPrefix (T:=St.Aprev.H ''Ephys) St.old RA
        (smoothCurve (St.Pal.emb.G∘(J x).L.g)
          (St.Pal.emb.Gd.continuousOn.comp (J x).L.gd.continuousOn (J x).L.gm)),
      ∃y∈Ephys,y∉Bbase∧(G x).v (G x).s=(R₀).H y∧St.old.P (Z.g 1)=St.Aprev.H y∧
        Z.g 1∈CanonicalQuadCore.S St.old.h∧Z.x=xRaw x∧
      ∃g ξ:ℝ→ℂ,ContinuousOn g (Icc 0 1)∧g 0=Z.g 1∧g 0∈CanonicalQuadCore.S St.old.h∧
        (∀t∈Ipar,ξ t∈CanonicalQuadCore.S St.new.h∧g t=Jn (ξ t))∧
        ContactWitness St.old.h St.new.h Jn Z.y (g 0)∧Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (ηRaw x:ℂ)):=by
  classical
  obtain ⟨hWide,hX,hBase,hTL,hMass⟩:=actual_selected_record_original_rectangle Sel hδ hδ'
  let kNear:=(R).selected.Ref.ref.Dmod.arc.e
  have hBsub:relativeCoarsePhysical Sel.A Sel.Rel kNear⊆Wf:=St.baseIn.trans St.fineIn
  obtain ⟨Seed₀,G₀,hG₀,hPB₀,J₀,Mid₀,hMid₀,hS₀,hV₀⟩:=
    actual_H4_named_prefix_after_raw_decision
      (N:=physicalF (R₀).D (fun idx=>(R₀).H '' Tst.S.P.D idx)) Sel (s*p) ht Tst St.Aprev St.Pal hBsub RetL hRet
      (fun x=>Gap ⟨x.val,hRet x.property⟩) Ls.Cnear MR hX MidRaw hZero
  obtain ⟨Seed,G,J,Mid,_,_,_,hSame⟩:=
    actual_H4_reindex_named_prefix_original_base
      (N:=physicalF (R₀).D (fun idx=>(R₀).H '' Tst.S.P.D idx)) R' T₀ I' St.Pal.C St.baseEq
      Ls.Cnear MR Seed₀ G₀ J₀ Mid₀
  have hG:∀x,(G x).x=x.val:=fun x=>(hSame x).1.trans (hG₀ x)
  have hS:∀x,(G x).s=((Gap ⟨x.val,hRet x.property⟩).st.1:ℝ):=
    fun x=>(hSame x).2.1.trans (hS₀ x)
  have hMid:∀x,(Mid x).β=(MidRaw x).β∧(Mid x).t=(MidRaw x).t:=by
    intro x
    exact ⟨(hSame x).2.2.2.2.1.trans (hMid₀ x).1,(hSame x).2.2.2.2.2.trans (hMid₀ x).2⟩
  have hStart:∀x,(G x).p∈Bbase:=fun x=>(G x).hp
  have hBE:Bbase⊆Ephys:=St.baseEq ▸ St.baseIn
  have hPB:∀x,(G x).p∈Wf:=fun x=>St.fineIn (hBE (hStart x))
  obtain ⟨hBaseK,hBc,hYD,hYT,hYS⟩:=actual_selected_H4_domain_exclusions Sel (s*p) Tst.S kNear Ls.lo
  have hBaseK':Bbase⊆(X.G j).K 0:=St.baseEq ▸ hBaseK
  have hYT':physicalDomain (T₀).D (fun idx=>(T₀).H ''relativeCoarsePhysical Sel.A Sel.Rel idx)⊆(T₀).D\(T₀).H ''Bbase:=
    St.baseEq ▸ hYT
  have hN:physicalF (R₀).D (actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S) (a₀).e=𝓝ˢ ((R₀).H ''Ephys):=by
    rw[Ls.ae]
    exact St.fineFilter
  have hq:0<T.q (j+i+2):=by have hq':= (T.stage (j+i+2)).S.q_ge;omega
  obtain ⟨hEG,hAtt,hRegions⟩:=actual_H4_fat_selected_attachment_regions hc.1 Fat St.phase hq
    St.Aprev St.fineIn St.fineEq hBE St.fineCompact St.fineConn
    ((Gn).compact St.phase) ((Gn).conn St.phase) ((Gn).global St.phase)
  have hPin':∀x:RetL,∀r∈Ipar,Eg.T (Jg ((actualProperPath (Mid x).β).extend r))=
      Eg.T ((MR).R.Φ (linePt (G x).x ((G x).s+r*((Mid x).t-(G x).s))+1)):=by
    intro x r hr
    let y:TL:=⟨x.val,hRet x.property⟩
    rw[(hMid x).1,(hMid x).2,(hMidExact x).1,(hMidExact x).2,hG x,hS x,
      Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    exact congrArg Eg.T (hPin y ⟨r,hr.1.le,hr.2.le⟩ hr)
  refine ⟨Seed,G,J,Mid,hG,hMid,?_⟩
  exact actual_H4_named_completed_contacts_original_rings St.Pal T₀ Inc
    Tst.S.S.S Sel.Rel.marked.B.S.S a₀ b₀ Ls.Cnear MR Seed
    (by rw[←hX];exact (R).D.rect.inj k) (by rw [←hX]; exact hBase) G J Mid hPB (hBE.trans St.fineIn) hBaseK' hYD hYT'
    St.fineIn hBE ((Gn).compact St.phase) St.fineCompact hStart hYS hN
    St.old RA St.new RD Ao Do Es Eg Et Ep Jnd Jnm Jne Jnp hSq₀ hSq₁ hPin'
    uRaw xRaw ηRaw (fun x=>by rw[hG x];exact hRaw x) hRawX
    (fun x=>by rw[(hMid x).1];exact hRawη x) hRegions

end GeneralMultibrot.ActualNormalizedFilledEnd
