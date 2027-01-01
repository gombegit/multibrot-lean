/-  Retain the literal original-to-model origin of the shifted
AL tower. Stage 0 has old relative period 1; stage j+1 has
old relative period T.p j. This is not a new p₀=1 assumption
on the B14 metric tower. The retained full physical stage and
both fixed-chart fill identities provide each actual packet. -/
module
public import GeneralMultibrot.ActualB13PairedOriginalStagePacket
public import GeneralMultibrot.ActualB13StageAnchorsFromExactPhysicalFills
public import GeneralMultibrot.ActualB13AccumulatedOldGlobalMatch
public import GeneralMultibrot.ActualB13SeedBeforeQFromNextStage
public import GeneralMultibrot.ActualB13ShiftedModelTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.CanonicalFullContinuum (actualRayLandingPairs)
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets (ModelChart)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 7600000

def actualOriginP {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{W:ℝ}(T:Tower hd c bound W):ℕ→ℕ
  | 0=>1
  | j+1=>T.p j

def actualOriginQ {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{W:ℝ}(T:Tower hd c bound W):ℕ→ℕ
  | 0=>T.p 0
  | j+1=>T.q j

theorem actual_origin_period_product {d:ℕ}{hd:2≤d}{c:ℂ}{bound:ℕ}{W:ℝ}
    (T:Tower hd c bound W)(j:ℕ):actualOriginP T j*actualOriginQ T j=T.p j:=by
  cases j <;> simp[actualOriginP,actualOriginQ,period]

structure ActualShiftedOriginStageData {d N:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    {E:ExteriorData d}(A:TrackedReturn d hd a N)(B:TrackedReturn d hd b N)
    (Ca:ModelChart A)(Cb:ModelChart B)(Ta:Tower hd Ca.a bound Ba)(Tb:Tower hd Cb.a bound Bb)
    (hp:∀n,Ta.p n=Tb.p n)(j:ℕ) where
  oldA:TrackedReturn d hd a (N*actualOriginP Ta j)
  oldB:TrackedReturn d hd b (N*actualOriginP Ta j)
  newA:TrackedReturn d hd a (N*(actualOriginP Ta j*actualOriginQ Ta j))
  newB:TrackedReturn d hd b (N*(actualOriginP Ta j*actualOriginQ Ta j))
  oldSubA:littleFill oldA.L⊆littleFill A.L
  oldSubB:littleFill oldB.L⊆littleFill B.L
  newSubA:littleFill newA.L⊆littleFill oldA.L
  newSubB:littleFill newB.L⊆littleFill oldB.L
  phys:Stage hd E a (N*actualOriginP Ta j) (actualOriginQ Ta j)
  physB:b∈phys.copy
  physFillA:stageZeroSurvivor phys a=littleFill newA.L
  physFillB:stageZeroSurvivor phys b=littleFill newB.L
  modelA:Stage hd E Ca.a (actualOriginP Ta j) (actualOriginQ Ta j)
  modelB:Stage hd E Cb.a (actualOriginP Ta j) (actualOriginQ Ta j)
  modelFillA:stageZeroSurvivor modelA Ca.a=littleFill (Ta.L j)
  modelFillB:stageZeroSurvivor modelB Cb.a=littleFill (Tb.L j)
  mapFillA:Ca.J ''littleFill newA.L=littleFill (Ta.L j)
  mapFillB:Cb.J ''littleFill newB.L=littleFill (Tb.L j)
  qge:2≤actualOriginQ Ta j

structure ActualShiftedOriginPacket {d N:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    {E:ExteriorData d}{A:TrackedReturn d hd a N}{B:TrackedReturn d hd b N}
    {Ca:ModelChart A}{Cb:ModelChart B}{Ta:Tower hd Ca.a bound Ba}{Tb:Tower hd Cb.a bound Bb}
    {hp:∀n,Ta.p n=Tb.p n}{j:ℕ}
    (O:ActualShiftedOriginStageData (E:=E) A B Ca Cb Ta Tb hp j) where
  y:ℂ
  yPer:ExactPeriodicPoint d b y (N*actualOriginP Ta j)
  yLandA:O.phys.A∈landingAngles d hd b y
  yLandB:O.phys.B∈landingAngles d hd b y
  xIn:O.phys.x∈criticalIter d a ''littleFill O.newA.L
  yIn:y∈criticalIter d b ''littleFill O.newB.L
  X:Set ℂ
  Y:Set ℂ
  Xeq:X=range (fun i:Fin (actualOriginP Ta j)=>(criticalIter d a)^[N*(i.val+1)-1] O.phys.x)
  Yeq:Y=range (fun i:Fin (actualOriginP Ta j)=>(criticalIter d b)^[N*(i.val+1)-1] y)
  Xsub:X⊆littleFill A.L
  Ysub:Y⊆littleFill B.L
  matchA:TrueGlobalMarkMatch hd a Ca.a Ca.J X (range (fun i:Fin (actualOriginP Ta j)=>(criticalIter d Ca.a)^[i.val] (Ta.cell j).y))
  matchB:TrueGlobalMarkMatch hd b Cb.a Cb.J Y (range (fun i:Fin (actualOriginP Ta j)=>(criticalIter d Cb.a)^[i.val] (Tb.cell j).y))
  phase:Prod.fst '' actualRayLandingPairs hd a X=Prod.fst '' actualRayLandingPairs hd b Y
  envelope:Prod.fst '' actualRayLandingPairs hd a X⊆eventualPhaseSet d 0 ((N*actualOriginP Ta j)*actualOriginQ Ta j)
  envelopeB:Prod.fst '' actualRayLandingPairs hd b Y⊆eventualPhaseSet d 0 ((N*actualOriginP Ta j)*actualOriginQ Ta j)
  anchorA:∀i:Fin (actualOriginP Ta j),Ca.J ((criticalIter d a)^[N*(i.val+1)-1] O.phys.x)=(criticalIter d Ca.a)^[i.val] (Ta.cell j).y
  anchorB:∀i:Fin (actualOriginP Ta j),Cb.J ((criticalIter d b)^[N*(i.val+1)-1] y)=(criticalIter d Cb.a)^[i.val] (Tb.cell j).y
  Band:Fin (Ta.p j)→OriginalRawRankBand hd a A.L
  Mate:∀i,OriginalRankBandMate B.L (Band i) (Ta.p j)
  «meta»:∀i,(Band i).n=Ta.p j∧(Band i).m=N*Ta.p j-(N*(i.val+1)-1)∧
    (Band i).y=O.phys.x∧(Band i).A=O.phys.A∧(Band i).B=O.phys.B∧(Band i).H=1∧
    (Mate i).y=y∧(Mate i).t=N*(i.val+1)-1∧(Mate i).k=i.val+1∧
    (Band i).F=(criticalIter d a)^[N*(i.val+1)] ''littleFill O.newA.L∧
    (Mate i).F=(criticalIter d b)^[N*(i.val+1)] ''littleFill O.newB.L∧
    (∃u:Fin d,(Band i).R.x u=(criticalIter d a)^[N*(i.val+1)-1] O.phys.x)∧
    ∃u:Fin d,(Mate i).R.x u=(criticalIter d b)^[N*(i.val+1)-1] y

theorem actual_shifted_origin_packet {d N:ℕ}(hd:2≤d)(hN:0<N)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {A:TrackedReturn d hd a N}{B:TrackedReturn d hd b N}
    {Ca:ModelChart A}{Cb:ModelChart B}(Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=Ca.J z)(hJb:∀z,Jb z=Cb.J z)
    {bound:ℕ}{Ba Bb:ℝ}{Ta:Tower hd Ca.a bound Ba}{Tb:Tower hd Cb.a bound Bb}
    {hp:∀n,Ta.p n=Tb.p n}{j:ℕ}(O:ActualShiftedOriginStageData (E:=E) A B Ca Cb Ta Tb hp j):
    Nonempty (ActualShiftedOriginPacket O):=by
  classical
  let p:=actualOriginP Ta j
  let q:=actualOriginQ Ta j
  have hp0:0<p:=by cases j <;> simp only[p,actualOriginP] <;> first | exact Nat.one_pos | exact Ta.p_pos _
  have hProd:p*q=Ta.p j:=actual_origin_period_product Ta j
  have hProdB:p*q=Tb.p j:=hProd.trans (hp j)
  have hOa:(N*p)*q=N*(p*q):=Nat.mul_assoc _ _ _
  let physA:LittleReturn d a ((N*p)*q):=hOa.symm ▸ O.newA.L
  let physB:LittleReturn d b ((N*p)*q):=hOa.symm ▸ O.newB.L
  have hCastA:littleFill physA=littleFill O.newA.L:=actual_littleFill_period_cast hOa.symm _
  have hCastB:littleFill physB=littleFill O.newB.L:=actual_littleFill_period_cast hOa.symm _
  obtain ⟨hX,y,hy,hyIn,hU,hV⟩:=actual_stage_anchors_from_exact_physical_fills hd E hE hb O.phys O.physB physA physB
    (O.physFillA.trans hCastA.symm) (O.physFillB.trans hCastB.symm)
  rw[hCastA] at hX
  rw[hCastB] at hyIn
  let La:LittleReturn d Ca.a (p*q):=hProd.symm ▸ Ta.L j
  let Lb:LittleReturn d Cb.a (p*q):=hProdB.symm ▸ Tb.L j
  have hLa:littleFill La=littleFill (Ta.L j):=actual_littleFill_period_cast hProd.symm _
  have hLb:littleFill Lb=littleFill (Tb.L j):=actual_littleFill_period_cast hProdB.symm _
  let Ga:=actual_cell_system_cast hProd.symm rfl (Ta.cell j)
  let Gb:=actual_cell_system_cast hProdB.symm rfl (Tb.cell j)
  have hGa:Ga.y=(Ta.cell j).y:=actual_cell_system_cast_anchor hProd.symm rfl (Ta.cell j)
  have hGb:Gb.y=(Tb.cell j).y:=actual_cell_system_cast_anchor hProdB.symm rfl (Tb.cell j)
  obtain ⟨hXA,hYB,hIa,hIb,hMA,hMB,hPh,hEnvA,hEnvB,hAnchorA,hAnchorB,Band,Mate,hMeta⟩:=
    actual_paired_original_stage_packet hd hN hp0 O.qge E hE ha hb hCut A B Ca Cb Ja Jb hJa hJb
      O.oldA O.oldB O.newA O.newB O.oldSubA O.oldSubB O.newSubA O.newSubB O.phys O.physB
      hy hX hyIn hU hV O.modelA O.modelB La Lb (hLa.trans O.modelFillA.symm) (hLb.trans O.modelFillB.symm)
      (O.mapFillA.trans hLa.symm) (O.mapFillB.trans hLb.symm) Ga Gb
  rw[hGa] at hMA hAnchorA
  rw[hGb] at hMB hAnchorB
  let B':Fin (Ta.p j)→OriginalRawRankBand hd a A.L:=fun i=>Band (Fin.cast hProd.symm i)
  let M':∀i,OriginalRankBandMate B.L (B' i) (Ta.p j):=fun i=>
    let M := Mate (Fin.cast hProd.symm i)
    ⟨M.y,M.hA,M.hB,M.hAB,M.hB1,M.hH,M.t,M.k,⟨M.hk.1, M.hk.2.trans_eq hProd⟩,
      M.ht,M.hm,M.hW,M.F,M.W,M.R,M.hW',M.hSub⟩
  refine ⟨⟨y,hy,hU,hV,hX,hyIn,_,_,rfl,rfl,hXA,hYB,hMA,hMB,hPh,hEnvA,hEnvB,hAnchorA,hAnchorB,B',M',?_⟩⟩
  intro i
  have h:=hMeta (Fin.cast hProd.symm i)
  -- All fields of the physical mate are invariant under changing
  -- only its upper mark-count parameter by this literal equality.
  exact ⟨h.1.trans hProd, h.2.1.trans (congrArg (fun m => N*m-(N*(i.val+1)-1)) hProd), h.2.2⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
