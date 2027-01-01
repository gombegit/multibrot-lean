/-  Complete all-horizon actual dictionary from the exact
physical/shifted-origin family, after choosing the retained
rank data and common fixed seed angles. Stage packets determine
all old marks, raw fibers and seeds BEFORE the one Q. -/
module
public import GeneralMultibrot.ActualB13ShiftedOriginalStageOrigins
public import GeneralMultibrot.ActualB13CanonicalDictionaryFromOneQProducer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualGRLocalReturnShrink (MarkedReturnData)
open GeneralMultibrot.ActualGRModelStageRealization (markedReturn_cast_fill_eq)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.CanonicalFullContinuum (actualRayLandingPairs)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 15000000

theorem actual_canonical_dictionary_from_shifted_origin_packets
    {d N l J:ℕ}(hd:2≤d)(hN:0<N)
    (Ext:ExteriorData d)(hExt:∀c,Ext.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hCut:Indistinguishable d a b)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {βa βb:NoWanderingDomains.BeltramiCoeff}
    (hQA:NoWanderingDomains.IsQCAnalytic Ja βa)(hQB:NoWanderingDomains.IsQCAnalytic Jb βb)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>Ja z/z) (Bornology.cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>Jb z/z) (Bornology.cobounded ℂ) (𝓝 β))
    {Ccap:ℝ}(hCcap:1≤Ccap)(Control:FixedRankPatchControl hd a b C.Ca.a C.Cb.a Ja Jb Ccap)
    {bound:ℕ}{Ba Bb Hphys m Hg Cg Hlink C' Cx:ℝ}
    {Ta:Tower hd C.Ca.a bound Ba}{Tb:Tower hd C.Cb.a bound Bb}
    {Va:RetainedB8Tower Ta C.Ca.ha Hphys m Hg Cg}{Vb:RetainedB8Tower Tb C.Cb.ha Hphys m Hg Cg}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    (hp:∀n,Ta.p n=Tb.p n)
    (O:∀j,ActualShiftedOriginStageData (E:=Ext) S.base.left S.base.right C.Ca C.Cb Ta Tb hp j)
    (D:∀j,ActualShiftedOriginPacket (O j))
    (hX0A:Ta.X₀={(Ta.cell 0).y})(hX0B:Tb.X₀={(Tb.cell 0).y})
    (hYA:∀n,Ta.y n=(Ta.cell (n+1)).y)(hYB:∀n,Tb.y n=(Tb.cell (n+1)).y)
    (hPhase:∀n,phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n))
    (hPhA:∀n,phaseAngle (Ta.cell (n+1)).A=phaseAngle (Tb.cell (n+1)).A)
    (hPhB:∀n,phaseAngle (Ta.cell (n+1)).B=phaseAngle (Tb.cell (n+1)).B)
    {ARoot:ℝ}(hRa:ARoot∈landingAngles d hd C.Ca.a (Ta.cell 1).y)
    (hRb:ARoot∈landingAngles d hd C.Cb.a (Tb.cell 1).y):
    Nonempty (ActualCanonicalFiniteComparisonInput Sa Sb TA TB l J Control.δ ARoot):=by
  classical
  let H:=l*J
  let Q₀:=N*Ta.p (H+1)
  have hQ₀:0<Q₀:=Nat.mul_pos hN (Ta.p_pos _)
  have hDvd(n m:ℕ)(hn:n≤m):Ta.p n∣Ta.p m:=by
    induction m,hn using Nat.le_induction with
    | base=>exact dvd_rfl
    | succ m hm ih=>exact ih.trans ⟨Ta.q m,rfl⟩
  have hPM(j:Fin (H+1)):Ta.p (j.val+1)≤Ta.p (H+1):=
    Nat.le_of_dvd (Ta.p_pos _) (hDvd _ _ (by omega))
  have hEnv(j:ℕ)(hj:j≤H+1):originalPhaseSet hd a (D j).X⊆eventualPhaseSet d 0 Q₀:=by
    have h:((N*actualOriginP Ta j)*actualOriginQ Ta j)=N*Ta.p j:=by
      rw[Nat.mul_assoc,actual_origin_period_product]
    have e:= (D j).envelope
    rw[h] at e
    exact e.trans (actual_periodic_original_phase_envelope_mono (Nat.mul_dvd_mul_left N (hDvd _ _ hj)))
  have hSingletonA:range (fun i:Fin (actualOriginP Ta 0)=>(criticalIter d C.Ca.a)^[i.val] (Ta.cell 0).y)=Ta.X₀:=by
    refine Eq.trans ?_ hX0A.symm
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      have hi:i.val=0:=by have h:=i.isLt;change i.val<1 at h;omega
      simp[hi]
    · intro hz;rw[mem_singleton_iff.1 hz];exact ⟨⟨0,by simp[actualOriginP]⟩,by simp⟩
  have hSingletonB:range (fun i:Fin (actualOriginP Ta 0)=>(criticalIter d C.Cb.a)^[i.val] (Tb.cell 0).y)=Tb.X₀:=by
    refine Eq.trans ?_ hX0B.symm
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      have hi:i.val=0:=by have h:=i.isLt;change i.val<1 at h;omega
      simp[hi]
    · intro hz;rw[mem_singleton_iff.1 hz];exact ⟨⟨0,by simp[actualOriginP]⟩,by simp⟩
  have hBaseA:= (D 0).matchA
  have hBaseB:= (D 0).matchB
  rw[hSingletonA] at hBaseA
  rw[hSingletonB] at hBaseB
  have hStageA(j:ℕ):TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (D (j+1)).X
      (range (fun i:Fin (Ta.p j)=>(criticalIter d C.Ca.a)^[i.val] (Ta.y j))):=by
    rw[hYA];exact (D (j+1)).matchA
  have hStageB(j:ℕ):TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J (D (j+1)).Y
      (range (fun i:Fin (Tb.p j)=>(criticalIter d C.Cb.a)^[i.val] (Tb.y j))):=by
    rw[hYB,←hp j];exact (D (j+1)).matchB
  have hDict(j:Fin (H+1)):=actual_paired_tower_complete_old_dictionaries hd ha hb hCut C P hAligned
    (by simpa only[←funext hJa] using Ja.isHomeomorph) (by simpa only[←funext hJb] using Jb.isHomeomorph)
    hα hβ (by simpa only[hJa] using hInfA) (by simpa only[hJb] using hInfB)
    Ta Tb (D 0).X (D 0).Y (fun n=>(D (n+1)).X) (fun n=>(D (n+1)).Y)
    (D 0).Xsub (D 0).Ysub (fun n=>(D (n+1)).Xsub) (fun n=>(D (n+1)).Ysub)
    hBaseA hBaseB hStageA hStageB (D 0).phase (fun n=>(D (n+1)).phase)
    (j.val+1) Q₀ Q₀ hQ₀ (fun _=>Q₀) (hEnv 0 (by omega)) dvd_rfl
    (fun n hn=>hEnv (n+1) (by omega)) (fun _ _=>dvd_rfl)
  let I(j:Fin (H+1)):=actualRayLandingPairs hd C.Ca.a (marks d C.Ca.a Ta.p₀ Ta.q Ta.y Ta.X₀ (j.val+1))
  choose Ma Mb hPhase' hQa hOld hMa hMb hZA using fun j=> (hDict j).2.2
  have hFin(j:Fin (H+1)):Finite (I j):=(hDict j).1.to_subtype
  have hNon(j:Fin (H+1)):Nonempty (I j):=(hDict j).2.1.to_subtype
  let Band(j:Fin (H+1)):= (D (j.val+1)).Band
  let Mate(j:Fin (H+1)):= (D (j.val+1)).Mate
  have hBaseFiberA(j:Fin (H+1)):
      TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (range (Band j ⟨0,Ta.p_pos _⟩).R.x)
        (C.Ca.J ''range (Band j ⟨0,Ta.p_pos _⟩).R.x)∧
      C.Ca.J ''range (Band j ⟨0,Ta.p_pos _⟩).R.x=range (TA j.val).census.v:=by
    let n:=j.val+1
    let B:=Band j ⟨0,Ta.p_pos _⟩
    let O' :=O n
    let D' :=D n
    let e:=actual_origin_period_product Ta n
    let U:MarkedReturnData d (N*Ta.p n) a:=congrArg (fun z:ℕ=>N*z) e ▸ markedReturnOfTracked O'.newA
    have hU:littleFill U.L=littleFill O'.newA.L:=
      markedReturn_cast_fill_eq (congrArg (fun z:ℕ=>N*z) e) (markedReturnOfTracked O'.newA)
    have hM:=D'.meta ⟨0,Ta.p_pos _⟩
    have hx:(criticalIter d a)^[N*(0+1)-1] B.y∈D'.X:=by rw[hM.2.2.1,D'.Xeq];exact ⟨⟨0,by have:=Ta.p_pos j.val;simpa[actualOriginP]⟩,rfl⟩
    have hAnchor:C.Ca.J ((criticalIter d a)^[N*(0+1)-1] B.y)=(criticalIter d C.Ca.a)^[0] (Ta.cell n).y:=by
      rw[hM.2.2.1];exact D'.anchorA ⟨0,by have:=Ta.p_pos j.val;simpa[actualOriginP]⟩
    have hPer:(criticalIter d a)^[N*Ta.p n] B.y=B.y:=by
      rw[hM.2.2.1,←e,←Nat.mul_assoc]
      exact (show IsPeriodicPt (criticalIter d a) (N*actualOriginP Ta n) O'.phys.x from O'.phys.xExact.periodic.2).mul_const (actualOriginQ Ta n)
    exact actual_base_fiber_from_literal_original_band hd hN (Ta.p_pos n) ha S.base.left C.Ca U
      (by rw[hU];exact O'.newSubA.trans O'.oldSubA) B hM.1 hM.2.1
      (by rw[hU];exact hM.2.2.2.2.2.2.2.2.2.1) hPer
      (by rw[hU,hM.2.2.1];exact D'.xIn) D'.Xsub D'.matchA hx
      (by rw[hAnchor];exact ⟨⟨0,Ta.p_pos j.val⟩,rfl⟩)
      (Ta.L n) (Ta.G n) (by rw[hU];exact O'.mapFillA) hAnchor (TA j.val).census
  have hBaseFiberB(j:Fin (H+1)):
      TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J (range (Mate j ⟨0,Ta.p_pos _⟩).R.x)
        (C.Cb.J ''range (Mate j ⟨0,Ta.p_pos _⟩).R.x)∧
      C.Cb.J ''range (Mate j ⟨0,Ta.p_pos _⟩).R.x=range (TB j.val).census.v:=by
    let n:=j.val+1
    let B:=Band j ⟨0,Ta.p_pos _⟩
    let M:=Mate j ⟨0,Ta.p_pos _⟩
    let O' :=O n
    let D' :=D n
    let e:actualOriginP Ta n*actualOriginQ Ta n=Tb.p n:=(actual_origin_period_product Ta n).trans (hp n)
    let U:MarkedReturnData d (N*Tb.p n) b:=congrArg (fun z:ℕ=>N*z) e ▸ markedReturnOfTracked O'.newB
    have hU:littleFill U.L=littleFill O'.newB.L:=
      markedReturn_cast_fill_eq (congrArg (fun z:ℕ=>N*z) e) (markedReturnOfTracked O'.newB)
    have hM:=D'.meta ⟨0,Ta.p_pos _⟩
    have hBy:M.y=D'.y:=hM.2.2.2.2.2.2.1
    have hBp:B.p=N*actualOriginP Ta n:=B.hy.2.symm.trans (hM.2.2.1.symm ▸ O'.phys.xExact.2)
    have hyPer:ExactPeriodicPoint d b M.y B.p:=hBy.symm ▸ hBp.symm ▸ D'.yPer
    have hx:(criticalIter d b)^[N*(0+1)-1] M.y∈D'.Y:=by rw[hBy,D'.Yeq];exact ⟨⟨0,by have:=Ta.p_pos j.val;simpa[actualOriginP]⟩,rfl⟩
    have hAnchor:C.Cb.J ((criticalIter d b)^[N*(0+1)-1] M.y)=(criticalIter d C.Cb.a)^[0] (Tb.cell n).y:=by
      rw[hBy];exact D'.anchorB ⟨0,by have:=Ta.p_pos j.val;simpa[actualOriginP]⟩
    have hPer:(criticalIter d b)^[N*Tb.p n] M.y=M.y:=by
      rw[hBy,←e,←Nat.mul_assoc]
      exact (show IsPeriodicPt (criticalIter d b) (N*actualOriginP Ta n) D'.y from D'.yPer.periodic.2).mul_const (actualOriginQ Ta n)
    exact actual_base_fiber_from_literal_original_mate hd hN (Tb.p_pos n) hb S.base.right C.Cb U
      (by rw[hU];exact O'.newSubB.trans O'.oldSubB) B M (hM.1.trans (hp n)) (by rw[←hp n];exact hM.2.1)
      (by rw[hU];exact hM.2.2.2.2.2.2.2.2.2.2.1) hyPer hPer
      (by rw[hU,hBy];exact D'.yIn) D'.Ysub D'.matchB hx
      (by rw[hAnchor];exact ⟨⟨0,Ta.p_pos j.val⟩,rfl⟩)
      (Tb.L n) (Tb.G n) (by rw[hU];exact O'.mapFillB) hAnchor (TB j.val).census
  have hSeed(j:Fin (H+1)):
      ∃Seed:OriginalForwardRankSeed hd a S.base.left.L,∃y:ℂ,
        y∈littleFill S.base.right.L∧Seed.A∈landingAngles d hd b y∧
        Ja Seed.x=(Ta.cell (j.val+2)).y∧Jb y=(Tb.cell (j.val+2)).y∧
        (Tendsto (fun t=>globalPhi d hd C.Ca.a (Ja (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle Seed.A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Sa.seedAngle j.val))))∧
        Tendsto (fun t=>globalPhi d hd C.Cb.a (Jb (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle Seed.A) t))) (𝓝[>]0) (𝓝 (phaseAngle (Sa.seedAngle j.val))):=by
    let n:=j.val+2
    let O':=O n
    let D':=D n
    let B:=D'.Band ⟨0,Ta.p_pos _⟩
    let M:=D'.Mate ⟨0,Ta.p_pos _⟩
    have hM:=D'.meta ⟨0,Ta.p_pos _⟩
    have hBy:M.y=D'.y:=hM.2.2.2.2.2.2.1
    have hBp:B.p=N*actualOriginP Ta n:=B.hy.2.symm.trans (hM.2.2.1.symm ▸ O'.phys.xExact.2)
    have hyPer:ExactPeriodicPoint d b M.y B.p:=hBy.symm ▸ hBp.symm ▸ D'.yPer
    let i:Fin (actualOriginP Ta n):=⟨0,by dsimp[n,actualOriginP];exact Ta.p_pos _⟩
    have hXa:(criticalIter d a)^[N-1] B.y∈D'.X:=by
      rw[hM.2.2.1,D'.Xeq]
      exact ⟨i,by simp[i]⟩
    have hYb:(criticalIter d b)^[N-1] M.y∈D'.Y:=by
      rw[hBy,D'.Yeq]
      exact ⟨i,by simp[i]⟩
    have hU:Ja ((criticalIter d a)^[N-1] B.y)=(Ta.cell n).y:=by
      rw[hJa,hM.2.2.1];simpa[i] using D'.anchorA i
    have hV:Jb ((criticalIter d b)^[N-1] M.y)=(Tb.cell n).y:=by
      rw[hJb,hBy];simpa[i] using D'.anchorB i
    obtain ⟨Seed,y,_,hy,hLand,hA,hB,hLimA,hLimB⟩:=
      actual_seed_before_Q_from_next_original_first_band (M:=Ta.p (j.val+1)) hd hN ha hb hCut C P hAligned Ja Jb
        hJa hJb hα hβ hInfA hInfB (Band j) B M (by simpa using hM.2.2.2.2.2.2.2.1)
        (by
          obtain ⟨u,hu⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.1
          have hu' : B.R.x u = (criticalIter d a)^[N-1] (O n).phys.x := by simpa using! hu
          exact ⟨u, hu'.trans (congrArg ((criticalIter d a)^[N-1]) hM.2.2.1.symm)⟩)
        (by
          obtain ⟨u,hu⟩ := hM.2.2.2.2.2.2.2.2.2.2.2.2
          have hu' : M.R.x u = (criticalIter d b)^[N-1] D'.y := by simpa using! hu
          exact ⟨u, hu'.trans (congrArg ((criticalIter d b)^[N-1]) hBy.symm)⟩) hyPer
        D'.matchA D'.matchB hXa hYb (mem_range_self i) (mem_range_self i) hU hV (Sa.seedLand j.val)
    exact ⟨Seed,y,hy,hLand,hA,hB,hLimA,hLimB⟩
  choose Seed x' hx' hSeedL hSeedA hSeedB hSeedLimA hSeedLimB using hSeed
  exact actual_canonical_dictionary_from_one_Q_producer hd hN hQ₀ Ext hExt ha hb C P hCut hAligned
    Ja Jb hJa hJb hQA hQB hα hβ hInfA hInfB hCcap Control Sa Sb TA TB hp hPM hPhase hPhA hPhB
    (fun j=>↥(I j)) (fun j=>↥(I j)) hFin hFin Ma Mb hNon hNon (fun j=>congrArg range (hPhase' j)) hMa hMb hOld
    Band Mate Seed x' hx' hSeedL hSeedA hSeedB hSeedLimA hSeedLimB
    (fun j=>littleFill (O (j.val+1)).newA.L)
    (fun j i=>((D (j.val+1)).meta i).2.1)
    (fun j i=>((D (j.val+1)).meta i).2.2.1.trans ((D (j.val+1)).meta ⟨0,Ta.p_pos _⟩).2.2.1.symm)
    (fun j i=>((D (j.val+1)).meta i).2.2.2.2.2.2.2.2.2.1)
    (fun j=>(Mate j ⟨0,Ta.p_pos _⟩).hSub)
    (fun j=>(hBaseFiberA j).1) (fun j=>(hBaseFiberB j).1)
    (fun j=>(hBaseFiberA j).2) (fun j=>(hBaseFiberB j).2) hRa hRb

end GeneralMultibrot.ActualNormalizedFilledEnd
