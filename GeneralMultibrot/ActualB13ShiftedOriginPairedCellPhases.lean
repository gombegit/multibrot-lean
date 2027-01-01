/-  Exact characteristic circular phases of the same two selected metric
cell systems. The genuine corresponding periodic ray portraits are paired
at each original absolute iterate, then transferred by the one aligned
hybrid chart pair. No choice of a new model angle or Q. -/
module
public import GeneralMultibrot.ActualB13ShiftedOriginalStageOrigins
public import GeneralMultibrot.ActualB13CommonModelCharacteristicGap
public import GeneralMultibrot.ActualB13CellGapSameStage
public import GeneralMultibrot.ActualB13SingletonMatchAndPortraitFromStage
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualShortestPortraitSector (exact_periodic_shift)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6000000

private theorem cast_cell_fields {d p p':ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}
    (e:p=p'){L:LittleReturn d c p}{X:Set ℂ}(C:CellSystem hd c H L X):
    let C' := actual_cell_system_cast e rfl C
    C'.y = C.y ∧ C'.A = C.A ∧ C'.B = C.B := by
  cases e
  exact ⟨rfl,rfl,rfl⟩

theorem actual_original_iterated_anchor_portrait {d p Q:ℕ}(hd:2≤d)(hQ:0<Q)
    {a b x y:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    (hx:ExactPeriodicPoint d a x p)(hy:ExactPeriodicPoint d b y p)
    {A:ℝ}(hA:A∈landingAngles d hd a x)(hB:A∈landingAngles d hd b y)
    (hFix:(phaseAngle A)^(d^Q)=phaseAngle A)(t:ℕ):
    actualLandedPhases d hd a ((criticalIter d a)^[t] x)=
      actualLandedPhases d hd b ((criticalIter d b)^[t] y):=by
  let u:ℂ:=(phaseAngle A)^(d^t)
  have hu:‖u‖=1:=by simp[u,norm_phaseAngle]
  have hp:u^(d^Q)=u:=by dsimp[u];rw[←pow_mul,Nat.mul_comm,pow_mul,hFix]
  have hLA:=image_ray_lands hd (globalChart d hd) ha.1 (norm_phaseAngle A) t hA
  have hLB:=image_ray_lands hd (globalChart d hd) hb.1 (norm_phaseAngle A) t hB
  have hx':ExactPeriodicPoint d a ((criticalIter d a)^[t] x) p:=exact_periodic_shift hx t
  have hy':ExactPeriodicPoint d b ((criticalIter d b)^[t] y) p:=exact_periodic_shift hy t
  have hAllA:actualLandedPhases d hd a ((criticalIter d a)^[t] x)⊆eventualPhaseSet d 0 Q:=by
    intro v hv
    have hm:cycleMultiplier d a ((criticalIter d a)^[t] x) p≠0:=
      norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 _ _ hx'.periodic)).ne')
    have h:=periodic_anchor_forces_every_landing_phase hd ha.1 hx' hm hQ hu hv.1 hLA hv.2 hp
    exact ⟨hv.1,by simpa only[pow_zero,pow_one] using h⟩
  have hAllB:actualLandedPhases d hd b ((criticalIter d b)^[t] y)⊆eventualPhaseSet d 0 Q:=by
    intro v hv
    have hm:cycleMultiplier d b ((criticalIter d b)^[t] y) p≠0:=
      norm_ne_zero_iff.1 ((zero_lt_one.trans (hb.2.1 _ _ hy'.periodic)).ne')
    have h:=periodic_anchor_forces_every_landing_phase hd hb.1 hy' hm hQ hu hv.1 hLB hv.2 hp
    exact ⟨hv.1,by simpa only[pow_zero,pow_one] using h⟩
  exact actual_periodic_portrait_eq_from_common_label hd hQ ha hb hCut hAllA hAllB ⟨hu,hLA⟩ ⟨hu,hLB⟩

theorem actual_periodic_orbit_mod_residue {d p:ℕ}{c x:ℂ}
    (h:ExactPeriodicPoint d c x p)(i:ℕ):
    orbitPoint d c x i=(criticalIter d c)^[i%p] x:=by
  have hFix:(criticalIter d c)^[p] x=x:=h.periodic.2
  have hN:∀k:ℕ,((criticalIter d c)^[p])^[k] x=x:=by
    intro k;induction k with
    | zero=>rfl
    | succ k ih=>rw[iterate_succ_apply',ih,hFix]
  change (criticalIter d c)^[i] x=(criticalIter d c)^[i%p] x
  calc
    _=(criticalIter d c)^[i%p] (((criticalIter d c)^[p])^[i/p] x):=by
      rw[←iterate_mul,←iterate_add_apply,Nat.mod_add_div]
    _=_:=by rw[hN]

theorem actual_shifted_origin_paired_cell_phases {d N:ℕ}(hd:2≤d)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (hJa:IsHomeomorph C.Ca.J)(hJb:IsHomeomorph C.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInfA:Tendsto (fun z:ℂ=>C.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInfB:Tendsto (fun z:ℂ=>C.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {bound:ℕ}{Ba Bb:ℝ}{Ta:Tower hd C.Ca.a bound Ba}{Tb:Tower hd C.Cb.a bound Bb}
    {hp:∀n,Ta.p n=Tb.p n}{j:ℕ}
    {O:ActualShiftedOriginStageData (E:=E) S.base.left S.base.right C.Ca C.Cb Ta Tb hp j}
    (F:ActualShiftedOriginPacket O):
    phaseAngle (Ta.cell j).A=phaseAngle (Tb.cell j).A∧
      phaseAngle (Ta.cell j).B=phaseAngle (Tb.cell j).B:=by
  let p:=actualOriginP Ta j
  let q:=actualOriginQ Ta j
  have hProd:p*q=Ta.p j:=actual_origin_period_product Ta j
  have hProdB:p*q=Tb.p j:=hProd.trans (hp j)
  let La:LittleReturn d C.Ca.a (p*q):=hProd.symm ▸ Ta.L j
  let Lb:LittleReturn d C.Cb.a (p*q):=hProdB.symm ▸ Tb.L j
  let Ga:=actual_cell_system_cast hProd.symm rfl (Ta.cell j)
  let Gb:=actual_cell_system_cast hProdB.symm rfl (Tb.cell j)
  have hGa:Ga.y=(Ta.cell j).y∧Ga.A=(Ta.cell j).A∧Ga.B=(Ta.cell j).B:=by
    exact cast_cell_fields hProd.symm (Ta.cell j)
  have hGb:Gb.y=(Tb.cell j).y∧Gb.A=(Tb.cell j).A∧Gb.B=(Tb.cell j).B:=by
    exact cast_cell_fields hProdB.symm (Tb.cell j)
  obtain ⟨hYₐ,kₐ,hAₐ,hBₐ⟩:=actual_cell_gap_same_physical_stage hd E hE O.modelA La
    ((actual_littleFill_period_cast hProd.symm _).trans O.modelFillA.symm) Ga
  obtain ⟨hYᵦ,kᵦ,hAᵦ,hBᵦ⟩:=actual_cell_gap_same_physical_stage hd E hE O.modelB Lb
    ((actual_littleFill_period_cast hProdB.symm _).trans O.modelFillB.symm) Gb
  have hYa:(Ta.cell j).y=O.modelA.x:=hGa.1.symm.trans hYₐ
  have hYb:(Tb.cell j).y=O.modelB.x:=hGb.1.symm.trans hYᵦ
  have hPortrait(i:Fin p):actualLandedPhases d hd C.Ca.a ((criticalIter d C.Ca.a)^[i.val] O.modelA.x)=
      actualLandedPhases d hd C.Cb.a ((criticalIter d C.Cb.a)^[i.val] O.modelB.x):=by
    let x:ℂ:=(criticalIter d a)^[N*(i.val+1)-1] O.phys.x
    let y:ℂ:=(criticalIter d b)^[N*(i.val+1)-1] F.y
    have hx:x∈F.X:=F.Xeq.symm ▸ mem_range_self i
    have hy:y∈F.Y:=F.Yeq.symm ▸ mem_range_self i
    have hAx:C.Ca.J x∈range (fun i:Fin p=>(criticalIter d C.Ca.a)^[i.val] (Ta.cell j).y):=
      (F.anchorA i).symm ▸ mem_range_self i
    have hBy:C.Cb.J y∈range (fun i:Fin p=>(criticalIter d C.Cb.a)^[i.val] (Tb.cell j).y):=
      (F.anchorB i).symm ▸ mem_range_self i
    have hOrig:=actual_original_iterated_anchor_portrait hd O.phys.pos ha hb hCut
      O.phys.xExact F.yPer O.phys.aLeft F.yLandA O.phys.AP (N*(i.val+1)-1)
    have h:=actual_paired_model_vertex_full_portrait hd ha hb C P hAligned hJa hJb hα hβ hInfA hInfB
      F.Xsub F.Ysub hx hy hAx hBy F.matchA F.matchB hOrig
    have hxa:C.Ca.J x=(criticalIter d C.Ca.a)^[i.val] O.modelA.x:=(F.anchorA i).trans (by rw[hYa])
    have hyb:C.Cb.J y=(criticalIter d C.Cb.a)^[i.val] O.modelB.x:=(F.anchorB i).trans (by rw[hYb])
    rw[hxa,hyb] at h
    exact h
  have hAll(i:ℕ):landingAngles d hd C.Ca.a (orbitPoint d C.Ca.a O.modelA.x i)=
      landingAngles d hd C.Cb.a (orbitPoint d C.Cb.a O.modelB.x i):=by
    rw[actual_periodic_orbit_mod_residue O.modelA.xExact i,actual_periodic_orbit_mod_residue O.modelB.xExact i]
    have h:=hPortrait ⟨i%p,Nat.mod_lt _ O.modelA.xExact.1⟩
    ext θ
    constructor
    · intro hθ
      have hv:phaseAngle θ∈actualLandedPhases d hd C.Ca.a ((criticalIter d C.Ca.a)^[i%p] O.modelA.x):=
        ⟨norm_phaseAngle _,hθ⟩
      rw[h] at hv
      exact hv.2
    · intro hθ
      have hv:phaseAngle θ∈actualLandedPhases d hd C.Cb.a ((criticalIter d C.Cb.a)^[i%p] O.modelB.x):=
        ⟨norm_phaseAngle _,hθ⟩
      rw[←h] at hv
      exact hv.2
  obtain ⟨k,hA,hB⟩:=actual_common_model_characteristic_gap hE O.modelA O.modelB hAll
  constructor
  · rw[←hGa.2.1,←hGb.2.1,hAₐ,hAᵦ,hA]
    simp only[phaseAngle_add_int]
  · rw[←hGa.2.2,←hGb.2.2,hBₐ,hBᵦ,hB]
    simp only[phaseAngle_add_int]

end GeneralMultibrot.ActualNormalizedFilledEnd
