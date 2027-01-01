/-
The same genuine physical marked inverse phases correspond bijectively
to all intrinsic d^m-root phases in BOTH actual normalized models.
The precise intrinsic labels require a separate orientation-normalizing
argument; the co-landing and physical accesses are retained exactly.
-/
module
public import GeneralMultibrot.ActualCommonMarkedInversePhaseSets

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRationalFibers GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualFiniteCutPeriodicLamination GeneralMultibrot.ActualFiniteCutRationalLamination
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualHybridMarkedPreimagePhases GeneralMultibrot.ActualHybridPeriodicAccess
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets
namespace GeneralMultibrot.ActualCommonIntrinsicPreimageAccess
set_option maxHeartbeats 3400000

theorem actual_common_inverse_phase_models {d n q:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (S:StrongPairedReturn d hd a b n) (Ca:ModelChart S.base.left) (Cb:ModelChart S.base.right)
    (hx:x∈littleFill S.base.left.L) (hy:y∈littleFill S.base.right.L)
    (hxP:ExactPeriodicPoint d a x n) (hyP:ExactPeriodicPoint d b y n)
    (hu:‖u‖=1) (huP:u^(d^(n*q))=u)
    (huL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 x))
    (huR:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 y)):
    ∃va vb:ℂ,‖va‖=1∧‖vb‖=1∧va^(d^q)=va∧vb^(d^q)=vb∧
    Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a u t))) (𝓝[>] 0) (𝓝 va)∧
    Tendsto (fun t=>globalPhi d hd Cb.a (Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b u t))) (𝓝[>] 0) (𝓝 vb)∧
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Ca.a va) (𝓝[>] 0) (𝓝 (Ca.J x))∧
    Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) Cb.a vb) (𝓝[>] 0) (𝓝 (Cb.J y))∧
    ∀m:ℕ,∃Ha Hb:ℂ→ℂ,
      BijOn Ha (physicalMarkedLiftPhases S.base.left.L hd m x u) {p:ℂ|p^(d^m)=va}∧
      BijOn Hb (physicalMarkedLiftPhases S.base.left.L hd m x u) {p:ℂ|p^(d^m)=vb}∧
      (∀w∈physicalMarkedLiftPhases S.base.left.L hd m x u,
        Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a w t))) (𝓝[>] 0) (𝓝 (Ha w))∧
        Tendsto (fun t=>globalPhi d hd Cb.a (Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b w t))) (𝓝[>] 0) (𝓝 (Hb w))) :=by
  let T:=S.base.left
  let T':=S.base.right
  have hn:=S.base.hn
  obtain ⟨va,hva,hvaP,hvaLim,hvaRay⟩:=hybrid_periodic_ray_transfer hd hn hq ha.1 Ca.ha.1 T.L
    Ca.Jc Ca.Ji Ca.Vo Ca.KV Ca.VU Ca.Conj Ca.Img hx hu huP huL
  obtain ⟨vb,hvb,hvbP,hvbLim,hvbRay⟩:=hybrid_periodic_ray_transfer hd hn hq hb.1 Cb.ha.1 T'.L
    Cb.Jc Cb.Ji Cb.Vo Cb.KV Cb.VU Cb.Conj Cb.Img hy hu huP huR
  have hModelFixA:orbitPoint d Ca.a (Ca.J x) 1=Ca.J x:=by
    change criticalIter d Ca.a (Ca.J x)=Ca.J x
    have he:(criticalIter d a)^[n] x=x:=hxP.periodic.2
    rw [←Ca.Conj x (Ca.KV hx),he]
  have hModelFixB:orbitPoint d Cb.a (Cb.J y) 1=Cb.J y:=by
    change criticalIter d Cb.a (Cb.J y)=Cb.J y
    have he:(criticalIter d b)^[n] y=y:=hyP.periodic.2
    rw [←Cb.Conj y (Cb.KV hy),he]
  refine ⟨va,vb,hva,hvb,hvaP,hvbP,hvaLim,hvbLim,hvaRay,hvbRay,?_⟩
  intro m
  have hSet:=actual_common_physical_marked_lift_phases hd hq ha hb S hxP hyP hu huP huL huR m
  have hRegC:∀z∈littleFill T.L,((criticalIter d a)^[n])^[m] z=x→cycleMultiplier d a z (n*m)≠0:=by
    intro z hz hzF
    exact actual_preperiodic_multiplier_ne_zero hd ha hn (by rw [orbitPoint,iterate_mul];exact hzF) hxP.periodic.2
  have hRegC':∀z∈littleFill T'.L,((criticalIter d b)^[n])^[m] z=y→cycleMultiplier d b z (n*m)≠0:=by
    intro z hz hzF
    exact actual_preperiodic_multiplier_ne_zero hd hb hn (by rw [orbitPoint,iterate_mul];exact hzF) hyP.periodic.2
  have hRegA:∀z:ℂ,(criticalIter d Ca.a)^[m] z=Ca.J x→cycleMultiplier d Ca.a z m≠0:=by
    intro z hz
    exact actual_preperiodic_multiplier_ne_zero hd Ca.ha one_pos hz hModelFixA
  have hRegB:∀z:ℂ,(criticalIter d Cb.a)^[m] z=Cb.J y→cycleMultiplier d Cb.a z m≠0:=by
    intro z hz
    exact actual_preperiodic_multiplier_ne_zero hd Cb.ha one_pos hz hModelFixB
  obtain ⟨Ha,hHa,hLimA⟩:=actual_hybrid_marked_preimage_phase_bijection hd hn hq ha.1 Ca.ha.1 T.L
    Ca.Jc Ca.Ji Ca.Vo Ca.KV Ca.VU Ca.Conj Ca.Img hx hu huP hva huL hvaRay hvaLim hRegC hRegA
  obtain ⟨Hb,hHb,hLimB⟩:=actual_hybrid_marked_preimage_phase_bijection hd hn hq hb.1 Cb.ha.1 T'.L
    Cb.Jc Cb.Ji Cb.Vo Cb.KV Cb.VU Cb.Conj Cb.Img hy hu huP hvb huR hvbRay hvbLim hRegC' hRegB
  refine ⟨Ha,Hb,hHa,hSet.symm ▸ hHb,?_⟩
  intro w hw
  exact ⟨(hLimA w hw).1,(hLimB w (hSet ▸ hw)).1⟩

end GeneralMultibrot.ActualCommonIntrinsicPreimageAccess
