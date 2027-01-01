/-
A genuine marked dividing fixed point of an old normalized little
return. The complete set of normalized depth-m puzzle rays is
bijective to the physical subset of all n*m-return pullbacks of
the common physical full dividing portrait. Every mapped ray retains
its actual landing and full circular limit.
-/
module
public import GeneralMultibrot.ActualCommonIntrinsicPreimageAccess
public import GeneralMultibrot.ActualPuzzlePullbackRecurrence

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualFiniteCutRationalLamination GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridMarkedPreimagePhases
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualHybridChildSurvivorCharacterization
namespace GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
set_option maxHeartbeats 4000000

def physicalFullPulledPhases {d n:ℕ} {hd:2≤d} {c:ℂ} (T:TrackedReturn d hd c n) (m:ℕ) (x:ℂ):Set ℂ:=
  ⋃u∈actualLandedPhases d hd c x,physicalMarkedLiftPhases T.L hd m x u

theorem actual_physicalFullPulledPhases_finite {d n q:ℕ} {hd:2≤d} {c:ℂ}
    (hn:0<n) (hq:0<q) (T:TrackedReturn d hd c n) {x:ℂ}
    (hPeriod:∀u∈actualLandedPhases d hd c x,u^(d^(n*q))=u) (m:ℕ):
    (physicalFullPulledPhases T m x).Finite:=by
  refine (eventualPhaseSet_finite hd (Nat.mul_pos hn hq) (m:=n*m)).subset ?_
  intro w hw
  obtain ⟨u,hu,hwN,hwP,z,hz,hZ,hL⟩:=mem_iUnion₂.1 hw
  exact ⟨hwN,by rw [hwP,hPeriod u hu]⟩

theorem actual_full_lift_labeling {d n q:ℕ} (hd:2≤d) (hn:0<n) (hq:0<q)
    {c x:ℂ} (hc:c∈RepellingInfinite d) (T:TrackedReturn d hd c n) (C:ModelChart T)
    (hx:x∈littleFill T.L) (hxP:ExactPeriodicPoint d c x n)
    (H0:ℂ→ℂ)
    (hBij:BijOn H0 (actualLandedPhases d hd c x) (actualLandedPhases d hd C.a (C.J x)))
    (hPeriod:∀u∈actualLandedPhases d hd c x,u^(d^(n*q))=u)
    (hLim:∀u∈actualLandedPhases d hd c x,
      Tendsto (fun t=>globalPhi d hd C.a (C.J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H0 u)))
    (m:ℕ):
    ∃H:ℂ→ℂ,BijOn H (physicalFullPulledPhases T m x) (pulledPhases d m (actualLandedPhases d hd C.a (C.J x)))∧
      ∀w∈physicalFullPulledPhases T m x,
        (H w)^(d^m)=H0 (w^(d^(n*m)))∧
        Tendsto (fun t=>globalPhi d hd C.a (C.J (rayPt (fun p=>globalChi d hd p.1 p.2) c w t))) (𝓝[>] 0) (𝓝 (H w))∧
        ∀z∈littleFill T.L,((criticalIter d c)^[n])^[m] z=x→
          Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 z)→
          Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.a (H w)) (𝓝[>] 0) (𝓝 (C.J z)):=by
  classical
  let Θ:=actualLandedPhases d hd c x
  let Θ':=actualLandedPhases d hd C.a (C.J x)
  let X:=physicalFullPulledPhases T m x
  let Y:=pulledPhases d m Θ'
  have hModFix:orbitPoint d C.a (C.J x) 1=C.J x:=by
    change criticalIter d C.a (C.J x)=C.J x
    have he:(criticalIter d c)^[n] x=x:=hxP.periodic.2
    rw [←C.Conj x (C.KV hx),he]
  have hRegC:∀z∈littleFill T.L,((criticalIter d c)^[n])^[m] z=x→cycleMultiplier d c z (n*m)≠0:=by
    intro z hz hzF
    exact actual_preperiodic_multiplier_ne_zero hd hc hn (by rw [orbitPoint,iterate_mul];exact hzF) hxP.periodic.2
  have hRegA:∀z:ℂ,(criticalIter d C.a)^[m] z=C.J x→cycleMultiplier d C.a z m≠0:=by
    intro z hz
    exact actual_preperiodic_multiplier_ne_zero hd C.ha one_pos hz hModFix
  have hEach(u:Θ):∃F:ℂ→ℂ,BijOn F (physicalMarkedLiftPhases T.L hd m x u) {p:ℂ|p^(d^m)=H0 u}∧
    ∀w∈physicalMarkedLiftPhases T.L hd m x u,
      Tendsto (fun t=>globalPhi d hd C.a (C.J (rayPt (fun p=>globalChi d hd p.1 p.2) c w t))) (𝓝[>] 0) (𝓝 (F w))∧
      ∀z∈littleFill T.L,((criticalIter d c)^[n])^[m] z=x→
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 z)→
        Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.a (F w)) (𝓝[>] 0) (𝓝 (C.J z)):=
    actual_hybrid_marked_preimage_phase_bijection hd hn hq hc.1 C.ha.1 T.L
      C.Jc C.Ji C.Vo C.KV C.VU C.Conj C.Img hx u.2.1 (hPeriod _ u.2)
      (hBij.mapsTo u.2).1 u.2.2 (hBij.mapsTo u.2).2 (hLim _ u.2) hRegC hRegA
  choose F hF using hEach
  have hPow(w:ℂ)(hw:w∈X):w^(d^(n*m))∈Θ:=by
    obtain ⟨u,hu,hwN,hwP,_⟩:=mem_iUnion₂.mp hw
    exact hwP.symm ▸ hu
  let H:ℂ→ℂ:=fun w=>if hw:w∈X then F ⟨w^(d^(n*m)),hPow w hw⟩ w else 0
  have hHE(u:Θ)(w:ℂ)(hw:w∈physicalMarkedLiftPhases T.L hd m x u):H w=F u w:=by
    have hX:w∈X:=mem_iUnion₂.mpr ⟨u,u.2,hw⟩
    have he:(⟨w^(d^(n*m)),hPow w hX⟩:Θ)=u:=Subtype.ext hw.2.1
    simp only [H,dif_pos hX,he]
  have hProps(w:ℂ)(hw:w∈X):H w∈Y∧
    (H w)^(d^m)=H0 (w^(d^(n*m)))∧
    Tendsto (fun t=>globalPhi d hd C.a (C.J (rayPt (fun p=>globalChi d hd p.1 p.2) c w t))) (𝓝[>] 0) (𝓝 (H w))∧
    ∀z∈littleFill T.L,((criticalIter d c)^[n])^[m] z=x→
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 z)→
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) C.a (H w)) (𝓝[>] 0) (𝓝 (C.J z)):=by
    obtain ⟨u,hu,hwU⟩:=mem_iUnion₂.mp hw
    let U:Θ:=⟨u,hu⟩
    have he:=hHE U w hwU
    have hMap:(F U w)^(d^m)=H0 u:=(hF U).1.mapsTo hwU
    have hNorm:‖F U w‖=1:=by
      have e:=congrArg norm hMap
      rw [norm_pow,(hBij.mapsTo hu).1] at e
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (by omega:d≠0))).mp e
    refine ⟨⟨by rw [he];exact hNorm,by rw [he,hMap];exact hBij.mapsTo hu⟩,?_,?_⟩
    · rw [he,hMap,hwU.2.1]
    · rw [he];exact (hF U).2 w hwU
  have hInj:InjOn H X:=by
    intro w hw v hv he
    have hEqual:H0 (w^(d^(n*m)))=H0 (v^(d^(n*m))):=
      ((hProps w hw).2.1).symm.trans ((congrArg (fun p:ℂ=>p^(d^m)) he).trans (hProps v hv).2.1)
    have hP:=hBij.injOn (hPow w hw) (hPow v hv) hEqual
    obtain ⟨u,hu,hwU⟩:=mem_iUnion₂.mp hw
    obtain ⟨u',hu',hvU⟩:=mem_iUnion₂.mp hv
    have hUU:u=u':=hwU.2.1.symm.trans (hP.trans hvU.2.1)
    subst u'
    let U:Θ:=⟨u,hu⟩
    exact (hF U).1.injOn hwU hvU ((hHE U w hwU).symm.trans (he.trans (hHE U v hvU)))
  have hSurj:SurjOn H X Y:=by
    intro y hy
    obtain ⟨u,hu,he⟩:=hBij.surjOn hy.2
    let U:Θ:=⟨u,hu⟩
    have hRoot:y∈{p:ℂ|p^(d^m)=H0 u}:=he.symm
    obtain ⟨w,hw,hW⟩:=(hF U).1.surjOn hRoot
    exact ⟨w,mem_iUnion₂.mpr ⟨u,hu,hw⟩,(hHE U w hw).trans hW⟩
  exact ⟨H,⟨fun w hw=>(hProps w hw).1,hInj,hSurj⟩,fun w hw=>(hProps w hw).2⟩

end GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
