/-
The true physical backward phase sets of a protected common periodic
divider inside paired little fills coincide at EVERY old-return
depth, without symbolic tuning.
-/
module
public import GeneralMultibrot.ActualStrongPairedSatellite
public import GeneralMultibrot.ActualHybridMarkedPreimagePhases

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
open GeneralMultibrot.ActualEventualMarkedSurvivorTransfer GeneralMultibrot.ActualHybridRepellingInfiniteTransfer
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.RayPullbackLanding
namespace GeneralMultibrot.ActualCommonMarkedInversePhaseSets
set_option maxHeartbeats 3400000

theorem actual_common_physical_inverse_phase_subset {d n q:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (S:PairedReturn d hd a b n)
    (hFor:EventualMarkTransfer (n:=n) hd a b (littleFill S.left.L) (littleFill S.right.L))
    (hx:ExactPeriodicPoint d a x n)
    (hu:‖u‖=1) (huP:u^(d^(n*q))=u)
    (huR:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 y)) (m:ℕ):
    physicalMarkedLiftPhases S.left.L hd m x u⊆physicalMarkedLiftPhases S.right.L hd m y u:=by
  intro v hv
  obtain ⟨hvN,hvP,z,hz,hzF,hzR⟩:=hv
  have hp:0<n*q:=Nat.mul_pos S.hn hq
  have hvE:v∈eventualPhaseSet d (n*m) (n*q):=⟨hvN,by rw [hvP,huP]⟩
  have hR:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b (v^(d^(n*m)))) (𝓝[>] 0) (𝓝 y):=by rwa [hvP]
  obtain ⟨w,hwF,hwK,hwRay⟩:=ray_landing_pullback_iterate hd (globalChart d hd) hb.1 hvN (n*m) hR
  have hzCycle:ExactPeriodicPoint d a (orbitPoint d a z (n*m)) n:=by
    have e:orbitPoint d a z (n*m)=x:=by rw [orbitPoint,iterate_mul];exact hzF
    rwa [e]
  have hwK':w∈littleFill S.right.L:=hFor hp le_rfl le_rfl hvE hzCycle hzR hwRay hz
  refine ⟨hvN,hvP,w,hwK',?_,hwRay⟩
  rw [←iterate_mul]
  exact hwF

theorem actual_common_physical_marked_lift_phases {d n q:ℕ} (hd:2≤d) (hq:0<q)
    {a b x y u:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d)
    (S:StrongPairedReturn d hd a b n)
    (hx:ExactPeriodicPoint d a x n) (hy:ExactPeriodicPoint d b y n)
    (hu:‖u‖=1) (huP:u^(d^(n*q))=u)
    (huL:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) a u) (𝓝[>] 0) (𝓝 x))
    (huR:Tendsto (rayPt (fun t=>globalChi d hd t.1 t.2) b u) (𝓝[>] 0) (𝓝 y)) (m:ℕ):
    physicalMarkedLiftPhases S.base.left.L hd m x u=physicalMarkedLiftPhases S.base.right.L hd m y u:=by
  have h1:=actual_common_physical_inverse_phase_subset hd hq ha hb S.base S.forward hx hu huP huR m
  let Srev:PairedReturn d hd b a n:=⟨S.base.hn,S.base.right,S.base.left,eventualMarkTransfer_periodic S.backward⟩
  have h2:=actual_common_physical_inverse_phase_subset hd hq hb ha Srev S.backward hy hu huP huL m
  exact le_antisymm h1 h2

/-- Exact genuine normalized chart of one tracked return. -/
structure ModelChart {d n:ℕ} {hd:2≤d} {c:ℂ} (T:TrackedReturn d hd c n) where
  a : ℂ
  ha : a∈RepellingInfinite d
  J : ℂ→ℂ
  V0 : Set ℂ
  J0 : J 0=0
  Jc : ContinuousOn J T.L.V
  Ji : InjOn J T.L.V
  Vo : IsOpen V0
  KV : littleFill T.L⊆V0
  VU : V0⊆T.L.U
  Conj : ∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z)
  Img : J '' littleFill T.L=filledJuliaSet d a
  OpenJ : ∀W:Set ℂ,IsOpen W→W⊆T.L.V→IsOpen (J '' W)

theorem actual_model_chart_exists {d n:ℕ} (hd:2≤d) (hn:0<n) {c:ℂ} (hc:c∈RepellingInfinite d)
    (T:TrackedReturn d hd c n):Nonempty (ModelChart T):=by
  obtain ⟨a,ha,J,V0,hJ0,hJc,hJi,hVo,hKV,hVU,hCJ,hImg,hOpen⟩:=
    actual_repellingInfinite_little_return_straightens hd hn hc T.L T.hU T.hVc T.hVb T.hVf T.hSkip T.h0
  exact ⟨⟨a,ha,J,V0,hJ0,hJc,hJi,hVo,hKV,hVU,hCJ,hImg,hOpen⟩⟩

theorem actual_preperiodic_multiplier_ne_zero {d m n:ℕ} (hd:2≤d) {c z x:ℂ}
    (hc:c∈RepellingInfinite d) (hn:0<n)
    (hZ:orbitPoint d c z m=x) (hx:orbitPoint d c x n=x) :
    cycleMultiplier d c z m≠0:=by
  have hper:orbitPoint d c (orbitPoint d c z m) n=orbitPoint d c z m:=by rwa [hZ]
  have hAvoid:=preperiodic_orbit_misses_critical hc hn hper
  intro he
  obtain ⟨i,hi,h0⟩:=(cycleMultiplier_eq_zero_iff hd c z m).1 he
  exact hAvoid i h0

end GeneralMultibrot.ActualCommonMarkedInversePhaseSets
