/- Compatible genuine source/model phase maps at every pulled depth.
All compatibility is uniqueness of actual ray-coordinate limits, not
a symbolic identification between independently chosen model parameters. -/
module
public import GeneralMultibrot.ActualAKLSSharedNormalizedCharts

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualPairedRelativePuzzleMarking GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualHybridMarkedPreimagePhases GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPuzzlePullbackRecurrence
namespace GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
set_option maxHeartbeats 4000000

lemma full_pulled_phases_membership {d n:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)(T:TrackedReturn d hd c n)(m:ℕ){x w:ℂ}:
    w∈physicalFullPulledPhases T m x↔‖w‖=1∧∃z∈littleFill T.L,
      ((criticalIter d c)^[n])^[m] z=x∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c w) (𝓝[>] 0) (𝓝 z):=by
  constructor
  · intro hw
    obtain ⟨u,hu,hwN,hwP,hz⟩:=mem_iUnion₂.1 hw
    exact ⟨hwN,hz⟩
  · rintro ⟨hw,z,hz,hZ,hLand⟩
    have hP:w^(d^(n*m))∈actualLandedPhases d hd c x:=by
      refine ⟨by simp [norm_pow,hw],?_⟩
      have he:=image_ray_lands hd (globalChart d hd) hc hw (n*m) hLand
      have hIter:orbitPoint d c z (n*m)=x:=by rw [orbitPoint,iterate_mul];exact hZ
      rwa [hIter] at he
    exact mem_iUnion₂.2 ⟨w^(d^(n*m)),hP,hw,rfl,z,hz,hZ,hLand⟩

theorem full_pulled_phases_mono {d n:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)(T:TrackedReturn d hd c n){x:ℂ}
    (hFix:((criticalIter d c)^[n]) x=x):
    Monotone (fun m=>physicalFullPulledPhases T m x):=by
  intro m N hm w hw
  obtain ⟨hW,z,hz,hZ,hLand⟩:=(full_pulled_phases_membership hc T m).1 hw
  have hIter(k:ℕ):((criticalIter d c)^[n])^[k] x=x:=by
    induction k with
    | zero=>rfl
    | succ k ih=>rw [iterate_succ_apply',ih,hFix]
  apply (full_pulled_phases_membership hc T N).2
  refine ⟨hW,z,hz,?_,hLand⟩
  rw [show N=N-m+m by omega,iterate_add_apply,hZ,hIter]

/-- True all-depth phase functions, with exact d^m relations and
compatibility on the nested original physical marked index sets. -/
structure PhaseFamily {d n:ℕ}{hd:2≤d}{a b:ℂ}
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S) where
  Ha : ℕ→ℂ→ℂ
  Hb : ℕ→ℂ→ℂ
  Xmono : Monotone (fun m=>physicalFullPulledPhases S.base.left m C.x)
  Xcommon : ∀m,physicalFullPulledPhases S.base.left m C.x=physicalFullPulledPhases S.base.right m C.y
  HaBij : ∀m,BijOn (Ha m) (physicalFullPulledPhases S.base.left m C.x)
    (pulledPhases d m (actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)))
  HbBij : ∀m,BijOn (Hb m) (physicalFullPulledPhases S.base.left m C.x)
    (pulledPhases d m (actualLandedPhases d hd C.Cb.a (C.Cb.J C.y)))
  HaPow : ∀m w,w∈physicalFullPulledPhases S.base.left m C.x→
    (Ha m w)^(d^m)=C.Ha (w^(d^(n*m)))
  HbPow : ∀m w,w∈physicalFullPulledPhases S.base.left m C.x→
    (Hb m w)^(d^m)=C.Hb (w^(d^(n*m)))
  HaLim : ∀m w,w∈physicalFullPulledPhases S.base.left m C.x→
    Tendsto (fun t=>globalPhi d hd C.Ca.a (C.Ca.J (rayPt (fun p=>globalChi d hd p.1 p.2) a w t))) (𝓝[>] 0) (𝓝 (Ha m w))
  HbLim : ∀m w,w∈physicalFullPulledPhases S.base.left m C.x→
    Tendsto (fun t=>globalPhi d hd C.Cb.a (C.Cb.J (rayPt (fun p=>globalChi d hd p.1 p.2) b w t))) (𝓝[>] 0) (𝓝 (Hb m w))
  HaCompat : ∀m N w,m≤N→w∈physicalFullPulledPhases S.base.left m C.x→Ha m w=Ha N w
  HbCompat : ∀m N w,m≤N→w∈physicalFullPulledPhases S.base.left m C.x→Hb m w=Hb N w

theorem actual_phase_family_exists {d n:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S):
    Nonempty (PhaseFamily C):=by
  classical
  have hq:0<C.q:=by have := C.hq;omega
  have hn:=S.base.hn
  choose Hₐ hₐ hAl using fun m=>actual_full_lift_labeling hd hn hq ha
    S.base.left C.Ca C.hxK C.hxP C.Ha C.hBijA C.hPer C.hLimA m
  choose Hᵦ hᵦ hBl using fun m=>actual_full_lift_labeling hd hn hq hb
    S.base.right C.Cb C.hyK C.hyP C.Hb C.hBijB
    (fun w hw=>C.hPer w (C.hΘ.symm ▸ hw)) C.hLimB m
  have hXeq(m:ℕ):physicalFullPulledPhases S.base.left m C.x=physicalFullPulledPhases S.base.right m C.y:=
    actual_common_full_pulled_physical_phases hd hq ha hb S C.hxP C.hyP C.hΘ C.hPer m
  have hMono:=full_pulled_phases_mono ha.1 S.base.left C.hxP.periodic.2
  have hLa(m:ℕ)(w:ℂ)(hw:w∈physicalFullPulledPhases S.base.left m C.x):=
    (hAl m w hw).2.1
  have hLb(m:ℕ)(w:ℂ)(hw:w∈physicalFullPulledPhases S.base.left m C.x):=
    (hBl m w (hXeq m ▸ hw)).2.1
  exact ⟨⟨Hₐ,Hᵦ,hMono,hXeq,hₐ,fun m=>(hXeq m).symm ▸ hᵦ m,
    fun m w hw=>(hAl m w hw).1,fun m w hw=>(hBl m w (hXeq m ▸ hw)).1,
    hLa,hLb,
    fun m N w hMN hw=>tendsto_nhds_unique (hLa m w hw) (hLa N w (hMono hMN hw)),
    fun m N w hMN hw=>tendsto_nhds_unique (hLb m w hw) (hLb N w (hMono hMN hw))⟩⟩

lemma base_phase_mem_all_depths {d n:ℕ}{hd:2≤d}{a b:ℂ}
    (ha:a∈multibrotSet d){S:StrongPairedReturn d hd a b n}
    (C:SharedRelativeCharts S)(P:PhaseFamily C){u:ℂ}
    (hu:u∈actualLandedPhases d hd a C.x)(m:ℕ):
    u∈physicalFullPulledPhases S.base.left m C.x:=by
  apply P.Xmono (Nat.zero_le m)
  exact (full_pulled_phases_membership ha S.base.left 0).2
    ⟨hu.1,C.x,C.hxK,rfl,hu.2⟩

lemma phase_family_base_values {d n:ℕ}{hd:2≤d}{a b:ℂ}
    (ha:a∈multibrotSet d){S:StrongPairedReturn d hd a b n}
    (C:SharedRelativeCharts S)(P:PhaseFamily C){u:ℂ}
    (hu:u∈actualLandedPhases d hd a C.x)(m:ℕ):
    P.Ha m u=C.Ha u∧P.Hb m u=C.Hb u:=by
  have hm:=base_phase_mem_all_depths ha C P hu m
  exact ⟨tendsto_nhds_unique (P.HaLim m u hm) (C.hLimA u hu),
    tendsto_nhds_unique (P.HbLim m u hm) (C.hLimB u (C.hΘ ▸ hu))⟩

end GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
