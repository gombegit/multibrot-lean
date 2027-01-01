/- One degree-root rotation of the right genuine model straightening
makes the entire actual marked phase family literally identical.
This uses the already verified all-depth angular rigidity theorem;
the rotation is an actual analytic model conjugacy. -/
module
public import GeneralMultibrot.ActualAKLSRotateHybridChart

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualPairedRelativePuzzleMarking
open GeneralMultibrot.ActualCommonInitialPortrait GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualAKLSPhaseRotationRigidity
open GeneralMultibrot.ActualAKLSRotateHybridChart GeneralMultibrot.ActualAKLSModelRotation
namespace GeneralMultibrot.ActualAKLSAlignedSharedCharts
set_option maxHeartbeats 4000000

theorem actual_rotate_shared_right {d n:ℕ}{hd:2≤d}{a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)
    {ω:ℂ}(hω:ω^(d-1)=1)(hJ:IsHomeomorph C.Cb.J):
    ∃D:SharedRelativeCharts S,D.Ca=C.Ca∧D.Cb=rotatedModelChart hω C.Cb∧D.x=C.x∧D.y=C.y∧D.q=C.q:=by
  let B:=rotatedModelChart hω C.Cb
  let H:ℂ→ℂ:=fun u=>ω*C.Hb u
  have hN:‖ω‖=1:=Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have hω0:ω≠0:=norm_ne_zero_iff.1 (hN.trans_ne one_ne_zero)
  have hFix:ExactPeriodicPoint d B.a (B.J C.y) 1:=by
    apply exact_fixed
    change (ω*C.Cb.J C.y)^d+ω*C.Cb.a=ω*C.Cb.J C.y
    rw [rotation_step (by omega) hω]
    have he:criticalIter d C.Cb.a (C.Cb.J C.y)=C.Cb.J C.y:=C.hyMod.periodic.2
    exact congrArg (fun z:ℂ=>ω*z) he
  have hDiv:∃u∈actualLandedPhases d hd B.a (B.J C.y),
      ∃v∈actualLandedPhases d hd B.a (B.J C.y),u≠v:=by
    obtain ⟨u,hu,v,hv,hNe⟩:=C.hDivB
    refine ⟨ω*u,(actual_landed_phase_rotate_iff hd hω C.Cb.ha.1 hu.1).2 hu,
      ω*v,(actual_landed_phase_rotate_iff hd hω C.Cb.ha.1 hv.1).2 hv,
      fun he=>hNe (mul_left_cancel₀ hω0 he)⟩
  have hBij:BijOn H (actualLandedPhases d hd b C.y) (actualLandedPhases d hd B.a (B.J C.y)):=by
    refine ⟨?_,?_,?_⟩
    · intro u hu
      have h:=C.hBijB.mapsTo hu
      exact (actual_landed_phase_rotate_iff hd hω C.Cb.ha.1 h.1).2 h
    · intro u hu v hv he
      exact C.hBijB.injOn hu hv (mul_left_cancel₀ hω0 he)
    · intro w hw
      let v:=w/ω
      have he:ω*v=w:=by dsimp [v];rw [mul_comm,div_mul_cancel₀ _ hω0]
      have hvN:‖v‖=1:=by dsimp [v];rw [norm_div,hw.1,hN,div_one]
      have hv:v∈actualLandedPhases d hd C.Cb.a (C.Cb.J C.y):=
        (actual_landed_phase_rotate_iff hd hω C.Cb.ha.1 hvN).1 (he.symm ▸ hw)
      obtain ⟨u,hu,huEq⟩:=C.hBijB.surjOn hv
      exact ⟨u,hu,by dsimp [H];rw [huEq,he]⟩
  have hLim(u:ℂ)(hu:u∈actualLandedPhases d hd b C.y):
      Tendsto (fun t=>globalPhi d hd B.a (B.J (rayPt (fun p=>globalChi d hd p.1 p.2) b u t))) (𝓝[>]0) (𝓝 (H u)):=
    actual_rotated_model_phase_limit hb.1 S.base.hn C.Cb hω hJ hu.1 (C.hLimB u hu)
  let D:SharedRelativeCharts S:=⟨C.Ca,B,C.x,C.y,C.q,C.hq,C.hxK,C.hyK,C.hxP,C.hyP,
    C.hxMod,hFix,C.hDivA,hDiv,C.hΘ,C.hPer,C.hTwo,C.Ha,H,C.hBijA,hBij,C.hLimA,hLim⟩
  exact ⟨D,rfl,rfl,rfl,rfl,rfl⟩

/-- Actual model comparison can now take identical numerical phases
at ALL pulled depths, without an additional combinatorial assumption. -/
theorem actual_phase_aligned_shared_models {d n:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    {ζ:ℂ}(hζ:ζ^(d-1)=1)
    (hEq:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Hb m w=ζ*P.Ha m w)
    (hJ:IsHomeomorph C.Cb.J):
    ∃D:SharedRelativeCharts S,∃Q:PhaseFamily D,D.Ca=C.Ca∧
      D.Cb.a=ζ⁻¹*C.Cb.a∧(∀z,D.Cb.J z=ζ⁻¹*C.Cb.J z)∧
      D.x=C.x∧D.y=C.y∧D.q=C.q∧
      ∀m w,w∈physicalFullPulledPhases S.base.left m D.x→Q.Ha m w=Q.Hb m w:=by
  have hN:‖ζ‖=1:=Complex.norm_eq_one_of_pow_eq_one hζ (by omega)
  have hζ0:ζ≠0:=norm_ne_zero_iff.1 (hN.trans_ne one_ne_zero)
  have hInv:(ζ⁻¹)^(d-1)=1:=by rw [inv_pow,hζ,inv_one]
  obtain ⟨D,hDa,hDb,hDx,hDy,hDq⟩:=actual_rotate_shared_right ha hb C hInv hJ
  obtain ⟨Q⟩:=actual_phase_family_exists hd ha hb D
  refine ⟨D,Q,hDa,by rw [hDb];rfl,fun z=>by rw [hDb];rfl,hDx,hDy,hDq,?_⟩
  intro m w hw
  have hwC:w∈physicalFullPulledPhases S.base.left m C.x:=hDx ▸ hw
  have hA:Q.Ha m w=P.Ha m w:=by
    have h:=Q.HaLim m w hw
    rw [hDa] at h
    exact tendsto_nhds_unique h (P.HaLim m w hwC)
  have hB:Q.Hb m w=ζ⁻¹*P.Hb m w:=by
    have h:=Q.HbLim m w hw
    rw [hDb] at h
    exact tendsto_nhds_unique h (actual_rotated_model_phase_limit hb.1 S.base.hn C.Cb hInv hJ
      ((full_pulled_phases_membership ha.1 S.base.left m).1 hwC).1 (P.HbLim m w hwC))
  rw [hA,hB,hEq m w hwC,←mul_assoc,inv_mul_cancel₀ hζ0,one_mul]

theorem actual_aligned_base_portraits {d n:ℕ}{hd:2≤d}{a b:ℂ}
    (ha:a∈multibrotSet d){S:StrongPairedReturn d hd a b n}
    (C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hEq:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Ha m w=P.Hb m w):
    actualLandedPhases d hd C.Ca.a (C.Ca.J C.x)=
      actualLandedPhases d hd C.Cb.a (C.Cb.J C.y):=by
  have hBase(u:ℂ)(hu:u∈actualLandedPhases d hd a C.x):C.Ha u=C.Hb u:=by
    have he:=hEq 0 u (base_phase_mem_all_depths ha C P hu 0)
    rwa [(phase_family_base_values ha C P hu 0).1,(phase_family_base_values ha C P hu 0).2] at he
  ext v
  constructor
  · intro hv
    obtain ⟨u,hu,rfl⟩:=C.hBijA.surjOn hv
    rw [hBase u hu]
    exact C.hBijB.mapsTo (C.hΘ ▸ hu)
  · intro hv
    obtain ⟨u,hu,rfl⟩:=C.hBijB.surjOn hv
    have huA:u∈actualLandedPhases d hd a C.x:=C.hΘ.symm ▸ hu
    rw [←hBase u huA]
    exact C.hBijA.mapsTo huA

/-- Every independently constructed complete marking uses the same
actual model phase on both sides. The theorem is not based on choice
of its labeling functions. -/
theorem actual_aligned_puzzle_marking_phases {d n m:ℕ}{hd:2≤d}{a b:ℂ}
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hEq:∀m w,w∈physicalFullPulledPhases S.base.left m C.x→P.Ha m w=P.Hb m w)
    (M:PairedPuzzleMarking S C.Ca C.Cb C.x C.y m)(i:M.X):
    M.qa i=M.qb i:=by
  have hw:(i:ℂ)∈physicalFullPulledPhases S.base.left m C.x:=M.Xleft ▸ i.2
  exact (tendsto_nhds_unique (M.qaLim i) (P.HaLim m i hw)).trans
    ((hEq m i hw).trans (tendsto_nhds_unique (P.HbLim m i hw) (M.qbLim i)))

end GeneralMultibrot.ActualAKLSAlignedSharedCharts
