/-
Exact positive-phase higher-period portrait through the same old
hybrid chart. First shift the physical phase by one iterate from
the critical-zero child and the normalized phase by one true
model iterate; the remaining p−1 physical iterates complete the
old return. Neither a rotation choice nor a symbolic tuning
angle is introduced.
-/
module
public import GeneralMultibrot.ActualDLDeeperPhaseBijection
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLDeeperPhaseBijection GeneralMultibrot.ActualDLValueChartPhaseBijection
open GeneralMultibrot.ActualHybridPreperiodicAccess GeneralMultibrot.ActualHybridRegularLift
open GeneralMultibrot.ActualHybridPositivePhaseChart GeneralMultibrot.ActualGRModelPhaseTransport
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualDLPositiveDeeperPhase
set_option maxHeartbeats 1900000

/-- Complete actual higher portrait on the positive value phase,
from the complete zero-phase transport and true regular ray lifts.
The exact shifted circular limit is retained for raw strips. -/
theorem actual_positive_deeper_phase_bijection {d n m q:ℕ}(hd:2≤d)(hn:0<n)(hm:0<m)(hq:2≤q)
    {c a b y:ℂ}(hc:c∈RepellingInfinite d)(ha:a∈RepellingInfinite d)
    (P:MarkedReturnData d n c)(hb:b∈littleFill P.L)
    (hp:ExactPeriodicPoint d c b (n*m))(hy:criticalIter d c b=y)
    {A:ℝ}(hA:A∈landingAngles d hd c b)(hAP:(phaseAngle A)^(d^((n*m)*q))=phaseAngle A)
    (J:ℂ≃ₜℂ)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J ''littleFill P.L=filledJuliaSet d a)
    (H:ℂ→ℂ)(hBij:BijOn H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)))
    (hLim:∀u∈actualLandedPhases d hd c b,Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun w=>globalChi d hd w.1 w.2) c u t))) (𝓝[>] 0) (𝓝 (H u))):
    let T:=J∘((criticalIter d c)^[n-1])
    T y=criticalIter d a (J b) ∧
    ∃G:ℂ→ℂ,BijOn G (actualLandedPhases d hd c y) (actualLandedPhases d hd a (T y)) ∧
      ∀u∈actualLandedPhases d hd c y,
        Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun w=>globalChi d hd w.1 w.2) c (u^(d^(n-1))) t))) (𝓝[>] 0) (𝓝 (G u)) ∧
        Tendsto (fun t=>globalPhi d hd a (T (rayPt (fun w=>globalChi d hd w.1 w.2) c u t))) (𝓝[>] 0) (𝓝 (G u)):=by
  classical
  let f:=criticalIter d c
  let g:=criticalIter d a
  let T:=J∘f^[n-1]
  let X0:=actualLandedPhases d hd c b
  let X:=actualLandedPhases d hd c y
  let Y0:=actualLandedPhases d hd a (J b)
  let Y:=actualLandedPhases d hd a (T y)
  have hT:T y=g (J b):=by
    change J (f^[n-1] y)=g (J b)
    rw[←hy,←iterate_succ_apply f (n-1) b,show (n-1).succ=n by omega,hConj _ (littleFill_subset_U P.L hb)]
  have hMu:cycleMultiplier d c b (n*m)≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 b _ hp.periodic)).ne')
  have hMu1:cycleMultiplier d c b 1≠0:=periodic_orbit_nonzero_multiplier hd hp.periodic hMu 1
  have hPmod:=actual_model_exact_point_period hn hm P hb hp J hConj
  have hMuM:cycleMultiplier d a (J b) m≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (ha.2.1 _ _ hPmod.periodic)).ne')
  have hMuM1:cycleMultiplier d a (J b) 1≠0:=periodic_orbit_nonzero_multiplier hd hPmod.periodic hMuM 1
  have hS0:BijOn (fun u:ℂ=>u^d) X0 X:=by
    simpa only[iterate_one,pow_one] using actual_regular_portrait_shift_bijOn hd hc.1
      (show f^[1] b=y by rw[iterate_one];exact hy) hMu1
  have hS1:BijOn (fun u:ℂ=>u^d) Y0 Y:=by
    simpa only[iterate_one,pow_one] using actual_regular_portrait_shift_bijOn hd ha.1
      (show g^[1] (J b)=T y by rw[iterate_one,hT]) hMuM1
  let k:ℂ→ℂ:=fun u=>if h:u∈X then Classical.choose (hS0.surjOn h) else 0
  have hk(u:ℂ)(hu:u∈X):k u∈X0∧(k u)^d=u:=by
    simpa only[k,dif_pos hu] using Classical.choose_spec (hS0.surjOn hu)
  let G:ℂ→ℂ:=fun u=>(H (k u))^d
  have hGB:BijOn G X Y:=by
    refine ⟨fun u hu=>hS1.mapsTo (hBij.mapsTo (hk u hu).1),?_,?_⟩
    · intro u hu v hv he
      have hEq:=hS1.injOn (hBij.mapsTo (hk u hu).1) (hBij.mapsTo (hk v hv).1) he
      have hEq':k u=k v:=hBij.injOn (hk u hu).1 (hk v hv).1 hEq
      rw[←(hk u hu).2,←(hk v hv).2,hEq']
    · intro z hz
      obtain ⟨v,hv,he⟩:=hS1.surjOn hz
      obtain ⟨w,hw,hwE⟩:=hBij.surjOn hv
      let u:=w^d
      have hu:u∈X:=hS0.mapsTo hw
      have hkw:k u=w:=hS0.injOn (hk u hu).1 hw (hk u hu).2
      refine ⟨u,hu,?_⟩
      dsimp[G];rw[hkw,hwE];exact he
  refine ⟨hT,G,hGB,?_⟩
  intro u hu
  have hku:=hk u hu
  have hN:0<(n*m)*q:=Nat.mul_pos (Nat.mul_pos hn hm) (by omega)
  have hKper:(k u)^(d^(n*(m*q)))=k u:=by
    rw[←Nat.mul_assoc]
    exact periodic_anchor_forces_every_landing_phase hd hc.1 hp hMu hN (norm_phaseAngle A) hku.1.1 hA hku.1.2 hAP
  have hPer:(k u)^(d^(n*(1+m*q)))=(k u)^(d^(n*1)):=by
    rw[Nat.mul_add,pow_add,mul_comm (d^(n*1)) (d^(n*(m*q))),pow_mul,hKper]
  obtain ⟨v,w,hv,hw,hVW,_,hvL,hwL,_,_⟩:=hybrid_preperiodic_ray_transfer
    (m:=1) (q:=m*q) hd hn (Nat.mul_pos hm (by omega)) hc.1 ha.1 P.L
    J.continuous.continuousOn J.injective.injOn P.L.Uopen (littleFill_subset_U P.L) (subset_refl _) hConj hImg
    hb hku.1.1 hPer hku.1.2
  have hvE:v=H (k u):=tendsto_nhds_unique hvL (hLim _ hku.1)
  have hwE:w=G u:=by rw[←hVW,hvE,pow_one]
  have hPow:(k u)^(d^(n*1))=u^(d^(n-1)):=by
    calc
      (k u)^(d^(n*1))=(k u)^(d^(1+(n-1))):=congrArg (fun j:ℕ=>(k u)^(d^j)) (by omega)
      _=_:=by rw[pow_add,pow_one,pow_mul,hku.2]
  have hL:Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c (u^(d^(n-1))) t))) (𝓝[>] 0) (𝓝 (G u)):=by
    rwa[hPow,hwE] at hwL
  refine ⟨hL,?_⟩
  obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
  have hθP:phaseAngle ((d:ℝ)^(n-1)*θ)=u^(d^(n-1)):=by
    rw[show (d:ℝ)^(n-1)=((d^(n-1):ℕ):ℝ) by simp,phaseAngle_pow,hθ]
  have hLS:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^(n-1)*θ)))) (𝓝[>] 0) (𝓝 (G u)):=by
    simpa only[physicalStrip_eq_angle_ray,hθP] using hL
  simpa only[physicalStrip_eq_angle_ray,hθ,T,Function.comp_apply] using (actual_shifted_phase_limit_iff (k:=n-1) hd hc.1 J θ).2 hLS

end GeneralMultibrot.ActualDLPositiveDeeperPhase
