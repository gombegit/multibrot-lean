/- A genuine primitive step supplies a common noncut beta anchor
for the original physical pair; its exact period and its marked
comparison are proved through the actual nested geometry and the
complete normalized all-depth labels, not symbolic tuning. -/
module
public import GeneralMultibrot.ActualAKLSPrimitiveBetaCore
public import GeneralMultibrot.ActualAKLSContactModelAlignment
public import GeneralMultibrot.ActualArbitraryChildPhaseNoncut

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.ActualRepellingPairFiniteCutReduction GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.ActualHybridPhaseEquivariance
open GeneralMultibrot.ActualHybridIntrinsicDivider GeneralMultibrot.ActualBetaNoncut
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.ActualArbitraryChildPhaseNoncut
open GeneralMultibrot.ActualAKLSPrimitiveBetaCore GeneralMultibrot.ActualAKLSContactModelAlignment
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
namespace GeneralMultibrot.ActualAKLSPrimitiveBetaPair
set_option maxHeartbeats 5500000

structure CommonPrimitiveBeta {d n:ℕ}{hd:2≤d}{a b:ℂ}
    {S:StrongPairedReturn d hd a b n}(C:SharedRelativeCharts S) where
  x:ℂ
  y:ℂ
  A:ℝ
  hx:x∈littleFill S.base.left.L
  hy:y∈littleFill S.base.right.L
  hxP:ExactPeriodicPoint d a x n
  hyP:ExactPeriodicPoint d b y n
  hA:A∈landingAngles d hd a x
  hB:A∈landingAngles d hd b y
  hAP:(phaseAngle A)^(d^n)=phaseAngle A
  hClass:landingAngles d hd a x=landingAngles d hd b y
  hNonA:IsPreconnected (littleFill S.base.left.L\{x})
  hNonB:IsPreconnected (littleFill S.base.right.L\{y})
  hNEA:(littleFill S.base.left.L\{x}).Nonempty
  hNEB:(littleFill S.base.right.L\{y}).Nonempty
  hxNe:x≠C.x
  hyNe:y≠C.y

/-- The actual primitive-lift data and retained chosen chart suffice
for a common physical marked noncut point on the new critical filled
set; a genuine fixed-return ray (not merely a model access) is obtained. -/
theorem actual_common_primitive_beta {d p s:ℕ}(hd:2≤d)(hs:2≤s)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)(hCut:Indistinguishable d a b)
    {S:StrongPairedReturn d hd a b p}(C:SharedRelativeCharts S)
    (T:PrimitiveLiftData (s:=s) C)(D:SharedRelativeCharts T.new)
    (hJA:IsHomeomorph D.Ca.J):
    Nonempty (CommonPrimitiveBeta D):=by
  let n:=p*s
  have hn:0<n:=T.new.base.hn
  have hPer:(phaseAngle (0:ℝ))^(d^1)=phaseAngle 0:=by simp [phaseAngle]
  obtain ⟨β,hβF,hβJ,hβLand⟩:=periodic_ray_lands hd (globalChart d hd) D.Ca.ha.1
    (norm_phaseAngle (0:ℝ)) one_pos hPer
  have hβA:(0:ℝ)∈landingAngles d hd D.Ca.a β:=hβLand
  have hβK:β∈filledJuliaSet d D.Ca.a:=(isClosed_filledJuliaSet hd _).frontier_subset hβJ
  have hβK':β∈D.Ca.J '' littleFill T.new.base.left.L:=D.Ca.Img.symm ▸ hβK
  obtain ⟨x,hx,hxJ⟩:=hβK'
  have hxFix:(criticalIter d a)^[n] x=x:=by
    apply hJA.injective
    rw [D.Ca.Conj _ (D.Ca.KV hx),hxJ]
    simpa only [iterate_one] using hβF
  have hxP:=actual_primitive_lift_full_period hd hs ha.1 S.base.hn C.Ca T.Na
    T.new.base.left.L T.nestA T.imageA T.primitiveA hx hxFix
  have hNonA:IsPreconnected (littleFill T.new.base.left.L\{x}):=by
    let E:=hJA.homeomorph D.Ca.J
    apply E.isEmbedding.isInducing.isPreconnected_image.mp
    change IsPreconnected (D.Ca.J '' (littleFill T.new.base.left.L\{x}))
    rw [image_diff hJA.injective,image_singleton,D.Ca.Img,hxJ]
    exact (actual_angle_zero_noncut hd D.Ca.ha.1 hβA).isPreconnected
  have hNEA:(littleFill T.new.base.left.L\{x}).Nonempty:=by
    obtain ⟨z,hz,w,hw,hzw⟩:=actual_little_fill_nontrivial hd hn T.new.base.left.L T.new.base.left.h0
    by_cases he:z=x
    · exact ⟨w,hw,fun h=>hzw (he.trans h.symm)⟩
    · exact ⟨z,hz,he⟩
  have hConnA: IsPreconnected (littleFill T.new.base.left.L):=
    (actual_littleFill_connected hd hn T.new.base.left.L T.new.base.left.hU T.new.base.left.hVb
      T.new.base.left.hVf T.new.base.left.hSkip T.new.base.left.h0).isPreconnected
  obtain ⟨u,hu,hUPer,hUL⟩:=actual_physical_fixed_return_access_of_noncut hd ha hxP
    (tracked_fill_subset_global hn T.new.base.left) (fun z hz=>littleFill_return_invariant _ hz)
    hConnA hx hNonA hNEA
  have hUP:u^(d^n)=u:=by simpa using hUPer
  obtain ⟨A,hAU⟩:=exists_real_angle hu
  have hA:A∈landingAngles d hd a x:=by
    change Tendsto (rayPt _ a (phaseAngle A)) _ _
    rw [hAU];exact hUL
  have hAP:(phaseAngle A)^(d^n)=phaseAngle A:=by rwa [hAU]
  obtain ⟨y,_,_,hYLand⟩:=periodic_ray_lands hd (globalChart d hd) hb.1 hu hn hUP
  have hB:A∈landingAngles d hd b y:=by
    change Tendsto (rayPt _ b (phaseAngle A)) _ _
    rw [hAU];exact hYLand
  have hUE:u∈eventualPhaseSet d 0 n:=⟨hu,by simpa using hUP⟩
  obtain ⟨hyP,hClass,_,_⟩:=actual_common_full_periodic_portrait hd hn ha hb hCut hxP hUE hUL hYLand
  have hy:y∈littleFill T.new.base.right.L:=
    T.new.base.higherMarkTransfer hn le_rfl hUE hxP hUL hYLand hx
  have hNonGeo:=actual_arbitrary_little_phase_noncut (i:=0) hd hn hn hb.1
    T.new.base.right.L T.new.base.right.hU T.new.base.right.hVc T.new.base.right.hVb
    T.new.base.right.hVf T.new.base.right.hSkip T.new.base.right.h0
    (by simpa only [iterate_zero,image_id] using hy) hB hAP
  have hNonB:IsPreconnected (littleFill T.new.base.right.L\{y}):=by
    simpa only [iterate_zero,image_id] using hNonGeo.2.2.2
  have hNEB:(littleFill T.new.base.right.L\{y}).Nonempty:=by
    simpa only [iterate_zero,image_id] using hNonGeo.2.2.1
  have hAx:D.Ca.J D.x≠0:=by
    intro he
    have h:=critical_orbit_cannot_meet_preperiodic D.Ca.ha (m:=0) (n:=1) one_pos
      (by simpa [orbitPoint] using D.hxMod.periodic.2) 0
    exact h (by simpa only [criticalOrbit_zero] using he.symm)
  have hBy:D.Cb.J D.y≠0:=by
    intro he
    have h:=critical_orbit_cannot_meet_preperiodic D.Cb.ha (m:=0) (n:=1) one_pos
      (by simpa [orbitPoint] using D.hyMod.periodic.2) 0
    exact h (by simpa only [criticalOrbit_zero] using he.symm)
  have hxNe:x≠D.x:=by
    intro he
    have e:=actual_intrinsic_divider_has_no_fixed_return_access hd hn ha.1 D.Ca.ha.1
      T.new.base.left.L D.Ca.Jc D.Ca.Ji D.Ca.Vo D.Ca.KV D.Ca.VU D.Ca.Conj D.Ca.Img
      D.hxK D.hxP.periodic.2 hAx D.hDivA
    exact e (he ▸ (show (markedPhases d n 1 hd a x).Nonempty from ⟨u,hu,hUPer,hUL⟩))
  have hyNe:y≠D.y:=by
    intro he
    have e:=actual_intrinsic_divider_has_no_fixed_return_access hd hn hb.1 D.Cb.ha.1
      T.new.base.right.L D.Cb.Jc D.Cb.Ji D.Cb.Vo D.Cb.KV D.Cb.VU D.Cb.Conj D.Cb.Img
      D.hyK D.hyP.periodic.2 hBy D.hDivB
    exact e (he ▸ (show (markedPhases d n 1 hd b y).Nonempty from ⟨u,hu,hUPer,hYLand⟩))
  exact ⟨⟨x,y,A,hx,hy,hxP,hyP,hA,hB,hAP,hClass,hNonA,hNonB,hNEA,hNEB,hxNe,hyNe⟩⟩

/-- The chosen genuine physical mark agrees with the same all-depth
model rotation as the entire normalized terminal conjugacy. -/
theorem actual_common_primitive_beta_comparison {d n:ℕ}(hd:2≤d)
    {a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b n}(D:SharedRelativeCharts S)(P:PhaseFamily D)
    (B:CommonPrimitiveBeta D)
    (hJA:IsHomeomorph D.Ca.J)(hJB:IsHomeomorph D.Cb.J)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>D.Ca.J z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>D.Cb.J z/z) (cobounded ℂ) (𝓝 β))
    {ω:ℂ}(hLabels:∀m w,w∈physicalFullPulledPhases S.base.left m D.x→P.Hb m w=ω*P.Ha m w)
    {M H:ℂ→ℂ}(hM:Continuous M)(hEq:∀z,D.Cb.J (H z)=M (D.Ca.J z))
    (hRay:∀w:ℂ,‖w‖=1→∀t>0,
      M (rayPt (fun p=>globalChi d hd p.1 p.2) D.Ca.a w t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) D.Cb.a (ω*w) t):
    H B.x=B.y:=by
  obtain ⟨v,w,hv,hw,hVW,hVLand,hWLand⟩:=actual_contact_model_phase_rotation hd ha hb D P hJA hJB hα hβ hInf hInG
    hLabels B.hx B.hy B.hxP.periodic.2 B.hyP.periodic.2 B.hxNe B.hyNe (norm_phaseAngle B.A) B.hAP B.hA B.hB
  have hL:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) D.Cb.a w)
      (𝓝[>]0) (𝓝 (M (D.Ca.J B.x))):=by
    refine (hM.continuousAt.tendsto.comp hVLand).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hVW]
    exact hRay _ hv t ht 
  exact hJB.injective ((hEq B.x).trans (tendsto_nhds_unique hL hWLand))

end GeneralMultibrot.ActualAKLSPrimitiveBetaPair
