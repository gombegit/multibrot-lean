/- Actual complete original-to-relative-model ray dictionary for
one genuine deeper satellite stage in a fixed old n-return chart.
Both q-portraits are derived from the true source pair and verified
hybrid phase theorem. All selected regular fine preimage ray
marks are then exhausted by their actual physical cardinality.
No model porosity or MLC is assumed. -/
module
public import GeneralMultibrot.ActualALRelativeFlowerPairMaterial
public import GeneralMultibrot.ActualALFixedRegularMarkMatch
public import GeneralMultibrot.ActualGRModelPhaseTransport
public import GeneralMultibrot.ActualSatelliteAllPhaseCard
@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualGRModelPhaseTransport GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualALRelativeFlowerPairMaterial GeneralMultibrot.ActualALFixedRegularMarkMatch
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualSatelliteAllPhaseCard
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualFineLocalRayCount
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualPositivePhaseAttachment GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualFiniteLandingPortrait GeneralMultibrot.ActualALRelativeFlowerFull
noncomputable section
namespace GeneralMultibrot.ActualALRelativeStageMarkMatch
set_option maxHeartbeats 2600000

theorem actual_relative_stage_mark_match {d n p q:ℕ}(hd:2≤d)(hn:0<n)(hp:0<p)(hq:2≤q)
    {c a y b₀:ℂ}(hc:c∈RepellingInfinite d)(ha:a∈RepellingInfinite d)
    (P:MarkedReturnData d n c)(Old:MarkedReturnData d (n*p) c)(Child:MarkedReturnData d ((n*p)*q) c)
    (hOld:littleFill Old.L⊆littleFill P.L)(hChild:littleFill Child.L⊆littleFill Old.L)
    (hy:ExactPeriodicPoint d c y (n*p))(hyK:y∈criticalIter d c '' littleFill Child.L)
    {α β:ℝ}(hα:α∈landingAngles d hd c y)(hβ:β∈landingAngles d hd c y)
    (hNe:phaseAngle α≠phaseAngle β)
    (hPer:(phaseAngle α)^(d^((n*p)*q))=phaseAngle α)
    (hMin:∀k:ℕ,0<k→(phaseAngle α)^(d^k)=phaseAngle α→(n*p)*q≤k)
    (hb₀:b₀=(criticalIter d c)^[n*p-1] y)(hb₀K:b₀∈littleFill Child.L)
    (J:ℂ≃ₜℂ)
    (hConj:∀z∈P.L.U,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill P.L=filledJuliaSet d a)(hPG:littleFill P.L⊆filledJuliaSet d c)
    (i:ℕ)(r:Fin (n*p))(hr: (criticalIter d c)^[n*i] b₀=(criticalIter d c)^[r.val] y)
    (s:ℕ)(z₀:ℂ):
    let K:=actualFlower Child.L r
    let b:=(criticalIter d c)^[r.val] y
    let I₀:=connectedComponentIn (((criticalIter d c)^[n*s])⁻¹'K) z₀
    let M:={z∈I₀|((criticalIter d c)^[n*s]) z=b}
    I₀⊆littleFill P.L→TrueGlobalMarkMatch hd c a J M (J '' M):=by
  intro K b I₀ M hI
  let f:=criticalIter d c
  let g:=criticalIter d a
  have hNP:0<n*p:=Nat.mul_pos hn hp
  have hN:0<n*p*q:=Nat.mul_pos hNP (by omega)
  have hμ:cycleMultiplier d c y (n*p)≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ hy.periodic)).ne')
  let α₀:ℝ:=(d:ℝ)^(n*p-1)*α
  let β₀:ℝ:=(d:ℝ)^(n*p-1)*β
  have hbPer:ExactPeriodicPoint d c b₀ (n*p):=by rw[hb₀];exact exact_periodic_shift hy _
  have hα₀:α₀∈landingAngles d hd c b₀:=by rw[hb₀];exact actual_shifted_angle_lands hd hc.1 hα
  have hβ₀:β₀∈landingAngles d hd c b₀:=by rw[hb₀];exact actual_shifted_angle_lands hd hc.1 hβ
  have hNe₀:phaseAngle α₀≠phaseAngle β₀:=by
    intro he
    apply hNe
    apply landing_power_injective hd (globalChart d hd) hc.1
      (periodic_orbit_nonzero_multiplier hd hy.periodic hμ (n*p-1)) (norm_phaseAngle α) (norm_phaseAngle β) hα hβ
    simpa only [α₀,β₀,←Nat.cast_pow,phaseAngle_pow] using he
  have hα₀Land:α₀∈landingAngles d hd c (orbitPoint d c y (n*p-1)):=by change α₀∈landingAngles d hd c ((criticalIter d c)^[n*p-1] y); rw[←hb₀];exact hα₀
  obtain ⟨hP₀,hM₀⟩:=actual_orbit_angle_exact_period hd hc.1 hy hμ hN hα hPer hMin (n*p-1) hα₀Land
  obtain ⟨hbModel,A,B,hA,hB,hAB,hAP,hAM⟩:=actual_relative_satellite_phase_pair hd hn hp hq hc ha.1 P Old Child
    hOld hChild hb₀K hbPer hα₀ hβ₀ hNe₀ hP₀ hM₀ J hConj hImg
  have hb₀P:b₀∈littleFill P.L:=(hChild.trans hOld) hb₀K
  have hIter:∀j:ℕ,g^[j] (J b₀)=J (f^[n*j] b₀):=by
    let F:=f^[n]
    have hInv:MapsTo F (littleFill P.L) (littleFill P.L):=fun _ hz=>littleFill_return_invariant P.L hz
    have hEq:∀j:ℕ,g^[j] (J b₀)=J (F^[j] b₀):=by
      intro j
      induction j with
      | zero=>rfl
      | succ j ih=>rw[iterate_succ_apply',iterate_succ_apply',ih,hConj _ (littleFill_subset_U P.L ((hInv.iterate j) hb₀P))]
    intro j;rw[hEq,←iterate_mul]
  have hj:J b=g^[i] (J b₀):=by rw[hIter,hr]
  have hbExact:ExactPeriodicPoint d c b (n*p):=exact_periodic_shift hy r.val
  have hbExact':ExactPeriodicPoint d a (J b) p:=by rw[hj];exact exact_periodic_shift hbModel i
  have hQ0:(phases d hd c b).ncard=q:=by
    rw[←Nat.card_coe_set_eq]
    exact actual_satellite_orbit_phase_count hd hq hc.1 hy (hc.2.1 _ _ hy.periodic) hα hβ hNe hPer hMin r.val
  have hQ1:(phases d hd a (J b)).ncard=q:=by
    rw[hj,←Nat.card_coe_set_eq]
    exact actual_satellite_orbit_phase_count hd hq ha.1 hbModel (ha.2.1 _ _ hbModel.periodic) hA hB hAB hAP hAM i
  let αr:ℝ:=(d:ℝ)^r.val*α
  have hαr:αr∈landingAngles d hd c b:=actual_shifted_angle_lands hd hc.1 hα
  have hαrPer:(phaseAngle αr)^(d^((n*p)*q))=phaseAngle αr:=
    (actual_orbit_angle_exact_period hd hc.1 hy hμ hN hα hPer hMin r.val hαr).1
  have hAll:∀u∈phases d hd c b,u^(d^(n*(p*q)))=u:=by
    intro u hu
    have h:=periodic_anchor_forces_every_landing_phase hd hc.1 hbExact
      (norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ hbExact.periodic)).ne')) hN
      (norm_phaseAngle αr) hu.1 hαr hu.2 hαrPer
    simpa only [Nat.mul_assoc] using h
  let G₀:ReturnGeom Old.L:=⟨Old.component,Old.connected,Old.bounded,Old.full,Old.skip,Old.zero⟩
  let G₁:ReturnGeom Child.L:=⟨Child.component,Child.connected,Child.bounded,Child.full,Child.skip,Child.zero⟩
  have hKgeo:=actual_relative_flower_full hd hq hc hy Old.L Child.L G₀ G₁ hChild hyK hα hPer hMin r
  obtain ⟨hbK,hPair⟩:=actual_relative_flower_every_pair_material hd hq hc hy Old.L Child.L G₀ G₁ hChild hyK hα hPer hMin r
  have hKF:K⊆filledJuliaSet d c:=by
    intro z hz
    have hChildG:littleFill Child.L⊆filledJuliaSet d c:=fun w hw=>hPG (hOld (hChild hw))
    have hf:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=fun _ hz=>by rwa[←preimage_filledJuliaSet hd c] at hz
    obtain ⟨j,w,hw,rfl⟩:=mem_iUnion.1 hz
    exact (hf.iterate _) (hChildG hw)
  exact actual_fixed_regular_mark_match hd hn (Nat.mul_pos hp (by omega)) hc ha P.L P.L.Uopen (littleFill_subset_U P.L)
    subset_rfl hConj hImg hPG hbExact hbExact' (hQ0.trans hQ1.symm) hAll hKgeo.1 hKgeo.2.1 hKF hbK hPair z₀ hI

end GeneralMultibrot.ActualALRelativeStageMarkMatch
