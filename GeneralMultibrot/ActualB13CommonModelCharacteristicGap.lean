/- True characteristic pair equality of two already corresponding
complete model divider orbits. No normalized parameter fiber is
assumed. Transport the second shortest pair as actual rays on the
FIRST orbit. Its length equals the first actual minimum. If its
sector missed the actual critical value, its true c-free inverse
ancestor would be strictly shorter, a contradiction. The two
critical sectors then give the same unwrapped gap up to one
integer by actual physical containment. -/
module
public import GeneralMultibrot.ActualCriticalGapAncestor
public import GeneralMultibrot.ActualSatelliteCopyStage
public import GeneralMultibrot.ActualB13PairedModelOrbitPortrait
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCriticalGapAncestor GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_common_model_characteristic_gap {d p q:ℕ}{hd:2≤d}{E:ExteriorData d}{a b:ℂ}
    (hE:∀c,E.chart c=parameterPhi d hd c)(Sa:Stage hd E a p q)(Sb:Stage hd E b p q)
    (hPortrait:∀i:ℕ,landingAngles d hd a (orbitPoint d a Sa.x i)=landingAngles d hd b (orbitPoint d b Sb.x i)):
    ∃k:ℤ,Sb.A=Sa.A+k∧Sb.B=Sa.B+k:=by
  have hPortrait0:landingAngles d hd a Sa.x=landingAngles d hd b Sb.x:=by
    simpa only[orbitPoint,Function.iterate_zero,id_eq] using hPortrait 0
  have hA:Sb.A∈landingAngles d hd a Sa.x:=hPortrait0.symm ▸ Sb.aLeft
  have hB:Sb.B∈landingAngles d hd a Sa.x:=hPortrait0.symm ▸ Sb.aRight
  have hLen:Sa.B-Sa.A=Sb.B-Sb.A:=by
    apply le_antisymm
    · simpa using Sa.shortest 0 Sb.A Sb.B (by simpa[orbitPoint] using hA) (by simpa[orbitPoint] using hB) Sb.AB Sb.B1
    · have hA':Sa.A∈landingAngles d hd b Sb.x:=hPortrait0 ▸ Sa.aLeft
      have hB':Sa.B∈landingAngles d hd b Sb.x:=hPortrait0 ▸ Sa.aRight
      simpa using Sb.shortest 0 Sa.A Sa.B (by simpa[orbitPoint] using hA') (by simpa[orbitPoint] using hB') Sa.AB Sa.B1
  have hG:NextGap (landingAngles d hd a Sa.x) Sb.A Sb.B:=by
    refine ⟨hA,hB,Sb.AB,Sb.B1.le,?_⟩
    intro s hs hI
    have he:Sa.B-Sa.A≤s-Sb.A:=Sa.shortest 0 Sb.A s (by simpa[orbitPoint] using hA)
      (by simpa[orbitPoint] using hs) hI.1 (hI.2.trans Sb.B1)
    linarith[hI.2]
  have hG0:NextGap (landingAngles d hd a (orbitPoint d a Sa.x 0)) Sb.A Sb.B:=by simpa[orbitPoint] using hG
  have hMin(i:ℕ)(u v:ℝ)(hG:NextGap (landingAngles d hd a (orbitPoint d a Sa.x i)) u v)(hv:v<u+1):
      Sa.B-Sa.A≤v-u:=Sa.shortest i u v hG.1 hG.2.1 hG.2.2.1 hv
  have hμ:cycleMultiplier d a Sa.x p≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans Sa.xRep).ne')
  obtain ⟨j,k,C,D,hCD,hD1,hCrit,hWidth,_,_,hK⟩:=actual_critical_gap_ancestor hd Sa.aM Sa.xExact.periodic hμ
    (sub_pos.mpr Sa.AB) hMin hG0 Sb.B1
  have hbCrit:a∈gapSector hd a Sa.x Sb.A Sb.B:=by
    by_contra! hNo
    have hk0:0<k:=hK (by simpa[orbitPoint] using hNo)
    have hPow:1<(d:ℝ)^k:=one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hk0.ne'
    have hBound:=hMin j C D hCD hD1
    have hPos:0<D-C:=sub_pos.mpr hCD.2.2.1
    nlinarith[mul_pos (sub_pos.mpr hPow) hPos,hLen]
  obtain ⟨x,hx,hxR,hxA,hxB,_,haCrit,hEx,hAvoid⟩:=Sa.mark hE Sa.aM Sa.aWake
  have he:x=Sa.x:=tendsto_nhds_unique hxA Sa.aLeft
  subst x
  obtain ⟨l,hL,hR⟩:=actual_critical_gap_angle_contains hd Sa.aM Sa.AB Sa.B1 Sb.AB Sb.B1
    Sa.aLeft Sa.aRight hA hB haCrit hbCrit
    (hAvoid 0 Sb.A (by simpa[orbitPoint] using hA)) (hAvoid 0 Sb.B (by simpa[orbitPoint] using hB))
    (fun k=>hEx 0 _ (by simpa[orbitPoint] using landingAngles_add_int hA k))
    (fun k=>hEx 0 _ (by simpa[orbitPoint] using landingAngles_add_int hB k))
  refine ⟨-l,?_,?_⟩ <;> push_cast <;> linarith

end GeneralMultibrot.ActualNormalizedFilledEnd
