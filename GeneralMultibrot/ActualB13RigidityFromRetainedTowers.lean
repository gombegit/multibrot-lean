/- Rigidity from the actual retained shifted model towers.
This theorem builds both Side records and their metric paths
from real B9/B10 geometry, and obtains the same nonuniform F
at each horizon from the exact original dictionary. Coarse
stride is chosen once, without changing those dictionaries.
The only remaining inputs are actual tower/width/retained-rank
geometry and the genuine finite original comparisons. -/
module
public import GeneralMultibrot.ActualB13PairedPhysicalPacketsFromRetained
public import GeneralMultibrot.ActualB13PairedSideFromPhysicalPackets
public import GeneralMultibrot.ActualB13FixedPatchCutoffRaise
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB14PieceQc
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 15000000

theorem actual_general_B14_rigidity_from_retained_towers
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    (haB:a∈frontier (multibrotSet d))
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (hp:∀n,Ta.p n=Tb.p n)(hq:∀n,Ta.q n=Tb.q n)
    (hPhase:∀n,phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n))
    (v:∀n,ℕ→Fin (Ta.q (n+1)))
    (RA:∀n κ,CommonAngleNativeRankStage XA EmaxA KshiftA n (rotatedCommonSeed Ta Sa.seedAngle n (v n κ)))
    (RB:∀n κ,CommonAngleNativeRankStage XB EmaxB KshiftB n
      (rotatedCommonSeed Tb Sb.seedAngle n (Fin.cast (hq (n+1)) (v n κ))))
    (hKA:0≤KshiftA)(hKB:0≤KshiftB)
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    {δmA δmB R₀A R₀B γA γB:ℝ}
    (MA:Metrics Ta δmA R₀A γA)(MB:Metrics Tb δmB R₀B γB)
    (hBA:0<Ba)(hBB:0<Bb)(hδA:0<δmA)(hδB:0<δmB)(hRA:1<R₀A)(hRB:1<R₀B)(hγA:0<γA)(hγB:0<γB)
    (hm:0<m)(hH:0<H)(hC:0≤C)(hCx:0≤Cx)
    {Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    {ARoot:ℝ}(hRa:ARoot∈landingAngles d hd a (Ta.cell 1).y)
    (hRb:ARoot∈landingAngles d hd b (Tb.cell 1).y)
    {Rcap δ:ℝ}(hCap:1<Rcap)(hCapA:Rcap≤R₀A)(hCapB:Rcap≤R₀B)(hδ:0<δ)
    (hSibA:Pairwise (Disjoint on fun i:Fin (Ta.p 0)=>roundInside (Ta.K 0 i) (Ta.θ 0 i) Rcap))
    (hSibB:Pairwise (Disjoint on fun i:Fin (Tb.p 0)=>roundInside (Tb.K 0 i) (Tb.θ 0 i) Rcap))
    (hGreenA:∀i:Fin (Ta.p 0),∀z∈roundInside (Ta.K 0 i) (Ta.θ 0 i) Rcap,greenPotential d a z<δ)
    (hGreenB:∀i:Fin (Tb.p 0),∀z∈roundInside (Tb.K 0 i) (Tb.θ 0 i) Rcap,greenPotential d b z<δ)
    (D:∀n:ℕ,Nonempty (ActualCanonicalFiniteComparisonInput Sa Sb TA TB 1 n δ ARoot)):a=b:=by
  obtain ⟨l,r,Λ,ya,ye,r₀,Rχ,c₁,hr,hΛ,hRχ,hya,hyae,hYa,hYe,h0a,h0e,⟨DA⟩,⟨DB⟩⟩:=
    actual_paired_physical_packets_from_retained Sa Sb RA RB hKA hKB TA TB hPhase MA MB hBA hBB
      hδA hδB hRA hRB hγA hγB hm hH hC hCx hLs0 hLs hRa hRb hCap hCapA hCapB hδ hSibA hSibB hGreenA hGreenB
  have hDict(J:ℕ):Nonempty (ActualCanonicalFiniteComparisonInput Sa Sb TA TB l J δ ARoot):=by
    obtain ⟨Q⟩:=D (l*J)
    exact ⟨Q.reblock (Nat.one_mul _)⟩
  exact actual_general_B14_rigidity_from_actual_physical_packets haB Sa Sb hp hq hPhase v RA RB hKA hKB TA TB
    DA DB hr hΛ hRχ hya hyae hYa hYe h0a h0e hDict

/-- One fixed rank patch control is enlarged BEFORE every physical
choice and every finite comparison. The input dictionaries are
required only as genuine finite original comparisons produced
for that control; no uniform coefficient bound occurs. -/
theorem actual_general_B14_rigidity_from_retained_with_fixed_patch
    {d:ℕ}{hd:2≤d}{a b aOrig bOrig:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    (haB:a∈frontier (multibrotSet d))
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (hp:∀n,Ta.p n=Tb.p n)(hq:∀n,Ta.q n=Tb.q n)
    (hPhase:∀n,phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n))
    (v:∀n,ℕ→Fin (Ta.q (n+1)))
    (RA:∀n κ,CommonAngleNativeRankStage XA EmaxA KshiftA n (rotatedCommonSeed Ta Sa.seedAngle n (v n κ)))
    (RB:∀n κ,CommonAngleNativeRankStage XB EmaxB KshiftB n
      (rotatedCommonSeed Tb Sb.seedAngle n (Fin.cast (hq (n+1)) (v n κ))))
    (hKA:0≤KshiftA)(hKB:0≤KshiftB)
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    {δmA δmB R₀A R₀B γA γB:ℝ}
    (MA:Metrics Ta δmA R₀A γA)(MB:Metrics Tb δmB R₀B γB)
    (hBA:0<Ba)(hBB:0<Bb)(hδA:0<δmA)(hδB:0<δmB)(hRA:1<R₀A)(hRB:1<R₀B)(hγA:0<γA)(hγB:0<γB)
    (hm:0<m)(hH:0<H)(hC:0≤C)(hCx:0≤Cx)
    {Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    {ARoot:ℝ}(hRa:ARoot∈landingAngles d hd a (Ta.cell 1).y)
    (hRb:ARoot∈landingAngles d hd b (Tb.cell 1).y)
    {Ja Jb:ℂ≃ₜℂ}{Ccap:ℝ}(Control:FixedRankPatchControl hd aOrig bOrig a b Ja Jb Ccap)
    (D:∀Q:FixedRankPatchControl hd aOrig bOrig a b Ja Jb Ccap,
      Control.δ≤Q.δ→Q.W=Control.W→Q.R=Control.R→Q.H₀=Control.H₀→
        Q.twistLow=Control.twistLow→Q.twistHigh=Control.twistHigh→
      ∀n:ℕ,Nonempty (ActualCanonicalFiniteComparisonInput Sa Sb TA TB 1 n Q.δ ARoot)):a=b:=by
  obtain ⟨Rcap,Hmin,hCap,hCapA,hCapB,hHmin,hMin,hSibA,hSibB,hGreenA,hGreenB⟩:=
    actual_paired_high_cutoff_before_calibrated_charts Ta Tb MA MB ha hb hBA hBB hδA.le hδB.le
      hRA hRB hLs0 hLs Control.δ
  obtain ⟨Patch,hOld,hRaised,hW,hR,hH₀,hLow,hHigh⟩:=actual_fixed_rank_patch_control_enlarge_cutoff hd ha.1 Control Hmin
  exact actual_general_B14_rigidity_from_retained_towers haB Sa Sb hp hq hPhase v RA RB hKA hKB TA TB
    MA MB hBA hBB hδA hδB hRA hRB hγA hγB hm hH hC hCx hLs0 hLs hRa hRb hCap hCapA hCapB Patch.hδ
    hSibA hSibB (fun i z hz=>(hGreenA 0 i z hz).trans_le hRaised)
    (fun i z hz=>(hGreenB 0 i z hz).trans_le hRaised)
    (D Patch hOld hW hR hH₀ hLow hHigh)

end GeneralMultibrot.ActualNormalizedFilledEnd
