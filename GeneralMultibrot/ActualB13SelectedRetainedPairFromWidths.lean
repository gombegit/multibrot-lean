/- Select the actual retained two-tower data from bounded
central widths and a genuine common model seed. The selected
arrays/axes/ranks are then passed unchanged to the original
finite dictionary construction. This avoids quantifying over
arbitrary unrelated geometric/census selections. -/
module
public import GeneralMultibrot.ActualB13PairedRetainedAxisEnvelopes
public import GeneralMultibrot.ActualB13StableTerminalCommonSeed
public import GeneralMultibrot.ActualB13RigidityFromRetainedTowers
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 7500000

structure ActualSelectedRetainedPair
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd a bound Ba)(Tb:Tower hd b bound Bb)(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hp:∀n,Ta.p n=Tb.p n)(hq:∀n,Ta.q n=Tb.q n)(A:ℕ→ℝ) where
  δmA:ℝ
  R₀A:ℝ
  γA:ℝ
  δmB:ℝ
  R₀B:ℝ
  γB:ℝ
  hδA:0<δmA
  hRA:1<R₀A
  hγA:0<γA
  hδB:0<δmB
  hRB:1<R₀B
  hγB:0<γB
  MA:Metrics Ta δmA R₀A γA
  MB:Metrics Tb δmB R₀B γB
  Hphys:ℝ
  m:ℝ
  H:ℝ
  C:ℝ
  Hlink:ℝ
  C':ℝ
  Cx:ℝ
  hHphys:0<Hphys
  hm:0<m
  hH:0<H
  hC:0<C
  hHlink:0<Hlink
  hC':0<C'
  hCx:0≤Cx
  Va:RetainedB8Tower Ta ha Hphys m H C
  Vb:RetainedB8Tower Tb hb Hphys m H C
  XA:RetainedB8Cross Va Hlink C' Cx
  XB:RetainedB8Cross Vb Hlink C' Cx
  Sa:StableRankTerminalFamily Va
  Sb:StableRankTerminalFamily Vb
  hSa:Sa.seedAngle=A
  hSb:Sb.seedAngle=A
  EmaxA:ℝ
  KshiftA:ℝ
  EmaxB:ℝ
  KshiftB:ℝ
  hEA:0≤EmaxA
  hKA:0≤KshiftA
  hEB:0≤EmaxB
  hKB:0≤KshiftB
  v:∀n,ℕ→Fin (Ta.q (n+1))
  hv:∀n κ,κ<Ta.p (n+2)→(v n κ).val=κ/Ta.p (n+1)
  RA:∀n κ,CommonAngleNativeRankStage XA EmaxA KshiftA n (rotatedCommonSeed Ta Sa.seedAngle n (v n κ))
  RB:∀n κ,CommonAngleNativeRankStage XB EmaxB KshiftB n
      (rotatedCommonSeed Tb Sb.seedAngle n (Fin.cast (hq (n+1)) (v n κ)))
  TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n)
  TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n)

theorem actual_select_retained_pair_from_widths
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    (Ta:Tower hd a bound Ba)(Tb:Tower hd b bound Bb)(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    (hp:∀n,Ta.p n=Tb.p n)(hq:∀n,Ta.q n=Tb.q n)
    (hBA:0<Ba)(hBB:0<Bb){Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    (A:ℕ→ℝ)(hA:∀n,A n∈landingAngles d hd a (Ta.cell (n+2)).y)
    (hB:∀n,A n∈landingAngles d hd b (Tb.cell (n+2)).y):
    Nonempty (ActualSelectedRetainedPair Ta Tb ha hb hp hq A):=by
  obtain ⟨δmA,R₀A,γA,δmB,R₀B,γB,hδA,hRA,hγA,hδB,hRB,hγB,⟨MA⟩,⟨MB⟩⟩:=
    actual_paired_metric_towers_from_widths Ta Tb ha hb hBA hBB hLs0 hLs
  obtain ⟨Hphys,m,H,C,Hlink,C',Cx,hHphys,hm,hH,hC,hHlink,hC',hCx,Va,Vb,⟨XA⟩,⟨XB⟩⟩:=
    actual_paired_retained_axis_envelopes Ta Tb ha hb hBA hBB hLs0 hLs
  obtain ⟨Sa,Sb,hSa,hSb,EA,KA,EB,KB,hEA,hKA,hEB,hKB,v,hv,⟨RA⟩,⟨RB⟩,⟨TA⟩,⟨TB⟩⟩:=
    actual_paired_stable_native_rank_families XA XB hm hH hC.le hCx hp hq A hA hB
  exact ⟨⟨δmA,R₀A,γA,δmB,R₀B,γB,hδA,hRA,hγA,hδB,hRB,hγB,MA,MB,
    Hphys,m,H,C,Hlink,C',Cx,hHphys,hm,hH,hC,hHlink,hC',hCx,Va,Vb,XA,XB,Sa,Sb,hSa,hSb,
    EA,KA,EB,KB,hEA,hKA,hEB,hKB,v,hv,RA,RB,TA,TB⟩⟩

theorem ActualSelectedRetainedPair.rigidity
    {d:ℕ}{hd:2≤d}{a b aOrig bOrig:ℂ}{bound:ℕ}{Ba Bb:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {hp:∀n,Ta.p n=Tb.p n}{hq:∀n,Ta.q n=Tb.q n}{A:ℕ→ℝ}
    (Q:ActualSelectedRetainedPair Ta Tb ha hb hp hq A)
    (haB:a∈frontier (multibrotSet d))
    (hBA:0<Ba)(hBB:0<Bb){Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    {ARoot:ℝ}(hRa:ARoot∈landingAngles d hd a (Ta.cell 1).y)
    (hRb:ARoot∈landingAngles d hd b (Tb.cell 1).y)
    {Ja Jb:ℂ≃ₜℂ}{Ccap:ℝ}(Control:FixedRankPatchControl hd aOrig bOrig a b Ja Jb Ccap)
    (D:∀P:FixedRankPatchControl hd aOrig bOrig a b Ja Jb Ccap,
      Control.δ≤P.δ→P.W=Control.W→P.R=Control.R→P.H₀=Control.H₀→
        P.twistLow=Control.twistLow→P.twistHigh=Control.twistHigh→
      ∀n:ℕ,Nonempty (ActualCanonicalFiniteComparisonInput Q.Sa Q.Sb Q.TA Q.TB 1 n P.δ ARoot)):a=b:=by
  have hPhase:∀n,phaseAngle (Q.Sa.seedAngle n)=phaseAngle (Q.Sb.seedAngle n):=by intro n;rw[Q.hSa,Q.hSb]
  exact actual_general_B14_rigidity_from_retained_with_fixed_patch haB Q.Sa Q.Sb hp hq hPhase Q.v Q.RA Q.RB
    Q.hKA Q.hKB Q.TA Q.TB Q.MA Q.MB hBA hBB Q.hδA Q.hδB Q.hRA Q.hRB Q.hγA Q.hγB
    Q.hm Q.hH Q.hC.le Q.hCx hLs0 hLs hRa hRb Control D

end GeneralMultibrot.ActualNormalizedFilledEnd
