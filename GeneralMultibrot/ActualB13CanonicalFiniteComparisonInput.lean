/- Nonuniform finite ORIGINAL comparison data at one horizon.
There is one actual F for all original ranks, all rotated seeds,
the fixed true E family, and the registered root arm. No
uniform K, local metric matching, or Side.Cmp is a field. -/
module
public import GeneralMultibrot.ActualB13ActualCmpFromCanonicalFiniteDictionary
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.ActualB14PieceQc GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualNormalizedFilledEnd

structure ActualCanonicalFiniteComparisonInput
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    (l J:ℕ)(δ ARoot:ℝ) where
  N:ℕ
  F:ℂ≃ₜℂ
  hF:ActualSideQC F
  hM:∀n≤l*J,Ta.p (n+1)≤N
  hMark:∀k<N,F (actualSideMark d a k)=actualSideMark d b k
  hExt:∀t≥δ,∀θ:ℝ,F (directPhysicalStrip hd a (t,θ))=directPhysicalStrip hd b (t,θ)
  hRoot:∀i<Ta.p 0,Lnd (finitePostcritical d b N)ᶜ
      (F∘highPhysicalArm hd a ((criticalIter d a)^[i] (Ta.cell 1).y) δ 0 ((d:ℝ)^i*ARoot))
      (highPhysicalArm hd b ((criticalIter d b)^[i] (Tb.cell 1).y) δ 0 ((d:ℝ)^i*ARoot))
  ι:Type
  X:ι→ℂ
  Y:ι→ℂ
  Θ:ι→ℝ
  hArm:∀u:ι,∀θ:ℝ,phaseAngle θ=phaseAngle (Θ u)→
      Lnd (finitePostcritical d b N)ᶜ (F∘highPhysicalArm hd a (X u) δ 0 θ)
        (highPhysicalArm hd b (Y u) δ 0 θ)
  hRank:∀n≤l*J,∀e<Ta.p (n+1),
      ∃z:ℤ,(Tb.cell (n+1)).A=(Ta.cell (n+1)).A+z∧
        (Tb.cell (n+1)).B=(Ta.cell (n+1)).B+z∧
        (∀q,(TB n).census.Uall q=(TA n).census.Uall q+z∧
          (TB n).census.Vall q=(TA n).census.Vall q+z)∧
        ∃L R:Fin d→ι,
        (∀q,X (L q)=(criticalIter d a)^[e] ((TA n).census.v q)∧
          Y (L q)=(criticalIter d b)^[e] ((TB n).census.v q)∧
          phaseAngle ((d:ℝ)^e*(TA n).census.Uall q)=phaseAngle (Θ (L q)))∧
        (∀q,X (R q)=(criticalIter d a)^[e] ((TA n).census.w q)∧
          Y (R q)=(criticalIter d b)^[e] ((TB n).census.w q)∧
          phaseAngle ((d:ℝ)^e*(TA n).census.Vall q)=phaseAngle (Θ (R q)))
  hSeed:∀n<l*J,∀e<Ta.p (n+2),∃u:ι,
      X u=(criticalIter d a)^[e] (Ta.cell (n+2)).y∧
      Y u=(criticalIter d b)^[e] (Tb.cell (n+2)).y∧
      phaseAngle ((d:ℝ)^e*Sa.seedAngle n)=phaseAngle (Θ u)
  hDeepSeed:∀e<Ta.p (l*J+1),∃u:ι,
      X u=(criticalIter d a)^[e] (Ta.cell (l*J+2)).y∧
      Y u=(criticalIter d b)^[e] (Tb.cell (l*J+2)).y∧
      phaseAngle ((d:ℝ)^e*Sa.seedAngle (l*J))=phaseAngle (Θ u)
  hE:∀n≤l*J,∀k<Ta.p (n+1),
      Lnd (finitePostcritical d b (Ta.p (n+1)))ᶜ
        (F∘actualStableTrueE Sa δ Sa.seedAngle n k) (actualStableTrueE Sb δ Sa.seedAngle n k)

/-- Coarse sampling does not select a new original dictionary.
Its only horizon parameter is the product l*J. -/
def ActualCanonicalFiniteComparisonInput.reblock
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
    {Sa:StableRankTerminalFamily Va}{Sb:StableRankTerminalFamily Vb}
    {TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n)}
    {TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n)}
    {l J l' J':ℕ}{δ ARoot:ℝ}
    (D:ActualCanonicalFiniteComparisonInput Sa Sb TA TB l J δ ARoot)(e:l*J=l'*J'):
    ActualCanonicalFiniteComparisonInput Sa Sb TA TB l' J' δ ARoot:={
      N:=D.N
      F:=D.F
      hF:=D.hF
      hM:=by simpa only[←e] using D.hM
      hMark:=D.hMark
      hExt:=D.hExt
      hRoot:=D.hRoot
      ι:=D.ι
      X:=D.X
      Y:=D.Y
      Θ:=D.Θ
      hArm:=D.hArm
      hRank:=by simpa only[←e] using D.hRank
      hSeed:=by simpa only[←e] using D.hSeed
      hDeepSeed:=by rw [←e]; exact D.hDeepSeed
      hE:=by simpa only[←e] using D.hE
    }

end GeneralMultibrot.ActualNormalizedFilledEnd
