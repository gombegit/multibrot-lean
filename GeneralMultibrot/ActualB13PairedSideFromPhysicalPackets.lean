/- Two actual sides are independently constructed from their
retained physical/native geometry. Their literal periods agree
and their size and lift bounds are enlarged to common maxima.
The SAME finite ORIGINAL comparison F is used at every horizon,
then B14 constructs the uniform metric comparison and rigidity.
No uniform quasiconformal bound is an input. -/
module
public import GeneralMultibrot.ActualB13RetainedPhysicalSideInputs
public import GeneralMultibrot.ActualB13CanonicalFiniteComparisonInput
public import GeneralMultibrot.ActualB14GeneralRigidityFromSide
public import GeneralMultibrot.ActualB13PairedHeightStrideSynchronization
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualNormalizedFilledEnd GeneralMultibrot.ActualB14PieceQc
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 12000000

def actualSideCastPeriod
    {d:ℕ}{hd:2≤d}{c:ℂ}{p q:ℕ→ℕ}{l:ℕ}{r Λ R C δ:ℝ}
    (S:ActualGeneralSide hd c p l r Λ R C δ)(e:p=q):
    ActualGeneralSide hd c q l r Λ R C δ:=e ▸ S

theorem actual_side_cast_period_fields
    {d:ℕ}{hd:2≤d}{c:ℂ}{p q:ℕ→ℕ}{l:ℕ}{r Λ R C δ:ℝ}
    (S:ActualGeneralSide hd c p l r Λ R C δ)(e:p=q):
    (actualSideCastPeriod S e).E=S.E∧(actualSideCastPeriod S e).Eaux=S.Eaux∧
      (actualSideCastPeriod S e).ω=S.ω∧
      (ActualSharedTau (actualSideCastPeriod S e)↔ActualSharedTau S)∧
      (ActualRootSharedLow (actualSideCastPeriod S e)↔ActualRootSharedLow S):=by
  cases e
  exact ⟨rfl,rfl,rfl,Iff.rfl,Iff.rfl⟩

theorem actual_paired_side_from_actual_physical_packets
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}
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
    {l:ℕ}{r Λ δ ya ye r₀ Rχ c₁ ARoot:ℝ}
    (DA:ActualRetainedPhysicalSideInput RA hKA Sa TA l r Λ δ ya ye r₀ Rχ c₁ ARoot Sa.seedAngle)
    (DB:ActualRetainedPhysicalSideInput RB hKB Sb TB l r Λ δ ya ye r₀ Rχ c₁ ARoot Sa.seedAngle)
    (hr:1<r)(hΛ:r≤Λ)(hR:0<Rχ)
    (hya:0<ya)(hyae:ya≤ye)
    (hYa:heightRadius ya=Rχ/Λ)(hYe:heightRadius ye=Rχ)
    (h0a:r₀≤heightRadius ya)(h0e:r₀≤heightRadius ye)
    (D:∀J:ℕ,Nonempty (ActualCanonicalFiniteComparisonInput Sa Sb TA TB l J δ ARoot)):
    ∃(U:ActualGeneralSide hd a Ta.p l r Λ (max DA.Rsize DB.Rsize) (max DA.Csize DB.Csize) δ)
      (Z:ActualGeneralSide hd b Ta.p l r Λ (max DA.Rsize DB.Rsize) (max DA.Csize DB.Csize) δ),
        ActualGeneralCmp U Z∧ActualSharedTau U∧ActualSharedTau Z:=by
  classical
  obtain ⟨ΩA,U₀,hMA,hEA,hAuxA,hωA,hShareA,hRootA⟩:=
    DA.construct hr hΛ hR hya hyae hYa hYe h0a h0e
  obtain ⟨ΩB,Z₀,hMB,hEB,hAuxB,hωB,hShareB,hRootB⟩:=
    DB.construct hr hΛ hR hya hyae hYa hYe h0a h0e
  have e:Tb.p=Ta.p:=funext (fun n=>(hp n).symm)
  let Z₁:=actualSideCastPeriod Z₀ e
  obtain ⟨hZE,hZaux,hZω,hZS,hZR⟩:=actual_side_cast_period_fields Z₀ e
  let U:=actualGeneralSideEnlargeBounds U₀ DA.hRsize (le_max_left DA.Rsize DB.Rsize)
    (le_max_left DA.Csize DB.Csize)
  let Z:=actualGeneralSideEnlargeBounds Z₁ DB.hRsize (le_max_right DA.Rsize DB.Rsize)
    (le_max_right DA.Csize DB.Csize)
  have hSUA:ActualSharedTau U:=hShareA
  have hSUB:ActualSharedTau Z:=hZS.2 hShareB
  have hRUA:ActualRootSharedLow U:=hRootA
  have hRUB:ActualRootSharedLow Z:=hZR.2 hRootB
  have hUE:∀j k,U.E j k=actualStableTrueE Sa δ Sa.seedAngle (l*j) k:=by
    intro j k
    change U₀.E j k=_
    rw[hEA]
  have hZE':∀j k,Z.E j k=actualStableTrueE Sb δ Sa.seedAngle (l*j) k:=by
    intro j k
    change Z₁.E j k=_
    rw[show Z₁.E=Z₀.E from hZE,hEB]
  have hUAux:∀j k,U.Eaux j k=actualLiteralAllAccessEaux (δ:=δ) Sa RA TA (actualLiteralRootInit Ta δ ARoot) (l*j) k:=by
    intro j k
    change U₀.Eaux j k=_
    rw[hAuxA]
  have hZAux:∀j k,Z.Eaux j k=actualLiteralAllAccessEaux (δ:=δ) Sb RB TB (actualLiteralRootInit Tb δ ARoot) (l*j) k:=by
    intro j k
    change Z₁.Eaux j k=_
    rw[show Z₁.Eaux=Z₀.Eaux from hZaux,hAuxB]
  have hCmp:ActualGeneralCmp U Z:=by
    intro J
    obtain ⟨G⟩:=D J
    have H:=actual_cmp_from_canonical_finite_dictionary Sa Sb hp hq hPhase v RA RB TA TB DA.BC
      U Z hr hΛ hSUA hSUB hRUA hRUB DA.hRoot DB.hRoot hUE hZE' hUAux hZAux G.F G.hF G.hM
      G.hMark G.hExt G.hRoot G.X G.Y G.Θ G.hArm G.hRank G.hSeed G.hDeepSeed G.hE
    exact ⟨G.F,G.hF,G.hExt,H.1,H.2⟩
  exact ⟨U,Z,hCmp,hSUA,hSUB⟩

theorem actual_general_B14_rigidity_from_actual_physical_packets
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
    {l:ℕ}{r Λ δ ya ye r₀ Rχ c₁ ARoot:ℝ}
    (DA:ActualRetainedPhysicalSideInput RA hKA Sa TA l r Λ δ ya ye r₀ Rχ c₁ ARoot Sa.seedAngle)
    (DB:ActualRetainedPhysicalSideInput RB hKB Sb TB l r Λ δ ya ye r₀ Rχ c₁ ARoot Sa.seedAngle)
    (hr:1<r)(hΛ:r≤Λ)(hR:0<Rχ)
    (hya:0<ya)(hyae:ya≤ye)
    (hYa:heightRadius ya=Rχ/Λ)(hYe:heightRadius ye=Rχ)
    (h0a:r₀≤heightRadius ya)(h0e:r₀≤heightRadius ye)
    (D:∀J:ℕ,Nonempty (ActualCanonicalFiniteComparisonInput Sa Sb TA TB l J δ ARoot)):a=b:=by
  obtain ⟨U,Z,hCmp,hSA,hSB⟩:=actual_paired_side_from_actual_physical_packets Sa Sb hp hq hPhase v RA RB hKA hKB TA TB
    DA DB hr hΛ hR hya hyae hYa hYe h0a h0e D
  exact actual_general_B14_rigidity_from_actual_side ha hb haB DA.BC U Z hr hΛ
    (DA.hRsize.trans_le (le_max_left _ _)) (DA.hCsize.trans (le_max_left _ _)) hCmp hSA hSB

end GeneralMultibrot.ActualNormalizedFilledEnd
