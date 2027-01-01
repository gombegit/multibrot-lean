/- Actual joint measured invariant and H1 family. Every finite
class and every model/source reference is derived from the SAME
literal original complete measured survivors, the SAME marked
systems and the SAME one-step physical realizations. No input
`HP` or independently chosen model invariant family remains.
Source-only recovery pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALZeroTimeDistinctPrimary

@[expose] public section
open Set Filter Topology Complex Function unitInterval Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
noncomputable section
open GeneralMultibrot.ActualDynamicalBoettcher (parameterPhi)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2800000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)
    (B:ActualCoarseAtlas A M P Z)
    (U:RelativeFineTimeData A M 1)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (L:∀k,MarkedInitialLift (D.X k) (D.q k) (A.time.incAt 0 l (Nat.zero_le l)).G (A.time.A l).D)
    (R:∀t:Fin (l+1),AllTimePieceReturn A M l t.val)

/-- The invariant and all H1 references come from one literal datum.
The exact early rule is retained even at arbitrary t, so S3/S4 can
reuse the same F and same marked source path at both selected depths. -/
structure MeasuredActualH1Family where
  F:Finset (IntrinsicClass M.marked.B.S.P M.marked.B.S.h b)
  wide:∀x∈F,x∈ActualGlobalIntrinsicWide
    (paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
    (paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
  essential:∀x∈F,InnerEssentialClass (optionMarkNum Z.num) (optionMarkList Z.r) x
  real:∀x∈F,ActualALRealizes (P:=M.marked.B.S.P) (h:=M.marked.B.S.h) (Q:=U.S.P) (k:=U.S.h)
    (paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
    (paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
    (paddedLo (b:=d*b) (optionMarkNum C₁.num) (optionMarkList C₁.r))
    (paddedHi (b:=d*b) (optionMarkNum C₁.num) (optionMarkList C₁.r))
    (A.time.A 1) (A.time.A 0) (A.time.incAt 0 1 (by omega)) U.R
    ((A.time.A 1).H ''relativeCoarseUnion A M)
    ((A.time.A 1).H ''relativeTimeObstacle A M 1)
    ((A.time.A 1).H ''relativeTimeCusp A M P 1) x F
  early:∀t:Fin (l+1),t.val+(18*m*b^2+3*(towerPeriod 1 T'.relative (i+1)+1)*b^2)≤l→
    ∀ell:Fin m×ℝ,∀g:CompleteTimeGoodLeaf A M P Z B D L R ell,
    ∀st∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t.val)),
      let δ:=baseTimePiece A M (R t) g.γ g.γmem st
      actualTrivialOrHopRep (P:=M.marked.B.S.P) (h:=M.marked.B.S.h)
        (paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
        (paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)) δ∨
      ∃x∈F,actualIntrinsicPathRep
        (paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
        (paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)) x δ
  L₀:LagEmbeddedDisk A 0
  L₁:LagEmbeddedDisk A 1
  J:LagH1EndAtlas A M P U Z C₁ L₀ L₁
  W:LagH1ModelRegistry A M P U Z C₁ L₀ L₁ J
  Y:LagH1InvariantFamily A M P U Z C₁ L₀ L₁ J hp F
  C:LagChosenModelCutCells A M
  ref:∀Dsrc:SideDatum M.marked.B.S.P M.marked.B.S.h b,
    Sum.inl (Quotient.mk (actualSideSetoid M.marked.B.S.P M.marked.B.S.h b) Dsrc)∈F→
    Nonempty (LagH1SourceReference A M P U Z C₁ L₀ L₁ J C Dsrc)

/-- The actual literal all-time original-leaf theorem constructs one
finite chosen invariant F. Its true analytic wide reps,
physical common compression and exact normalized model H1 give every
member's actual star reference, with no further hypothesis. -/
theorem actual_AL_measured_H1_family
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)(hb:∀l,T.q l≤b)
    (hVb:IsBounded V)
    (hComplete:∀a':Arc M.marked.B.S.P M.marked.B.S.h,2<a'.wid→∃k,a'.Rel M.marked.B.S.S.pos (a k)):
    Nonempty (MeasuredActualH1Family A M P Z B U C₁ hp D L R):=by
  obtain ⟨F,hF,hR,hEarly⟩:=actual_AL_measured_physical_invariant A M P Z B U C₁ D L R hc hComplete
  have hWide:=fun x hx=>(hF x hx).1
  have hEss:=fun x hx=>(hF x hx).2
  obtain ⟨L₀⟩:=actual_AL_lag_embedded_disk A hVb 0
  obtain ⟨L₁⟩:=actual_AL_lag_embedded_disk A hVb 1
  obtain ⟨J⟩:=actual_AL_lag_H1_end_atlas A M P U Z C₁ L₀ L₁ hc
  obtain ⟨W⟩:=actual_AL_lag_H1_model_registry A M P U Z C₁ L₀ L₁ J hE hp
  obtain ⟨Y⟩:=actual_AL_lag_H1_invariant_model_family A M P U Z C₁ L₀ L₁ J W hp hc F hWide hEss hR
  obtain ⟨C,hRef⟩:=actual_AL_lag_H1_source_reference_provider A M P U Z C₁ L₀ L₁ J W hp Y hE hc hb hEss
  exact ⟨⟨F,hWide,hEss,hR,hEarly,L₀,L₁,J,W,Y,C,hRef⟩⟩

/-- The same global actual family, not a per-leaf assumed reference,
derives distinct true endpoints of every original completed retained
horizontal leaf and its two exact coarse names. -/
theorem MeasuredActualH1Family.whole_distinct
    (Q:MeasuredActualH1Family A M P Z B U C₁ hp D L R)
    (hl:18*m*b^2+3*(towerPeriod 1 T'.relative (i+1)+1)*b^2≤l)
    {ell:Fin m×ℝ}(g:CompleteTimeGoodLeaf A M P Z B D L R ell)
    (Mrect:FullMarkedFlower M.marked.B.S.S (a ell.1))(hR:D.R ell.1=Mrect.M.R)
    (k₀ k₁:Fin (towerPeriod 1 T'.relative (i+1)))
    (he:(a ell.1).e=some k₀)(hf:(a ell.1).f=some k₁):
    k₀≠k₁∧g.β 0∈(A.time.A 0).H '' relativeCoarsePhysical A M k₀∧
    g.β 1∈(A.time.A 0).H '' relativeCoarsePhysical A M k₁∧
    g.γ 0∈(A.time.A l).H '' relativeCoarsePhysical A M k₀∧
    g.γ 1∈(A.time.A l).H '' relativeCoarsePhysical A M k₁:=by
  obtain ⟨hNe,hβ₀,hβ₁,hγ₀,hγ₁,_⟩:=actual_AL_zero_time_whole_H1_distinct A M P Z B D L R g Mrect hR
    k₀ k₁ he hf Q.F (fun st hst=>Q.early ⟨0,by omega⟩ (by simpa using hl) ell g st hst)
    U C₁ Q.L₀ Q.L₁ Q.J Q.W Q.C Q.ref
  exact ⟨hNe,hβ₀,hβ₁,hγ₀,hγ₁⟩

end GeneralMultibrot.ActualALMeasuredSelection
