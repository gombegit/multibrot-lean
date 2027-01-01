/- S5 genuine non-neighbour one-piece exclusion on the SAME measured
family and original canonical label. Fix one H1 reference and its
actual physical rotation beforehand; test at that exact arbitrary
time (not a repeated full-period depth, and not a further rotate of
an arbitrary earlier piece). The actual unique gap comes from the
SAME Q.early invariant and cannot be narrow without failing that
retained all-time light condition. Source-only. -/
module
public import GeneralMultibrot.ActualALLagS5FixedClassRotation
public import GeneralMultibrot.ActualALLagS5RotatedReferenceWidth
public import GeneralMultibrot.ActualALRotationUniqueLiteralGap

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualGlobalFlowerWidth
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalJointOpenLift
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4500000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)(B:ActualCoarseAtlas A M P Z)
    (U:RelativeFineTimeData A M 1)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (L:∀k,MarkedInitialLift (D.X k) (D.q k) (A.time.incAt 0 l (Nat.zero_le l)).G (A.time.A l).D)
    (R₀:∀t:Fin (l+1),AllTimePieceReturn A M l t.val)
    (Q:MeasuredActualH1Family A M P Z B U C₁ hp D L R₀)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "Pmod"=>(fun k:Fin p=>Q.J.D₀.model.P (some k))
local notation "hmod"=>(fun k:Fin p=>Q.J.D₀.model.h (some k))
local notation "Psrc"=>(fun k:Fin p=>M.marked.B.S.P (some k))
local notation "hsrc"=>(fun k:Fin p=>M.marked.B.S.h (some k))
local notation "Lm"=>(GeneralMultibrot.ActualGRLocalReturnShrink.MarkedReturnData.L (GeneralMultibrot.ActualALBoundedModelCellTower.ControlledStage.P (M.S (i+1))))
local notation "St"=>(GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))
local notation "P₀"=>M.marked.B.S.P
local notation "h₀"=>M.marked.B.S.h

include Mrect in
/-- There is NO retained original vertical leaf of this fixed
non-neighbour canonical class with a unique cross-island gap at
the exact selected rotation time. The all-time early invariant
constructs its rotated proper H1 class on the SAME Q.F; both
source analytic widths would be >5, contrary to S5 product≤1.
This is a geometric exclusion of literal labels, not a mass
estimate and not a statement about arbitrary incomplete leaves. -/
theorem actual_AL_S5_same_leaf_rotation_one_piece_impossible
    (hComplete:∀a':Arc P₀ h₀,2<a'.wid→∃k,a'.Rel M.marked.B.S.S.pos (a k))
    {Dsrc:SideDatum P₀ h₀ b}
    (hF:Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) Dsrc)∈Q.F)
    (Ref:LagH1SourceReference A M P U Z C₁ Q.L₀ Q.L₁ Q.J Q.C Dsrc)
    (t:Fin (l+1))(ht:t.val≤l)(hEarly:t.val+(18*m*b^2+3*(p+1)*b^2)≤l)
    (F:∀k:Fin p,TopologicalEndTransport (Pmod k) (Psrc k) (Q.J.D₀.emb∘A.support.J.symm) (hmod k) (hsrc k))
    (rotM:Arc Pmod hmod)(R:ArcImage F rotM)
    (hRot₀:rotM.e.val=(Ref.Dmod.arc.e.val+t.val)%p)
    (hRot₁:rotM.f.val=(Ref.Dmod.arc.f.val+t.val)%p)
    (hProd:Dsrc.arc.wid*(pushInnerArc R.arc).wid≤1)
    (hPin:∀a':Arc Pmod hmod,a'.e=rotM.e→a'.f=rotM.f→∀w:↥(M.Z i).X,
      ActualS5ModelStarRep Lm St Q.C w a'→a'.Eqv rotM)
    {ell:Fin m×ℝ}(g:CompleteTimeGoodLeaf A M P Z B D L R₀ ell)
    (hWhole:Dsrc.arc.Rel M.marked.B.S.S.pos (a ell.1))
    (he:(a ell.1).e=some Ref.Dmod.arc.e)(hf:(a ell.1).f=some Ref.Dmod.arc.f)
    (S:RelativeFineTimeData A M t.val)(st:I×I)
    (hst:st∈actualContactGaps ((actualSelectedDepthPath A ht g.γ g.γmem)⁻¹'
      (⋃j:Fin S.P.m,actualSewnFineHole A M t.val S j)))
    (hUnique:∀st'∈actualContactGaps ((actualSelectedDepthPath A ht g.γ g.γmem)⁻¹'
      (⋃j:Fin S.P.m,actualSewnFineHole A M t.val S j)),
      (¬∃j:Fin S.P.m,actualSelectedDepthPath A ht g.γ g.γmem st'.1∈actualSewnFineHole A M t.val S j∧
        actualSelectedDepthPath A ht g.γ g.γmem st'.2∈actualSewnFineHole A M t.val S j)→st'=st):
    False:=by
  have hNe:Ref.Dmod.arc.e≠Ref.Dmod.arc.f:=by
    rw [Ref.modE,Ref.modF]
    exact actual_AL_H1_source_reference_distinct_coarse_ends A M P U Z C₁ Q.L₀ Q.L₁ Q.J Q.W Q.C Ref
  obtain ⟨i₀,i₁,_,_,_,_,_,_,hMem,q,hq,H,hE₀,hE₁⟩:=
    actual_AL_rotation_unique_literal_gap A M P Z B U C₁ hp D L R₀ Q Mrect g t ht S
      hComplete hEarly Ref.Dmod.arc.e Ref.Dmod.arc.f hNe he hf st hst hUnique
  have hE':H.Ref.Dmod.arc.e=rotM.e:=by
    apply Fin.ext
    rw [H.Ref.modE,hE₀,actual_AL_rotation_index_formula A M t.val Ref.Dmod.arc.e,hRot₀]
  have hF':H.Ref.Dmod.arc.f=rotM.f:=by
    apply Fin.ext
    rw [H.Ref.modF,hE₁,actual_AL_rotation_index_formula A M t.val Ref.Dmod.arc.f,hRot₁]
  let Rwidth:=actual_AL_lag_S5_rotated_reference_width A M P U Z C₁ Q.L₀ Q.L₁ Q.J Q.C hp F rotM R hPin H.Ref hE' hF'
  have hWidth:(a H.k).wid=(pushInnerArc R.arc).wid:=H.wholeWidth.symm.trans Rwidth
  have hWide₁:5<(a H.k).wid:=by rw [(Mrect H.k).M.R.wid];exact H.wide
  obtain ⟨k,hW,hRel⟩:=actual_AL_intrinsic_wide_canonical_dispatch M.marked.B.S.S
    (paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r))
    (paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)) a Mrect hComplete Dsrc (Q.wide _ hF)
  have hWide₀:5<Dsrc.arc.wid:=by
    rw [Arc.Rel.wid M.marked.B.S.S GeneralMultibrot.CanonicalQuadIntegral.quadMap hRel,(Mrect k).M.R.wid]
    exact hW
  have hSame:Dsrc.arc.wid=(a ell.1).wid:=Arc.Rel.wid M.marked.B.S.S GeneralMultibrot.CanonicalQuadIntegral.quadMap hWhole
  have hProd':(a ell.1).wid*(a H.k).wid≤1:=by rw [←hSame,hWidth];exact hProd
  have hWideOrig:5<(a ell.1).wid:=by rw [←hSame];exact hWide₀
  have hm:5*(a H.k).wid≤(a ell.1).wid*(a H.k).wid:=mul_le_mul_of_nonneg_right hWideOrig.le (by linarith)
  linarith

end GeneralMultibrot.ActualALMeasuredSelection
