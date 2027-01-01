/- The same literal original measured horizontal leaf has distinct
actual coarse endpoint names via its actual H1 reference, and
therefore at each full relative-period depth its endpoints are
in different true periodic primary fine components. This is the
needed nonempty counted-gap input, not the assertion that arbitrary
lower/lower peripheral windings are trivial. Source-only recovery. -/
module
public import GeneralMultibrot.ActualALZeroTimeWholeInvariant
public import GeneralMultibrot.ActualALRelativePalettePrimary

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2200000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)
    (B:ActualCoarseAtlas A M P Z)
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (L:∀k,MarkedInitialLift (D.X k) (D.q k) (A.time.incAt 0 l (Nat.zero_le l)).G (A.time.A l).D)
    (R:∀t:Fin (l+1),AllTimePieceReturn A M l t.val)

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "H₀"=>M.marked.B.S.S
local notation "P₀"=>M.marked.B.S.P
local notation "h₀"=>M.marked.B.S.h
local notation "B₀"=>A.time.A 0
local notation "Bl"=>A.time.A l
local notation "K₀"=>relativeCoarsePhysical A M
local notation "l₀"=>paddedLo (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)
local notation "u₀"=>paddedHi (b:=b) (optionMarkNum Z.num) (optionMarkList Z.r)

/-- Invoke the already chosen actual H1 reference of the original
whole class identified by the literal early-gap invariant.
No arbitrary completed path or unlifted model arc is used. -/
theorem actual_AL_zero_time_whole_H1_distinct {ell:Fin m×ℝ}
    (g:CompleteTimeGoodLeaf A M P Z B D L R ell)
    (Mrect:FullMarkedFlower H₀ (a ell.1))(hR:D.R ell.1=Mrect.M.R)
    (k₀ k₁:Fin p)(he:(a ell.1).e=some k₀)(hf:(a ell.1).f=some k₁)
    (F:Finset (IntrinsicClass P₀ h₀ b))
    (hEarly:∀st∈actualContactGaps (g.γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M 0)),
      let δ:=baseTimePiece A M (R ⟨0,by omega⟩) g.γ g.γmem st
      actualTrivialOrHopRep (P:=P₀) (h:=h₀) l₀ u₀ δ∨∃x∈F,actualIntrinsicPathRep l₀ u₀ x δ)
    (U:RelativeFineTimeData A M 1)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (J:LagH1EndAtlas A M P U Z C₁ L₀ L₁)
    (W:LagH1ModelRegistry A M P U Z C₁ L₀ L₁ J)
    (C:LagChosenModelCutCells A M)
    (HP:∀Dsrc:SideDatum P₀ h₀ b,Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) Dsrc)∈F→
      Nonempty (LagH1SourceReference A M P U Z C₁ L₀ L₁ J C Dsrc)):
    k₀≠k₁∧g.β 0∈(A.time.A 0).H '' K₀ k₀∧g.β 1∈(A.time.A 0).H '' K₀ k₁∧
    g.γ 0∈(A.time.A l).H '' K₀ k₀∧g.γ 1∈(A.time.A l).H '' K₀ k₁∧
    ∃Dsrc:SideDatum P₀ h₀ b,Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) Dsrc)∈F∧
      Dsrc.arc.e=some k₀∧Dsrc.arc.f=some k₁∧
      actualIntrinsicPathRep l₀ u₀ (Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) Dsrc)) g.β∧
      Nonempty (LagH1SourceReference A M P U Z C₁ L₀ L₁ J C Dsrc):=by
  obtain ⟨_,hβ₀,hβ₁,hγ₀,hγ₁,_⟩:=actual_AL_zero_time_whole_contact A M P Z B D L R g k₀ k₁ he hf
  obtain ⟨Dsrc,hX,hE,hF,hRep⟩:=actual_AL_zero_time_whole_invariant_side A M P Z B D L R g Mrect hR k₀ k₁ he hf F hEarly
  obtain ⟨Ref⟩:=HP Dsrc hX
  have hNe:=actual_AL_H1_source_reference_distinct_physical_ends A M P U Z C₁ L₀ L₁ J W C Ref
  rw [hE,hF] at hNe
  exact ⟨fun h=>hNe (congrArg some h),hβ₀,hβ₁,hγ₀,hγ₁,Dsrc,hX,hE,hF,hRep,⟨Ref⟩⟩

/-- Actual endpoint labels of the SAME selected literal source
vertical at time `s*p`, transported by the earlier inclusion and
located in the true complete periodic primary fine palette. -/
theorem actual_AL_zero_time_source_primary_names {ell:Fin m×ℝ}
    (g:CompleteTimeGoodLeaf A M P Z B D L R ell)
    (k₀ k₁:Fin p)(hNe:k₀≠k₁)
    (hγ₀:g.γ 0∈(A.time.A l).H '' K₀ k₀)(hγ₁:g.γ 1∈(A.time.A l).H '' K₀ k₁)
    (s:ℕ)(ht:s*p≤l)(U:RelativeFineTimeData A M (s*p)):
    let v:=actualSelectedDepthPath A ht g.γ g.γmem
    ∃i₀ i₁:Fin U.P.m,i₀≠i₁∧U.P.index i₀=k₀∧U.P.index i₁=k₁∧
      v 0∈actualSewnFineHole A M (s*p) U i₀∧v 1∈actualSewnFineHole A M (s*p) U i₁∧
      (∀i:Fin U.P.m,v 0∈actualSewnFineHole A M (s*p) U i→i=i₀)∧
      (∀i:Fin U.P.m,v 1∈actualSewnFineHole A M (s*p) U i→i=i₁):=by
  intro v
  let J:=A.time.incAt (s*p) l ht
  let E:=A.time.A (s*p)
  have hNames(k:Fin p)(r:I)(hr:g.γ r∈(A.time.A l).H '' K₀ k):v r∈E.H '' K₀ k:=by
    obtain ⟨z,hz,hEq⟩:=hr
    have hKO:z∈J.O:=J.KO (G.nested_caps (Nat.zero_le _) (M.marked.coarseSub k hz))
    refine ⟨z,hz,?_⟩
    change E.H z=J.G (g.γ r)
    rw [←hEq,J.phys z hKO]
  obtain ⟨_,hPrimary⟩:=actual_AL_relative_palette_onto_primary A M s U.P
  obtain ⟨i₀,hi₀,hC₀⟩:=hPrimary k₀
  obtain ⟨i₁,hi₁,hC₁⟩:=hPrimary k₁
  have hM₀:v 0∈actualSewnFineHole A M (s*p) U i₀:=(image_mono hC₀) (hNames k₀ 0 hγ₀)
  have hM₁:v 1∈actualSewnFineHole A M (s*p) U i₁:=(image_mono hC₁) (hNames k₁ 1 hγ₁)
  have hUnique(a b:Fin U.P.m){z:ℂ}(ha:z∈actualSewnFineHole A M (s*p) U a)
      (hb:z∈actualSewnFineHole A M (s*p) U b):a=b:=by
    by_contra h
    exact disjoint_left.1 (Set.disjoint_image_of_injective E.H.injective (U.P.disjoint h)) ha hb
  refine ⟨i₀,i₁,?_,hi₀,hi₁,hM₀,hM₁,fun i hi=>hUnique i i₀ hi hM₀,fun i hi=>hUnique i i₁ hi hM₁⟩
  intro he
  exact hNe (hi₀.symm.trans ((congrArg U.P.index he).trans hi₁))

end GeneralMultibrot.ActualALMeasuredSelection
