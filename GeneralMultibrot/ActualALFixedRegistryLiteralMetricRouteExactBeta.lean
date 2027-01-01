/-
Retain the actual physical reference beta and its exact fixed-sheet anchor
from the same first-order metric test and full physical star route on
ONE already fixed whole-canonical-class registry. Every same
class occurrence, including reversed literal paths, receives
the same sheet-to-center dictionary; no per-gap re-choice of
proper slides or inverse star labels.
Source-only, no fresh verification.
-/
module
public import GeneralMultibrot.ActualALRelativePartialPhysicalS4Atlas
public import GeneralMultibrot.ActualALFixedCanonicalStarRegistry
public import GeneralMultibrot.ActualALOrientedSheetEndPin
public import GeneralMultibrot.ActualALMeasuredSameSheetReference
public import GeneralMultibrot.ActualALCanonicalGapFineLabels
public import GeneralMultibrot.ActualALMeasuredOrientedLiteralIdentity
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualALRealizationStep GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.CanonicalActualCompleteLiftSegment
open GeneralMultibrot.ActualALPhysicalCornerMass GeneralMultibrot.ActualALWideSheetAtlas
open GeneralMultibrot.ActualALLiteralDepthMetricTests GeneralMultibrot.ActualALWideSheetMiddleLines
open GeneralMultibrot.ActualALWideSheetEndCensus GeneralMultibrot.ActualALNoncornerOrientedSheetGain
open GeneralMultibrot.ActualALLiteralSheetEndPin GeneralMultibrot.ActualPhaseAStarPathClassification
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "Ipar" => Ioo (0:ℝ) 1

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (Z:CoarseMarkAtlas A M P)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (J₀:LagH1EndAtlas A M P U Z C₁ L₀ L₁)(W₀:LagH1ModelRegistry A M P U Z C₁ L₀ L₁ J₀)(C:LagChosenModelCutCells A M)
    {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))(Wset:Finset (Fin m))
    (hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (time:ℕ)
local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "t" => time
variable (S:RelativeFineTimeData A M (time))(Lt:LagEmbeddedDisk A (time))
local notation "Xf" => actualSewnFineDomain A M t S
local notation "Kf" => fun l:Fin S.P.m=>actualSewnFineHole A M t S l
local notation "Kb" => fun l:Fin p₀=>GeneralMultibrot.ActualFilledEndData.FilledEnd.H (A.time.A 0) ''relativeCoarsePhysical A M l
local notation "Fn" => S.R.G
local notation "Mod" => A.support.J∘(GeneralMultibrot.ActualFilledEndData.FilledEnd.Q (A.time.A t))
variable (B:WideSheetFamily (X:=(actualSewnFineDomain A M (time) S)) (F:=(S.R.G)) (e:=d^(time)) a Mrect Wset)
    (Mid:∀k:Wset,MiddleLines (Mrect k.val))
    (Ends:SheetEndLabels a Mrect Wset B Mid (fun l:Fin S.P.m=>actualSewnFineHole A M (time) S l) S.P.index)
    (Lift:∀k,MarkedInitialLift (D.X k) (D.q k) (A.time.incAt 0 (time) (Nat.zero_le (time))).G (A.time.A (time)).D)
    {Star:Type}(Good:Set (Fin m×ℝ))(Reg:LiteralGaps (Star:=Star) Lift Good)

variable {q:Quotient (actualSideSetoid M.marked.B.S.P M.marked.B.S.h b)}
    {γ:C(I,ℂ)}{i₀ i₁:Fin S.P.m}
    (Q:LagCanonicalGap A M P U Z C₁ L₀ L₁ J₀ C a Mrect (time) S q γ i₀ i₁)

include hw W₀ in
theorem actual_AL_metric_route_of_fixed_registry_exact_beta
    (hK:Q.k∈Wset)
    (Ref:CanonicalStarReference A M P U Z C₁ L₀ L₁ J₀ C a Q.k)
    (FReg:FixedClassSheetRegistry A M P U Z C₁ L₀ L₁ J₀ C a Mrect Wset t S B ⟨Q.k,hK⟩ Ref)
    (ell:Fin m×ℝ)(hGood:ell∈Good)
    (hNo:ell∉cornerBadOriented (X:=Xf) (F:=Fn) a D Mrect Wset Lift Good Reg)
    (st:ℝ×ℝ)(hst:st∈Reg.gaps ell)
    (hγ:∀r,γ r∈(A.time.A t).D)(hInt:∀r∈Ioo (0:I) 1,γ r∈Xf)
    (hEq:∀r∈Ioo (0:I) 1,actualALOrientPath Q.rev γ r=orientedLiteralGap D Lift ell st Q.rev (r:ℝ)):
    ∃R:ActualMetricGapRoute A M P U Z C₁ L₀ L₁ J₀ C a D Mrect Wset time S B Mid Ends Lift Q hK ell st,
      R.z=FReg.z R.sheet∧R.region=FReg.W R.sheet∧
      (∀r:I,Fn (R.β r)=Ref.ξs r)∧
      (∀r:PrimitiveProperHomotopyTails.J,R.β ⟨r.1,r.2.1.le,r.2.2.le⟩=(FReg.βstar R.sheet r:ℂ))∧
      ∃u:ℝ→ℂ,DifferentiableOn ℝ u Ipar∧MapsTo u Ipar (Bx (Mrect Q.k).M.R.W)∧
        (∀r∈Ipar,Fn (orientedLiteralGap D Lift ell st Q.rev r)=
          ActualALWideSheetAtlas.k a Mrect Wset ⟨Q.k,hK⟩ (u r))∧
        ∃x y:ℝ,x∈Icc 2 ((Mrect Q.k).M.R.W-2)∧y∈Ioo 0 (Mrect Q.k).M.R.W∧
          Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))∧Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+Complex.I))∧
          ∀r∈Ipar,orientedLiteralGap D Lift ell st Q.rev r=B.L ⟨Q.k,hK⟩ R.sheet (u r):=by
  let v:=orientedLiteralGap D Lift ell st Q.rev
  let k:Wset:=⟨Q.k,hK⟩
  have vm:MapsTo v Ipar Xf:=by
    intro r hr
    rw [←show actualALOrientPath Q.rev γ ⟨r,hr.1.le,hr.2.le⟩=v r from hEq _ hr]
    exact hInt _ (actual_AL_orient_time_interior Q.rev hr)
  have hPhys:∀r∈Ioo (0:I) 1,M.marked.B.S.P (a k.val).e (Q.α.path r)=Fn (v (r:ℝ)):=by
    intro r hr
    unfold v
    rw [←hEq r hr]
    exact Q.literal r hr
  obtain ⟨u,ud,gd,um,hRel,x,y,hx,hy,hxlim,hylim,l,hPath,hGain⟩:=
    actual_noncorner_oriented_literal_sheet_gain a D Mrect Wset (S.R.diff.mono sdiff_subset) Lift Good Reg B ell hGood hNo st hst
      k Q.rev vm Q.α hPhys
  obtain ⟨a₁,hst₁,a₂⟩:=Reg.bounds ell hGood st hst
  have vd:DifferentiableOn ℝ v Ipar:=
    (actual_lifted_leaf_differentiable Lift (Reg.complete ell hGood)).comp
      (by unfold orientedGapTime orientedGapOffset orientedGapSlope;fun_prop)
      (actual_oriented_gap_time_maps a₁ hst₁ a₂ Q.rev)
  have hNear:=actual_real_gap_compact_approaches (actualALOrientPath Q.rev γ) Q.γ0 Q.γ1 hEq
  have hKc:∀l,IsCompact (Kf l):=fun l=>(S.P.compact l).image (A.time.A t).H.continuous
  have hKdis:Pairwise (Disjoint on Kf):=fun l r hn=>Set.disjoint_image_of_injective (A.time.A t).H.injective (S.P.disjoint hn)
  have hBsub:∀l,Kb l⊆(A.time.A 0).D:=fun l=>((image_mono (M.marked.coarseSub l)).trans (A.time.A 0).HC.le).trans (A.time.A 0).CD
  have hPall(l:Fin p₀):(A.time.A t).D∩Fn⁻¹'(Kb l)⊆⋃u,Kf u:=by
    intro z hz
    obtain ⟨v,hv⟩:=mem_iUnion.1 (actual_AL_relative_partial_target_fine_preimage A M P time S l hz)
    exact mem_iUnion.2 ⟨v.val,hv⟩
  have hNF₀:physicalF (A.time.A 0).D Kb (a k.val).e=𝓝ˢ (Kb Q.near):=by
    rw [Q.e_eq]
    rfl
  have hNF₁:physicalF (A.time.A 0).D Kb (a k.val).f=𝓝ˢ (Kb Q.far):=by
    rw [Q.f_eq]
    rfl
  have hx':x∈Ioo 0 ((Mrect k.val).M.R.W):=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hLow:=actual_sheet_label_of_literal_start a Mrect Wset hw B Mid Kf S.P.index Ends hKc hKdis (A.time.A 0).Dopen sdiff_subset
    S.R.maps S.R.proper k l Q.low (hBsub Q.near) hNF₀ (hPall Q.near) um hPath hx' hxlim hNear.1
  have hHigh:=actual_sheet_label_of_literal_finish a Mrect Wset hw B Mid Kf S.P.index Ends hKc hKdis (A.time.A 0).Dopen sdiff_subset
    S.R.maps S.R.proper k l Q.high (hBsub Q.far) hNF₁ (hPall Q.far) um hPath hy hylim hNear.2
  obtain ⟨R0,hR0⟩:=actual_AL_canonical_reference_of_occurrence A M P U Z C₁ L₀ L₁ J₀ W₀ C a Mrect Q hγ
  have hStarEq:Ref.x=Q.Ref.x:=(actual_AL_canonical_star_unique A M P U Z C₁ L₀ L₁ J₀ C a Ref R0).trans hR0
  obtain ⟨l',hL',_,β,ψ,hβD,hβRet,hβStar,hβ0,hβ1,hψ,hψ0,hψ1,hβW,hψW⟩:=
    FReg.test (actualALOrientPath Q.rev γ) Q.low Q.high Q.γ0 Q.γ1 ud vd
      (fun r=>hEq _ r.2) um vm hRel hx hy hxlim hylim
  have hL:l'=l:=actual_AL_same_prescribed_sheet_from_central_path a Mrect Wset B k um hx hxlim hL' hPath
  subst l'
  obtain ⟨hz,hzRet,hW,hUn,hIm,hC⟩:=FReg.geometry l
  have hDistinct:Q.low≠Q.high:=(actual_AL_canonical_gap_fine_labels A M P U Z C₁ L₀ L₁ J₀ W₀ C a Mrect Q hγ).2.2.2.1
  refine ⟨⟨l,⟨gd,hGain⟩,hLow,hHigh,hDistinct,FReg.W l,FReg.z l,hz,?_,?_,?_,?_,?_,
    β,ψ,hβD,hβ0,hβ1,hψ,hψ0,hψ1,hβW,?_⟩,rfl,rfl,hβRet,hβStar,⟨u,ud,um,hRel,x,y,hx,hy,hxlim,hylim,hPath⟩⟩
  · simpa only [hStarEq] using hW
  · simpa only [hStarEq] using hzRet
  · simpa only [hStarEq] using hUn
  · simpa only [hStarEq] using hC
  · simpa only [hStarEq] using hIm
  · simpa only [hStarEq] using hψW

end GeneralMultibrot.ActualALMeasuredSelection
