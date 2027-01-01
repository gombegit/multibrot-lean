/- Actual S5 fixed-label rotation and neighbouring selection. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualALActualTimeTestLoss
public import GeneralMultibrot.ActualALGlobalClassCapacity
public import GeneralMultibrot.ActualALLagS5FixedLabelExclusion
public import GeneralMultibrot.ActualALNoncircularConstants
public import GeneralMultibrot.ActualALStarSelectionScalar
public import GeneralMultibrot.ActualALActualTimeDepthTest
public import GeneralMultibrot.ActualALOriginalStarTimeVisit
public import GeneralMultibrot.ActualALGlobalCanonicalStarDictionary
public import GeneralMultibrot.ActualALRelativePartialPhysicalS4Atlas
public import GeneralMultibrot.ActualALActualFirstOtherMetricRoute
public import GeneralMultibrot.ActualALOrientedPrimaryAuxiliaryTests
public import GeneralMultibrot.ActualALFirstOtherStarGap
public import GeneralMultibrot.ActualALGlobalOuterSeparatorMetric
public import GeneralMultibrot.ActualALZeroTimeDistinctPrimary
public import GeneralMultibrot.ActualALOldStarHostCapacity
public import GeneralMultibrot.ActualALInnerFixedStarHost
public import GeneralMultibrot.ActualALRelativePalettePrimary
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
public import GeneralMultibrot.ActualALModelSeparatorVisit
public import GeneralMultibrot.ActualALFixedRegistryLiteralMetricRoute
public import GeneralMultibrot.ActualALMeasuredH1GapDispatch
public import GeneralMultibrot.ActualALMeasuredOrientedLiteralIdentity
public import GeneralMultibrot.ActualALFixedCanonicalStarRegistry
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval MeasureTheory
open scoped ENNReal BigOperators
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.ActualALWideSheetMiddleLines GeneralMultibrot.ActualALWideSheetEndCensus
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualALWideSheetAtlas GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.ActualALCoherentEscapeInitialData
open GeneralMultibrot.ActualALLiteralDepthMetricTests
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualALModelSeparatorVisit
open GeneralMultibrot.ActualALModelInverseStarGeometry GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualSeparatorPullback GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualCutCellSetup
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarPathClassification
open GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualALInnerFixedStarHost GeneralMultibrot.ActualALSheetMetricAggregate
open GeneralMultibrot.ActualPhaseAStarVisits GeneralMultibrot.ActualPhaseAOrbitCellIncidence
open GeneralMultibrot.ActualOuterCellSeparators GeneralMultibrot.ActualALFirstOtherStarGap
open GeneralMultibrot.ActualALPrimaryAuxiliaryTestAssembly GeneralMultibrot.ActualALStarWeightCapacity
open GeneralMultibrot.ActualALMeasuredStarSelection GeneralMultibrot.ActualALFullMeasuredLiftFlow
open GeneralMultibrot.ActualALIncidentAuxiliaryMetric
open GeneralMultibrot.ActualPhaseAStarDiskSetup GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualALStarSelectionScalar GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.FoliatedRectangleFlow.Flow
open GeneralMultibrot.ActualFixedPortraitTransitive (NextGap)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.RepellingLandingMotion (RepellingInfinite)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4100000
local notation "Ipar" => Ioo (0:ℝ) 1

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(Z:CoarseMarkAtlas A M P)(B:ActualCoarseAtlas A M P Z)
    (U:RelativeFineTimeData A M 1)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (hp:3≤towerPeriod 1 T'.relative (i+1))
    {l m:ℕ}{a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h}
    (D:MeasuredCanonicalFamily M.marked.B.S.S a)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))
local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "P₀" => M.marked.B.S.P
local notation "h₀" => M.marked.B.S.h
local notation "B₀" => A.time.A 0
local notation "B_l" => A.time.A l
local notation "K_b" => relativeCoarsePhysical A M
variable [NeZero (towerPeriod 1 T'.relative (i+1))]
variable (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
      (relativeCoarsePhysical A M) (fun k=>(a k).e) (fun k=>(a k).f) (X:=D.X) (q:=D.q))
    (R:∀w:Fin (l+1),AllTimePieceReturn A M l w.val)
    (H1:MeasuredActualH1Family A M P Z B U C₁ hp D Q₂.Lift R)
variable (Good:Set (Fin m×ℝ))
    (Leaf:∀ell:Good,CompleteTimeGoodLeaf A M P Z B D Q₂.Lift R ell.val)
    (Wset:Finset (Fin m))
local notation "g" => criticalIter d A.support.a
local notation "Xm" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.X (M.Z i))
local notation "St" => (GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))

variable (GC:GlobalCanonicalStarDictionary A M P Z B U C₁ hp D Q₂ R H1 Wset)
variable (x:↥((M.Z i).X))
local notation "J" => globalStarClasses A M P Z B U C₁ hp D Q₂ R H1 Wset GC x
local notation "J₀" => Finset.image (fun k:Wset=>k.val) J
local notation "W" => starWeight D J₀
local notation "Gs" => Set.inter Good (starLeaves D J₀)

/-- A genuinely adjacent pair of the original measured selected
class at the same actual newest star. The oriented original F
reference and the physical adjacent sectors are retained for
the later fixed-point H4 reference (not chosen again at depth). -/
structure ActualNeighbourReference (k:Fin m) where
  src:SideDatum P₀ h₀ b
  mem:Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) src)∈H1.F
  same:src.arc.Eqv (a k)
  ref:LagH1SourceReference A M P U Z C₁ H1.L₀ H1.L₁ H1.J H1.C src
  star:ref.x=x
  near:(a k).e=some ref.Dmod.arc.e
  far:(a k).f=some ref.Dmod.arc.f
  u₀:ℝ
  v₀:ℝ
  u₂:ℝ
  v₂:ℝ
  gap₀:NextGap (landingAngles d hd A.support.a ref.x.val) u₀ v₀
  gap₂:NextGap (landingAngles d hd A.support.a ref.x.val) u₂ v₂
  order:u₀<v₀∧v₀≤u₂∧u₂<v₂∧v₂≤u₀+1
  nearSector:cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample ref.Dmod.arc.e)⊆
    GeneralMultibrot.ActualOldAttachmentTransport.inside hd A.support.a ref.x.val u₀ v₀
  farSector:cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample ref.Dmod.arc.f)⊆
    GeneralMultibrot.ActualOldAttachmentTransport.inside hd A.support.a ref.x.val u₂ v₂
  adjacent:v₀=u₂∨v₂=u₀+1

include Leaf in
/-- A class with actual good leaves in the chosen old star either
has a true neighboring reference, or its entire original good
slice is charged to a single genuine S5 rotation test. The local
multiplicative cost at that rotation is 32*d*b*d, because t<p;
the absolute degree d^t is ONLY in the additive corner bound. -/
theorem actual_AL_fixed_neighbour_or_small_slice
    (hc:c∈RepellingInfinite d)(hVb:Bornology.IsBounded V)
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hLo:∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF (A.time.A 0).D (fun k=>(A.time.A 0).H ''K_b k) (a i).e,
      (D.q i)⁻¹'O∈𝓝[Bx (D.X i)] (x:ℂ))
    (hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (hWset:∀k:Fin m,5<(Mrect k).M.R.W→(a k).e≠none→(a k).f≠none→k∈Wset)
    (hHoriz:∀k:Wset,(a k.val).e≠none∧(a k.val).f≠none)
    (hHor:∀ell∈Good,horizontal (fun k=>(a k).e) (fun k=>(a k).f) ell.1)
    (hGood:Good⊆Lv D.X)
    (hComplete:∀a':Arc P₀ h₀,2<a'.wid→∃k,a'.Rel M.marked.B.S.S.pos (a k))
    (hBudget:p₀+(18*m*b^2+3*(p₀+1)*b^2)≤l)
    (hNewest:x.val∈range (fun k:Fin (towerPeriod 1 T'.relative i)=>g^[k.val] (M.Z i).y))
    {K:ℝ}(hK:0<K)(hW:K/(16*(d:ℝ))≤W)
    (hScale:∀j:Fin p₀,1/h₀ (some j)≤2*K)
    (hInc:∀e,∑k,incid a k e*D.X k≤1/h₀ e)
    {«λ» θ C:ℝ}(hLambdaArg:0≤«λ»)(hθ:0<θ)(hθ1:θ≤1)(hC:0≤C)
    (hDef:W-(lm D.X).real Gs≤«λ»*W)
    (hCorner:∀t<p₀,6*(Wset.card:ℝ)*(d:ℝ)^t≤«λ»*W)
    (hLocal:32*(d:ℝ)*(b:ℝ)*(d:ℝ)^1≤C)
    (k:Fin m)(hk:k∈J₀):
    Nonempty (ActualNeighbourReference A M P Z B U C₁ hp D Q₂ R H1 x k)∨
      (lm D.X).real (Gs∩starLeaves D {k})≤(3*«λ»+2*«λ»/θ+θ*C/2)*W:=by
  classical
  by_cases hE:(Gs∩starLeaves D {k}).Nonempty
  · obtain ⟨ell,he⟩:=hE
    have hell:ell.1=k:=Finset.mem_singleton.1 he.2.1
    have hEarly0:18*m*b^2+3*(p₀+1)*b^2≤l:=by omega
    obtain ⟨r,hr,src,hF,hEqv,Ref,hx,he₀,hf₀⟩:=
      actual_AL_global_original_class_membership A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf Wset GC
        hR hWset hComplete hEarly0 he.1.1 (hHor ell he.1.1)
    obtain ⟨w,hw₀,hwk⟩:=Finset.mem_image.1 hk
    obtain ⟨r',hr',hx'⟩:=(Finset.mem_filter.1 hw₀).2
    have hrr:r=r':=by
      apply Subtype.ext
      apply Subtype.ext
      exact hr.trans (hell.trans (hwk.symm.trans (congrArg Subtype.val hr').symm))
    have hStar:Ref.x=x:=hx.trans (hrr ▸ hx')
    have hN:Ref.x.val∈range (fun j:Fin (towerPeriod 1 T'.relative i)=>g^[j.val] (M.Z i).y):=by rw [hStar];exact hNewest
    have hWhole:src.arc.Eqv (a k):=hell ▸ hEqv
    have he':(a k).e=some Ref.Dmod.arc.e:=hell ▸ he₀
    have hf':(a k).f=some Ref.Dmod.arc.f:=hell ▸ hf₀
    rcases actual_AL_S5_fixed_label_exclusion A M P Z B U C₁ hp D Q₂.Lift R H1 Mrect hComplete hBudget
      hF Ref Ref.Dmod.arc.e hN k (Or.inl hWhole) he' hf' with hN|hRot
    · obtain ⟨u₀,v₀,u₂,v₂,hg₀,hg₂,h01,h12,h23,h30,hS₀,hS₂,hAdj⟩:=hN
      exact Or.inl ⟨⟨src,hF,hWhole,Ref,hStar,he',hf',u₀,v₀,u₂,v₂,hg₀,hg₂,⟨h01,h12,h23,h30⟩,hS₀,hS₂,hAdj⟩⟩
    · obtain ⟨t,_,htp,_,hFix,hEarly,hNo⟩:=hRot
      have ht:t.val≤l:=Nat.lt_succ_iff.1 t.isLt
      have hFix':g^[t.val] x.val=x.val:=by simpa only [hStar] using hFix
      obtain ⟨jx,hjx⟩:=actual_AL_newest_star_inner_index A M x hNewest
      obtain ⟨Tst⟩:=actual_AL_actual_time_test_provider A M P Z B U C₁ hp D Mrect t.val ht Q₂ R H1 Good Leaf Wset GC x
        hc hVb hR hLo hw hWset hHoriz hHor hGood hComplete hEarly jx hjx hFix' 1 (by simpa using htp.le)
        hK hW hScale hInc
      let Reg:=restrictedTimeRegistry A M P Z B U C₁ hp D Mrect t.val ht Tst.initial Q₂ R H1 Tst.S Good Leaf
        Wset Tst.Bsheet Tst.At Tst.Mid Tst.Ends Tst.Tag GC x
      let Bbad:=Tst.Test.corner∪(twice Tst.initial.Lift Gs Reg x.val∪excursion Tst.initial.Lift Gs Reg x.val)
      have hCover:Gs∩starLeaves D {k}⊆Bbad:=by
        intro u hu
        by_contra hn
        have hc':u∉Tst.Test.corner:=fun h=>hn (Or.inl h)
        have ht':u∉twice Tst.initial.Lift Gs Reg x.val:=fun h=>hn (Or.inr (Or.inl h))
        have he':u∉excursion Tst.initial.Lift Gs Reg x.val:=fun h=>hn (Or.inr (Or.inr h))
        obtain ⟨st,hst,_,hUni⟩:=actual_AL_time_test_unique_cross_gap A M P Z B U C₁ hp D Mrect t.val ht Q₂ R H1 Good Leaf Wset GC x Tst hu.1 hc' ht' he'
        exact hNo u (Finset.mem_singleton.1 hu.2.1) (Leaf ⟨u,hu.1.1⟩) Tst.S st hst hUni
      have hWpos:0<W:=(div_pos hK (by positivity:0<16*(d:ℝ))).trans_le hW
      have hCharge:=actual_AL_time_test_loss_bound A M P Z B U C₁ hp D Mrect t.val ht Q₂ R H1 Good Leaf Wset GC x Tst
        hWpos.le hLambdaArg hθ hθ1 hC hDef (Tst.cornerMass.trans (hCorner t.val htp)) hLocal
      exact Or.inr ((measureReal_mono hCover (measure_ne_top (lm D.X) _)).trans hCharge)
  · have hEmpty:Gs∩starLeaves D {k}=∅:=not_nonempty_iff_eq_empty.1 hE
    rw [hEmpty,measureReal_empty]
    have hW0:0≤W:=(div_nonneg hK.le (by positivity:0≤16*(d:ℝ))).trans hW
    exact Or.inr (by positivity)

/-- Pure finite selection over the SAME actual inner star
classes. Every non-neighbor has small genuine good slice at
its own fixed rotation; no tests on distinct label families
are counted as if independent. -/
theorem actual_AL_wide_neighbour_of_slices {«λ» θ C δ:ℝ}
    (hb:0<b)(hW:0<W)(hLambdaArg:0≤«λ»)(hθ:0<θ)(hC:0≤C)(hδ:δ<1/8)
    (hLoss:2*(b:ℝ)^2*(7*«λ»+4*«λ»/θ+θ*C)≤δ)
    (hDef:W-(lm D.X).real Gs≤«λ»*W)
    (hNe:∀k l,k≠l→¬(a k).Rel M.marked.B.S.S.pos (a l))
    (hSlice:∀k∈J₀,Nonempty (ActualNeighbourReference A M P Z B U C₁ hp D Q₂ R H1 x k)∨
      (lm D.X).real (Gs∩starLeaves D {k})≤(3*«λ»+2*«λ»/θ+θ*C/2)*W):
    ∃k∈J₀,W/(2*(b:ℝ)^2)≤D.X k∧Nonempty (ActualNeighbourReference A M P Z B U C₁ hp D Q₂ R H1 x k):=by
  classical
  let N:=(J₀).filter fun k=>Nonempty (ActualNeighbourReference A M P Z B U C₁ hp D Q₂ R H1 x k)
  let Bad:=J₀\N
  let q:=3*«λ»+2*«λ»/θ+θ*C/2
  have hq:0≤q:=by dsimp[q];positivity
  have hCard:(J₀).card≤b^2:=(Finset.card_image_le).trans (actual_AL_global_star_class_capacity A M P Z B U C₁ hp D Q₂ R H1 Wset GC hNe x)
  have hBad:Bad⊆J₀:=Finset.sdiff_subset
  have hN:N⊆J₀:=Finset.filter_subset _ _
  have hSmall:∀k:Bad,(lm D.X).real (Gs∩starLeaves D {k.val})≤q*W:=by
    intro k
    obtain ⟨hk,hk'⟩:=Finset.mem_sdiff.1 k.property
    rcases hSlice k.val hk with h|h
    · exact False.elim (hk' (Finset.mem_filter.2 ⟨hk,h⟩))
    · exact h
  have hCover:Gs∩starLeaves D Bad⊆⋃k:Bad,Gs∩starLeaves D {k.val}:=by
    rintro ell ⟨he,hB,hL⟩
    exact mem_iUnion.2 ⟨⟨ell.1,hB⟩,he,Finset.mem_singleton_self _,hL⟩
  have hM:=(measureReal_mono hCover (measure_ne_top (lm D.X) _)).trans
    (actual_finite_outer_mass a D (fun k:Bad=>Gs∩starLeaves D {k.val}))
  have hS:∑k:Bad,(lm D.X).real (Gs∩starLeaves D {k.val})≤(Bad.card:ℝ)*(q*W):=by
    calc
      _≤∑_k:Bad,q*W:=Finset.sum_le_sum fun k _=>hSmall k
      _=_:=by simp[nsmul_eq_mul]
  have hCardB:(Bad.card:ℝ)≤(b:ℝ)^2:=by exact_mod_cast (Finset.card_le_card hBad).trans hCard
  have hM':(lm D.X).real (Gs∩starLeaves D Bad)≤(b:ℝ)^2*(q*W):=
    hM.trans (hS.trans (mul_le_mul_of_nonneg_right hCardB (mul_nonneg hq hW.le)))
  have hD:=actual_subset_class_deficit a D J₀ Bad hBad (G:=Gs)
  rw [show Gs∩starLeaves D J₀=Gs from inter_eq_left.mpr inter_subset_right] at hD
  have hq':q≤7*«λ»+4*«λ»/θ+θ*C:=by
    dsimp [q]
    have hdiv:=div_le_div_of_nonneg_right (show 2*«λ»≤4*«λ» by linarith only [hLambdaArg]) hθ.le
    linarith only [hLambdaArg,hdiv,mul_nonneg hθ.le hC]
  have hq'' :(b:ℝ)^2*q≤1/16:=by
    have hM:=mul_le_mul_of_nonneg_left hq' (sq_nonneg (b:ℝ))
    linarith
  have hbR:1≤(b:ℝ):=by exact_mod_cast (show 1≤b by omega)
  have hLambdaArg':«λ»≤1/16:=by
    have hA:1≤(b:ℝ)^2:=by nlinarith
    have hX:«λ»≤7*«λ»+4*«λ»/θ+θ*C:=by linarith [div_nonneg (mul_nonneg (by norm_num:0≤(4:ℝ)) hLambdaArg) hθ.le,mul_nonneg hθ.le hC]
    have hY:=mul_le_mul_of_nonneg_left hX (by positivity:0≤2*(b:ℝ)^2)
    have hZ:=mul_le_mul_of_nonneg_right (show 2≤2*(b:ℝ)^2 by linarith) hLambdaArg
    linarith
  have hB:starWeight D Bad≤W/2:=by
    have hB₁:=mul_le_mul_of_nonneg_right hq'' hW.le
    have hB₂:=mul_le_mul_of_nonneg_right hLambdaArg' hW.le
    nlinarith only[hD,hDef,hM',hB₁,hB₂,hW.le]
  have hSplit:starWeight D Bad+starWeight D N=W:=by unfold starWeight Bad;exact Finset.sum_sdiff hN
  have hCardN:N.card≤b*b:=by simpa [pow_two] using (Finset.card_le_card hN).trans hCard
  obtain ⟨k,hk,hwide⟩:=actual_choose_wide_neighbour hW D.X N hCardN hb (by unfold starWeight at hSplit hB ⊢;linarith)
  exact ⟨k,hN hk,hwide,(Finset.mem_filter.1 hk).2⟩

end GeneralMultibrot.ActualALMeasuredSelection
