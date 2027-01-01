/- Same actual two physical period depths and retained original labels. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualALFixedNeighbourSelection
public import GeneralMultibrot.ActualALActualUniqueGapWitness
public import GeneralMultibrot.ActualALRetainedTransverseMass
public import GeneralMultibrot.ActualDLOriginalNoSpiralStageRegistry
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
open GeneralMultibrot.ActualALRetainedTransverseMass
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
local notation "hModel" => M.marked.B.S.h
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


local notation "q₀" => T'.relative (i+1)
local notation "reserve" => 18*m*b^2+3*(p₀+1)*b^2
local notation "Packet" => ActualTimeTestPacket A M P Z B U C₁ hp D Mrect
local notation "TestAt" => fun (t:ℕ)(ht:t≤l)(u:ℕ)=>Packet t ht Q₂ R H1 Good Leaf Wset GC x u

def actualTimeBad {t:ℕ}{ht:t≤l}{u:ℕ}(Tst:TestAt t ht u):Set (Fin m×ℝ):=
  let Reg:=restrictedTimeRegistry A M P Z B U C₁ hp D Mrect t ht Tst.initial Q₂ R H1 Tst.S Good Leaf
    Wset Tst.Bsheet Tst.At Tst.Mid Tst.Ends Tst.Tag GC x
  Tst.Test.corner∪(twice Tst.initial.Lift Gs Reg x.val∪excursion Tst.initial.Lift Gs Reg x.val)

include hd in
/-- Local multiplicative S4 cost at arbitrary allowed
relative time. No absolute period or fixed lag enters. -/
theorem actual_AL_local_cost_mono (u:ℕ)(hu:u≤10*b):
    32*(d:ℝ)*(b:ℝ)*(d:ℝ)^u≤localCost d b:=by
  unfold localCost
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast (show 1≤d by omega)) hu) (by positivity)

/-- Retained measured family is one actual rectangle and one
literal original label set at the short and long full-period
depths. Keep BOTH actual earlier marked systems/towers,
the fixed neighboring star reference, and all original
cross/other-gap witnesses for actual H4. -/
structure ActualTwoDepthSelection (δ K:ℝ) where
  k:Fin m
  memJ:k∈J₀
  Ref:ActualNeighbourReference A M P Z B U C₁ hp D Q₂ R H1 x k
  width:W/(2*(b:ℝ)^2)≤D.X k
  big:6/δ≤D.X k
  relativeWidth:K/(32*(d:ℝ)*(b:ℝ)^2)≤D.X k
  s:ℕ
  div:q₀∣s
  long:3*q₀+10≤s
  short:s<4*q₀+10
  maxTime:4*q₀+10≤10*b
  h₀:p₀≤l
  h₁:s*p₀≤l
  first:TestAt p₀ h₀ 1
  second:TestAt (s*p₀) h₁ s
  Ret:Set (Fin m×ℝ)
  retained:Ret=(Gs∩starLeaves D {k})\
    (actualTimeBad A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf Wset GC x first∪
      actualTimeBad A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf Wset GC x second)
  sub:Ret⊆Gs∩starLeaves D {k}
  mass:(1-δ)*D.X k≤(lm D.X).real Ret
  transverseMass:ENNReal.ofReal ((1-δ)*D.X k)≤volume (transverse Ret k)
  firstGap:∀ell:Ret,Nonempty (ActualTimeUniqueGap A M P Z B U C₁ hp D Mrect p₀ h₀ Q₂ R H1 Good Leaf Wset GC x first
    ⟨ell.val,(sub ell.property).1.1⟩)
  secondGap:∀ell:Ret,Nonempty (ActualTimeUniqueGap A M P Z B U C₁ hp D Mrect (s*p₀) h₁ Q₂ R H1 Good Leaf Wset GC x second
    ⟨ell.val,(sub ell.property).1.1⟩)

/-- Complete actual AL9.3--10 measured choice on the same
globally unspoiled physical inner star. Every nonneighbor is
charged at its OWN fixed class rotation on the same measure.
The two main tests are built at the TRUE full-period depths;
their local exponent is bounded by 10*b. All remaining
large absolute degrees occur only in hCorner, the additive
cutoff paid after choosing the fixed lag. -/
theorem actual_AL_choose_neighbour_two_depths
    (hc:c∈RepellingInfinite d)(hVb:Bornology.IsBounded V)
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hLo:∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF (A.time.A 0).D (fun k=>(A.time.A 0).H ''K_b k) (a i).e,
      (D.q i)⁻¹'O∈𝓝[Bx (D.X i)] (x:ℂ))
    (hw:∀k:Wset,5<(Mrect k.val).M.R.W)
    (hWset:∀k:Fin m,5<(Mrect k).M.R.W→(a k).e≠none→(a k).f≠none→k∈Wset)
    (hHoriz:∀k:Wset,(a k.val).e≠none∧(a k.val).f≠none)
    (hHor:∀ell∈Good,horizontal (fun k=>(a k).e) (fun k=>(a k).f) ell.1)
    (hGood:Good⊆Lv D.X)
    (hComplete:∀a':Arc P₀ hModel,2<a'.wid→∃k,a'.Rel M.marked.B.S.S.pos (a k))
    (hBudget:10*b*p₀+reserve≤l)
    (hNewest:x.val∈range (fun k:Fin (towerPeriod 1 T'.relative i)=>g^[k.val] (M.Z i).y))
    (hNe:∀k l,k≠l→¬(a k).Rel M.marked.B.S.S.pos (a l))
    {K:ℝ}(hK:0<K)(hW:K/(16*(d:ℝ))≤W)
    (hScale:∀j:Fin p₀,1/hModel (some j)≤2*K)
    (hInc:∀e,∑k,incid a k e*D.X k≤1/hModel e)
    {δ:ℝ}(hδ:0<δ)(hδ':δ<1/8)(Par:Parameters d b δ)
    (hDef:W-(lm D.X).real Gs≤Par.«λ»*W)
    (hCorner:∀t≤10*b*p₀,6*(Wset.card:ℝ)*(d:ℝ)^t≤Par.«λ»*W)
    (hBig:6/δ≤K/(16*(d:ℝ))/(2*(b:ℝ)^2)):
    Nonempty (ActualTwoDepthSelection A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf Wset GC x δ K):=by
  classical
  let C:=localCost d b
  have hb₂:2≤b:=(T'.bound (i+1)).1.trans (T'.bound (i+1)).2
  have hb:0<b:=by omega
  have hC:0≤C:=by dsimp[C,localCost];positivity
  have hWp:0<W:=(div_pos hK (by positivity:0<16*(d:ℝ))).trans_le hW
  have h₁₀:1≤10*b:=by omega
  have hpt:p₀≤10*b*p₀:=by simpa using Nat.mul_le_mul_right p₀ h₁₀
  have hBudget':p₀+reserve≤l:=(Nat.add_le_add_right hpt _).trans hBudget
  have hLocal₀:32*(d:ℝ)*(b:ℝ)*(d:ℝ)^1≤C:=actual_AL_local_cost_mono (hd:=hd) (d:=d) (b:=b) 1 h₁₀
  have hSlice:=actual_AL_fixed_neighbour_or_small_slice A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf Wset GC x
    hc hVb hR hLo hw hWset hHoriz hHor hGood hComplete hBudget' hNewest hK hW hScale hInc
    Par.«λpos».le Par.θpos Par.θle hC hDef (fun t ht=>hCorner t (ht.le.trans hpt)) hLocal₀
  obtain ⟨k,hk,hSel,⟨Ref⟩⟩:=actual_AL_wide_neighbour_of_slices A M P Z B U C₁ hp D Q₂ R H1 Good Wset GC x
    hb hWp Par.«λpos».le Par.θpos hC hδ' Par.localLoss hDef hNe hSlice
  obtain ⟨s,hDiv,hLong,hShort,hMax,_⟩:=actual_DL_long_local_time (T'.bound (i+1)).1 (T'.bound (i+1)).2
  have hs:s≤10*b:=hShort.le.trans hMax
  have hsp:s*p₀≤10*b*p₀:=Nat.mul_le_mul_right _ hs
  have hEarly₀:p₀+reserve≤l:=hBudget'
  have hEarly₁:s*p₀+reserve≤l:=(Nat.add_le_add_right hsp _).trans hBudget
  have ht₀:p₀≤l:=by omega
  have ht₁:s*p₀≤l:=by omega
  obtain ⟨jx,hjx⟩:=actual_AL_newest_star_inner_index A M x hNewest
  have hFix₀:g^[p₀] x.val=x.val:=((M.Z i).cell.oldFullReturn _ x.property).1
  have hFixAux:∀v:ℕ,(g^[p₀])^[v] x.val=x.val:=by
    intro v
    induction v with
    | zero=>rfl
    | succ v ih=>rw [iterate_succ_apply',ih,hFix₀]
  have hFix₁:g^[s*p₀] x.val=x.val:=by rw[Nat.mul_comm,iterate_mul,hFixAux]
  obtain ⟨T₀⟩:=actual_AL_actual_time_test_provider A M P Z B U C₁ hp D Mrect p₀ ht₀ Q₂ R H1 Good Leaf Wset GC x
    hc hVb hR hLo hw hWset hHoriz hHor hGood hComplete hEarly₀ jx hjx hFix₀ 1 (by simp)
    hK hW hScale hInc
  obtain ⟨T₁⟩:=actual_AL_actual_time_test_provider A M P Z B U C₁ hp D Mrect (s*p₀) ht₁ Q₂ R H1 Good Leaf Wset GC x
    hc hVb hR hLo hw hWset hHoriz hHor hGood hComplete hEarly₁ jx hjx hFix₁ s le_rfl
    hK hW hScale hInc
  let Bad₀:=actualTimeBad A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf Wset GC x T₀
  let Bad₁:=actualTimeBad A M P Z B U C₁ hp D Mrect Q₂ R H1 Good Leaf Wset GC x T₁
  let Ret:=(Gs∩starLeaves D {k})\(Bad₀∪Bad₁)
  let q:=3*Par.«λ»+2*Par.«λ»/Par.θ+Par.θ*C/2
  have hBad₀:(lm D.X).real Bad₀≤q*W:=
    actual_AL_time_test_loss_bound A M P Z B U C₁ hp D Mrect p₀ ht₀ Q₂ R H1 Good Leaf Wset GC x T₀
      hWp.le Par.«λpos».le Par.θpos Par.θle hC hDef (T₀.cornerMass.trans (hCorner p₀ hpt)) hLocal₀
  have hBad₁:(lm D.X).real Bad₁≤q*W:=
    actual_AL_time_test_loss_bound A M P Z B U C₁ hp D Mrect (s*p₀) ht₁ Q₂ R H1 Good Leaf Wset GC x T₁
      hWp.le Par.«λpos».le Par.θpos Par.θle hC hDef
      (T₁.cornerMass.trans (hCorner _ hsp)) (actual_AL_local_cost_mono (hd:=hd) (d:=d) (b:=b) s hs)
  have hCover:Gs∩starLeaves D {k}⊆Ret∪(Bad₀∪Bad₁):=by
    intro ell he
    by_cases h:ell∈Bad₀∪Bad₁
    · exact Or.inr h
    · exact Or.inl ⟨he,h⟩
  have hMass₀:(lm D.X).real (Gs∩starLeaves D {k})≤(lm D.X).real Ret+(lm D.X).real (Bad₀∪Bad₁):=
    Flow.actual_real_mass_cover (μ:=lm D.X) hCover
  have hMass₁: (lm D.X).real (Bad₀∪Bad₁)≤(lm D.X).real Bad₀+(lm D.X).real Bad₁:=
    Flow.actual_real_mass_cover (μ:=lm D.X) subset_rfl
  have hDefk:=actual_one_class_deficit a D J₀ k hk (G:=Gs)
  rw[show Gs∩starLeaves D J₀=Gs from inter_eq_left.mpr inter_subset_right] at hDefk
  have hWr:W≤(2*(b:ℝ)^2)*D.X k:=by
    simpa[mul_comm] using (div_le_iff₀ (by positivity:0<2*(b:ℝ)^2)).1 hSel
  have hPos:0≤7*Par.«λ»+4*Par.«λ»/Par.θ+Par.θ*C:=by
    have hLambda:=Par.«λpos»
    have hθ:=Par.θpos
    positivity
  have hBound:(7*Par.«λ»+4*Par.«λ»/Par.θ+Par.θ*C)*W≤δ*D.X k:=by
    calc
      _≤(7*Par.«λ»+4*Par.«λ»/Par.θ+Par.θ*C)*(2*(b:ℝ)^2*D.X k):=mul_le_mul_of_nonneg_left hWr hPos
      _=(2*(b:ℝ)^2*(7*Par.«λ»+4*Par.«λ»/Par.θ+Par.θ*C))*D.X k:=by ring
      _≤δ*D.X k:=mul_le_mul_of_nonneg_right Par.localLoss (D.rect.nonneg k)
  have hMass:(1-δ)*D.X k≤(lm D.X).real Ret:=by
    have hTotal:Par.«λ»*W+q*W+q*W≤δ*D.X k:=by
      refine le_trans (le_of_eq ?_) hBound
      dsimp [q]
      ring
    linarith only [hDef,hDefk,hMass₀,hMass₁,hBad₀,hBad₁,hTotal]
  have hSub:Ret⊆Gs∩starLeaves D {k}:=sdiff_subset
  have hTrans:=actual_transverse_lower D.X k (fun ell he=>⟨Finset.mem_singleton.1 (hSub he).2.1,(hSub he).2.2⟩) hMass
  have hR0:K/(16*(d:ℝ))/(2*(b:ℝ)^2)≤D.X k:=(div_le_div_of_nonneg_right hW (by positivity)).trans hSel
  have hR1:K/(32*(d:ℝ)*(b:ℝ)^2)≤D.X k:=by
    have he:K/(16*(d:ℝ))/(2*(b:ℝ)^2)=K/(32*(d:ℝ)*(b:ℝ)^2):=by rw [div_div];congr 1;ring
    exact he ▸ hR0
  refine ⟨⟨k,hk,Ref,hSel,hBig.trans hR0,hR1,s,hDiv,hLong,hShort,hMax,ht₀,ht₁,T₀,T₁,Ret,rfl,hSub,hMass,hTrans.2,?_,?_⟩⟩
  · intro ell
    have he:=hSub ell.property
    have hBad:ell.val∉Bad₀:=fun hz=>ell.property.2 (Or.inl hz)
    apply actual_AL_time_unique_gap_witness A M P Z B U C₁ hp D Mrect p₀ ht₀ Q₂ R H1 Good Leaf Wset GC x T₀ ⟨ell.val,he.1.1⟩ he.1
    · exact fun hz=>hBad (Or.inl hz)
    · exact fun hz=>hBad (Or.inr (Or.inl hz))
    · exact fun hz=>hBad (Or.inr (Or.inr hz))
  · intro ell
    have he:=hSub ell.property
    have hBad:ell.val∉Bad₁:=fun hz=>ell.property.2 (Or.inr hz)
    apply actual_AL_time_unique_gap_witness A M P Z B U C₁ hp D Mrect (s*p₀) ht₁ Q₂ R H1 Good Leaf Wset GC x T₁ ⟨ell.val,he.1.1⟩ he.1
    · exact fun hz=>hBad (Or.inl hz)
    · exact fun hz=>hBad (Or.inr (Or.inl hz))
    · exact fun hz=>hBad (Or.inr (Or.inr hz))

end GeneralMultibrot.ActualALMeasuredSelection
