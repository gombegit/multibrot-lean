/- Literal raw (zero-inclusive) selected physical leaf and positive second-sewn materialization. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualALActualUniqueGapWitness
public import GeneralMultibrot.ActualDLDoubleSewnSelectedPrefix
public import GeneralMultibrot.ActualDLDoubleSewnUniformSeed
public import GeneralMultibrot.ActualALActualTimeTestLoss
public import GeneralMultibrot.ActualALRotationUniqueLiteralGap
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
open GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLMaximalInitialLift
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
    (time:ℕ)
local notation "p₀" => towerPeriod 1 T'.relative (i+1)
local notation "t" => time
local notation "P₀" => M.marked.B.S.P
local notation "B₀" => A.time.A 0
local notation "Bₛ" => A.time.A t
local notation "B_l" => A.time.A l
local notation "K_b" => relativeCoarsePhysical A M
variable [NeZero (towerPeriod 1 T'.relative (i+1))]
variable (ht:(time)≤l)
    (Q₂:HorizontalInitialData (A.time.A l) (A.time.A 0) (A.time.incAt 0 l (Nat.zero_le _))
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
local notation "Gs" => Set.inter Good (starLeaves D J₀)
local notation "Initial" => HorizontalInitialData Bₛ B₀ (A.time.incAt 0 t (Nat.zero_le _)) K_b
  (fun k=>CanonicalIdeal.Arc.e (a k)) (fun k=>CanonicalIdeal.Arc.f (a k)) (X:=D.X) (q:=D.q)


variable {u:ℕ}(Tst:ActualTimeTestPacket A M P Z B U C₁ hp D Mrect (time) ht Q₂ R H1 Good Leaf Wset GC x u)
local notation "Reg" => restrictedTimeRegistry A M P Z B U C₁ hp D Mrect t ht Tst.initial Q₂ R H1 Tst.S Good Leaf
  Wset Tst.Bsheet Tst.At Tst.Mid Tst.Ends Tst.Tag GC x
local notation "L" => Tst.initial.Lift
local notation "Tag" => Tst.Tag
local notation "At" => Tst.At
local notation "S" => Tst.S
local notation "Kf" => fun j:Fin Tst.S.P.m=>actualSewnFineHole A M t S j
local notation "Bad" => Tst.Test.corner
local notation "Two" => twice L Gs Reg x.val
local notation "Other" => excursion L Gs Reg x.val



variable (ell:Good)(Gst:ActualTimeUniqueGap A M P Z B U C₁ hp D Mrect (time) ht Q₂ R H1 Good Leaf Wset GC x Tst ell)
local notation "v" => actualSelectedDepthPath A ht (GeneralMultibrot.ActualALMeasuredSelection.CompleteTimeGoodLeaf.γ (Leaf ell)) (GeneralMultibrot.ActualALMeasuredSelection.CompleteTimeGoodLeaf.γmem (Leaf ell))
local notation "Jₛ" => A.time.incAt 0 t (Nat.zero_le _)
local notation "Jₗ" => A.time.incAt 0 l (Nat.zero_le _)
local notation "Jₛₗ" => A.time.incAt t l ht

include H1 in
/-- Literal earlier physical endpoints and literal projection of
the same complete original vertical. This remains TRUE for
an essential gap with first contact at zero: no positive
prefix is manufactured before the actual H4 zero exclusion. -/
theorem actual_AL_raw_selected_earlier_leaf
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hEarly:18*m*b^2+3*(p₀+1)*b^2≤l)
    (i₀ i₁:Fin p₀)(he:(a ell.val.1).e=some i₀)(hf:(a ell.val.1).f=some i₁):
    i₀≠i₁∧
    (∀u:I,v u∈(A.time.A t).D)∧
    (∀u∈Ioo (0:I) 1,(Jₛ).G (v u)=D.q ell.val.1 (linePt ell.val.2 (u:ℝ)))∧
    ∃p∈K_b i₀,∃r∈K_b i₁,v 0=(A.time.A t).H p∧v 1=(A.time.A t).H r:=by
  obtain ⟨hne,_,_,h₀,h₁⟩:=MeasuredActualH1Family.whole_distinct A M P Z B U C₁ hp D Q₂.Lift R H1 hEarly (Leaf ell) (Mrect ell.val.1) (hR ell.val.1) i₀ i₁ he hf
  obtain ⟨p,hp,hpEq⟩:=h₀
  obtain ⟨r,hr,hrEq⟩:=h₁
  have hv:∀u:I,v u∈(A.time.A t).D:=fun u=>(A.time.incAt t l ht).maps ((Leaf ell).γmem u)
  have hCap(k:Fin p₀):K_b k⊆G.K t:=(M.marked.coarseSub k).trans (G.nested_caps (Nat.zero_le _))
  have hpO:p∈(A.time.incAt t l ht).O:=(A.time.incAt t l ht).KO (hCap i₀ hp)
  have hrO:r∈(A.time.incAt t l ht).O:=(A.time.incAt t l ht).KO (hCap i₁ hr)
  refine ⟨hne,hv,?_,p,hp,r,hr,?_,?_⟩
  · intro u hu
    change ((Jₛ).G ∘ (A.time.incAt t l ht).G) ((Leaf ell).γ u)=_
    rw [A.time.incAt_comp (Nat.zero_le t) ht ((Leaf ell).γmem u),(Leaf ell).literal u hu]
    exact ((Q₂.Lift ell.val.1).endpoint_maps_eq ((Leaf ell).complete (u:ℝ) hu)).2
  · change (A.time.incAt t l ht).G ((Leaf ell).γ 0)=(A.time.A t).H p
    rw [←hpEq,(A.time.incAt t l ht).phys p hpO]
  · change (A.time.incAt t l ht).G ((Leaf ell).γ 1)=(A.time.A t).H r
    rw [←hrEq,(A.time.incAt t l ht).phys r hrO]

/-- Materialize the literal same selected earlier leaf in the
actual SECOND sewn cap. The positive split is an explicit
input from the still-needed physical H4 zero-exclusion
geometry; it is not inferred from retained mass. The real
prefix, source p, x, s and entire earlier v are all fixed. -/
theorem actual_AL_materialize_positive_prefix
    (hR:∀k,D.R k=(Mrect k).M.R)
    (hLo:∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF (A.time.A 0).D (fun k=>(A.time.A 0).H ''K_b k) (a i).e,
      (D.q i)⁻¹'O∈𝓝[Bx (D.X i)] (x:ℂ))
    (hEarly:18*m*b^2+3*(p₀+1)*b^2≤l)
    (i₀ i₁:Fin p₀)(he:(a ell.val.1).e=some i₀)(hf:(a ell.val.1).f=some i₁)
    (hPositive:0<(Gst.st.1:ℝ))
    {Y Bphys:Set ℂ}(C:FilledEnd Y ((A.time.A t).H ''Bphys))(hBase:K_b i₀⊆Bphys)
    (Seed:PrefixSeed (r:=D.X ell.val.1) (q:=D.q ell.val.1) («B₀»:=K_b i₀) Bₛ B₀ Jₛ C):
    ∃P:SelectedLaggedPrefix Bₛ B₀ Jₛ C Seed,
      P.x=ell.val.2∧P.s=(Gst.st.1:ℝ)∧
      (∀u:ℝ,P.v u=v (Set.projIcc 0 1 zero_le_one u))∧
      Nonempty (LiteralSecondPrefix P):=by
  obtain ⟨hne,hv,hproj,p,hp,r,hr,hpEq,hrEq⟩:=
    actual_AL_raw_selected_earlier_leaf A M P Z B U C₁ hp D Mrect t ht Q₂ R H1 Good Leaf ell
      hR hEarly i₀ i₁ he hf
  let v' :ℝ→ℂ:=fun u=>v (Set.projIcc 0 1 zero_le_one u)
  have hvc:Continuous v':=(v).continuous.comp continuous_projIcc
  have hvm:MapsTo v' (Icc 0 1) (A.time.A t).D:=fun _ _=>hv _
  have hv0:v' 0=(A.time.A t).H p:=by
    change v (Set.projIcc 0 1 zero_le_one 0)=_
    rw [show Set.projIcc 0 1 zero_le_one (0:ℝ)=(0:I) from projIcc_of_mem _ (by norm_num)]
    exact hpEq
  have hproj':∀u∈Ipar,(Jₛ).G (v' u)=targetLeaf (D.q ell.val.1) ell.val.2 u:=by
    intro u hu
    let τ:I:=⟨u,hu.1.le,hu.2.le⟩
    have hτ:Set.projIcc 0 1 zero_le_one u=τ:=projIcc_of_mem _ ⟨hu.1.le,hu.2.le⟩
    change (Jₛ).G (v (Set.projIcc 0 1 zero_le_one u))=_
    rw [hτ]
    exact hproj τ ⟨hu.1,hu.2⟩
  have hs:(Gst.st.1:ℝ)∈Ipar:=⟨hPositive,(show (Gst.st.1:ℝ) < (Gst.st.2:ℝ) from Gst.contact.2.2.1).trans_le Gst.st.2.property.2⟩
  have hx:ell.val.2∈Ioo 0 (D.X ell.val.1):=(Leaf ell).leafMem
  let O:=((Jₛ).G∘C.Q) '' Seed.O
  have hO:IsOpen O:=TauCeti.isOpen_image_of_differentiableOn_of_injOn Seed.openO (Seed.L.fdiff.mono Seed.subO) Seed.injO
  have hKO:(A.time.A 0).H ''K_b i₀⊆O:=by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨C.H ((A.time.A t).H z),Seed.capO (mem_image_of_mem _ (mem_image_of_mem _ hz)),Seed.cap z hz⟩
  have hNbr:O∈𝓝ˢ ((A.time.A 0).H ''K_b i₀):=hO.mem_nhdsSet.mpr hKO
  obtain ⟨η,hη,u,hu,hLow⟩:=actual_AL_uniform_lower_rectangle_collar hx (hLo ell.val.1 ell.val.2 hx O (by rw[he];exact hNbr))
  have hLow':∀x'∈Metric.ball ell.val.2 η,∀u'∈Ioc 0 u,linePt x' u'∈Seed.L.L:=by
    rw[Seed.lowEq]
    exact hLow
  let W:SelectedLaggedPrefix Bₛ B₀ Jₛ C Seed:=
    ⟨ell.val.2,(Gst.st.1:ℝ),hx,hs,p,hp,v',hvc.continuousOn,hvm,hv0,hproj',η,hη,u,hu,hLow'⟩
  exact ⟨W,rfl,rfl,fun _=>rfl,actual_literal_second_prefix W (hBase hp)⟩

end GeneralMultibrot.ActualALMeasuredSelection
