/- Actual earlier H4 corner pruning on the literal chosen
two-depth raw selected leaves, before any positive prefix.
The retained middle has the exact selected LagSpecific α and
same raw split; no independent analytic middle is chosen. -/
module
public import GeneralMultibrot.ActualB13H4LagSpecific
public import GeneralMultibrot.ActualB13H4LaggedCornerOuterMass
public import GeneralMultibrot.ActualB13LiteralMiddleFromFixedGapPrefixExact
public import GeneralMultibrot.ActualB13SelectedRecordLiteralPrefix
public import GeneralMultibrot.ParameterRaysCore
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function unitInterval MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALBoundedModelCellTower GeneralMultibrot.ActualALNoncircularConstants
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALRetainedTransverseMass
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.CanonicalActualALRealizationStep GeneralMultibrot.ActualALPhysicalCornerMass
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualALWideSheetAtlas
open GeneralMultibrot.CanonicalDeckStrip (UniversalEnd)
open GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.CanonicalQuadCore (S bx_pt)
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.ActualDLLaggedPhysicalRecord
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ParameterRaysCore (ExteriorData)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option autoImplicit false
set_option maxHeartbeats 4800000
local notation "Ipar"=>Ioo (0:ℝ) 1

variable {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    {U:BoundedTower hd E c b}{T:PhysicalTower d hd E c c 1}
    {S:∀n,ControlledStage U n}{M:∀n,ShiftedModelMarkedSystem S n}
    {X:ActualRecordPhysicalProfile T M}{j i:ℕ}{δ:ℝ}{Par:Parameters d b δ}
    (Sel:ActualFixedLagSelectedRecord X j i Par)
local notation "R" => Sel.selection
local notation "p" => towerPeriod 1 Sel.T'.relative (i+1)
local notation "l" => Par.S*p
local notation "k" => Sel.selection.selected.k
local notation "TL" => transverse Sel.selection.selected.Ret k
variable [NeZero (towerPeriod 1 Sel.T'.relative (i+1))]
variable (s:ℕ)(ht:s*(towerPeriod 1 Sel.T'.relative (i+1))≤(Par.S*(towerPeriod 1 Sel.T'.relative (i+1))))
    (Tst:ActualTimeTestPacket Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x s)
    (Gap:∀x:(transverse Sel.selection.selected.Ret Sel.selection.selected.k),ActualTimeUniqueGap Sel.A Sel.Rel Sel.P Sel.Z Sel.B Sel.U₁ Sel.C₁ Sel.hp
      (Sel.selection).D (Sel.selection).Mrect (s*(towerPeriod 1 Sel.T'.relative (i+1))) ht (Sel.selection).initial (Sel.selection).returns (Sel.selection).H1 (Sel.selection).Good (Sel.selection).Leaf (Sel.selection).Wset (Sel.selection).GC (Sel.selection).x Tst
        ⟨((Sel.selection.selected.k),x.val),((Sel.selection).selected.sub x.property).1.1⟩)
    (Lspec:ActualH4LagSpecific Sel s ht Tst Gap)
local notation "b₀" => Sel.selection.a k
local notation "MR" => GeneralMultibrot.CanonicalIdeal.FullMarkedFlower.M (Sel.selection.Mrect k)
local notation "Xf" => actualSewnFineDomain Sel.A Sel.Rel (s*p) Tst.S

def actualH4RawSelectedV (x:TL):ContinuousMap I ℂ:=
  actualSelectedDepthPath Sel.A ht
    ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γ
    ((R).Leaf ⟨(k,x.val),((R).selected.sub x.property).1.1⟩).γmem

theorem actual_H4_selected_raw_retained_middle (hδ:0<δ)(hδ':δ<1/8):
    ∃RetL:Set ℝ,∃hRet:RetL⊆TL,ENNReal.ofReal ((1-2*δ)*((MR).R.W-2))≤volume RetL∧
    ∃MidRaw:∀x:RetL,LiteralLaggedMiddle
      (N:=physicalF (Sel.A.time.A (s*p)).D (actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S))
      (YS:=Xf)
      (v:=fun r:ℝ=>actualH4RawSelectedV Sel s ht ⟨x.val,hRet x.property⟩
        (Set.projIcc 0 1 zero_le_one r))
      Lspec.Cnear MR ((Gap ⟨x.val,hRet x.property⟩).st.1:ℝ),
      ∀x:RetL,(MidRaw x).β=Lspec.α ⟨x.val,hRet x.property⟩∧
      (MidRaw x).t=((Gap ⟨x.val,hRet x.property⟩).st.2:ℝ):=by
  classical
  obtain ⟨hW,hX,hBase,hTL,hMass⟩:=actual_selected_record_original_rectangle Sel hδ hδ'
  let Jt:=Sel.A.time.incAt (s*p) l ht
  let J0:=Sel.A.time.incAt 0 (s*p) (Nat.zero_le _)
  let v:TL→ℝ→ℂ:=fun x r=>actualH4RawSelectedV Sel s ht x (Set.projIcc 0 1 zero_le_one r)
  let st0:TL→ℝ:=fun x=>(Gap x).st.1.val
  let st1:TL→ℝ:=fun x=>(Gap x).st.2.val
  have hvMem:∀x:TL,∀r:ℝ,v x r∈(Sel.A.time.A (s*p)).D:=by
    intro x r
    change actualSelectedDepthPath Sel.A ht _ _ _∈_
    exact actual_AL_selected_depth_path_mem Sel.A ht _ _ _
  have hvProjI:∀x:TL,∀r∈Ipar,J0.G (v x r)=(R).D.q k (linePt x.val r):=by
    intro x r hr
    let ell:(R).Good:=⟨(k,x.val),((R).selected.sub x.property).1.1⟩
    let u:I:=⟨r,hr.1.le,hr.2.le⟩
    have hu: Set.projIcc 0 1 zero_le_one r=u:=projIcc_of_mem _ ⟨hr.1.le,hr.2.le⟩
    change J0.G (actualSelectedDepthPath Sel.A ht ((R).Leaf ell).γ ((R).Leaf ell).γmem (Set.projIcc 0 1 zero_le_one r))=_
    rw [hu]
    change J0.G (Jt.G (((R).Leaf ell).γ u))=_
    refine (Sel.A.time.incAt_comp (Nat.zero_le (s*p)) ht (((R).Leaf ell).γmem u)).trans ?_
    rw [((R).Leaf ell).literal u hr]
    exact (((R).initial.Lift k).endpoint_maps_eq (((R).Leaf ell).complete r hr)).2
  have hvD:∀x:TL,DifferentiableOn ℝ (v x) Ipar:=by
    intro x
    let ell:(R).Good:=⟨(k,x.val),((R).selected.sub x.property).1.1⟩
    let g:ℝ→ℂ:=fun r=>((R).initial.Lift k).endpoint (linePt x.val r)
    have hg:DifferentiableOn ℝ g Ipar:=
      (((R).initial.Lift k).actual_partial_lift_open_holomorphic.2.2.1.restrictScalars ℝ).comp
        (by unfold linePt; fun_prop) (fun r hr=>((R).Leaf ell).complete r hr)
    have gm:MapsTo g Ipar (Sel.A.time.A l).D:=fun r hr=>
      (((R).initial.Lift k).endpoint_maps_eq (((R).Leaf ell).complete r hr)).1
    apply ((Jt.diff.restrictScalars ℝ).comp hg gm).congr
    intro r hr
    let u:I:=⟨r,hr.1.le,hr.2.le⟩
    have hu:Set.projIcc 0 1 zero_le_one r=u:=projIcc_of_mem _ ⟨hr.1.le,hr.2.le⟩
    change v x r=Jt.G (g r)
    change Jt.G (((R).Leaf ell).γ (Set.projIcc 0 1 zero_le_one r))=Jt.G (g r)
    rw [hu,((R).Leaf ell).literal u hr]
  have hST:∀x:TL,0≤st0 x∧st0 x<st1 x∧st1 x≤1:=fun x=>
    ⟨(Gap x).st.1.property.1,(Gap x).contact.2.2.1,(Gap x).st.2.property.2⟩
  have hMid:∀x:TL,∀r∈Ioo (0:I) 1,Tst.S.S.P Lspec.a.e ((Lspec.α x).path r)=
    v x (st0 x+(r:ℝ)*(st1 x-st0 x)):=by
    intro x r hr
    rw [Lspec.raw x r hr]
    change actualH4RawSelectedV Sel s ht x (Icc.convexComb (Gap x).st.1 (Gap x).st.2 r)=_
    change _=actualH4RawSelectedV Sel s ht x (Set.projIcc 0 1 zero_le_one
      (st0 x+(r:ℝ)*(st1 x-st0 x)))
    congr 1
    have he:((Icc.convexComb (Gap x).st.1 (Gap x).st.2 r:I):ℝ)=st0 x+(r:ℝ)*(st1 x-st0 x):=by
      rw[Icc.coe_convexComb];dsimp[st0,st1];ring
    rw [←he,projIcc_of_mem _ (Icc.convexComb (Gap x).st.1 (Gap x).st.2 r).property]
  have hBudget:6≤δ*((MR).R.W-2):=by
    have hBig:=(R).selected.big
    rw [hX] at hBig
    exact (by nlinarith [(div_le_iff₀ hδ).1 hBig])
  obtain ⟨RetL,hRet,hMass',hCorners⟩:=actual_H4_lagged_arbitrary_retained
    Tst.S.S.S Sel.Rel.marked.B.S.S Lspec.a b₀ Lspec.Cnear Lspec.Cfar Lspec.square MR hW
    (by rw [←hX];exact (R).D.rect.hol k) (by rw [←hX];exact (R).D.rect.inj k)
    (Sel.A.time.A (s*p)).Dopen J0.diff J0.regular TL (by simpa [hX] using hTL)
    st0 st1 hST v hvD (fun x r hr=>hvMem x r) hvProjI Lspec.α hMid hδ.le (by linarith) hBudget
    (by simpa [hX] using hMass)
  have hM:∀x:RetL,∃MidRaw:LiteralLaggedMiddle
      (N:=physicalF (Sel.A.time.A (s*p)).D (actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S))
      (YS:=Xf)
      (v:=fun r:ℝ=>actualH4RawSelectedV Sel s ht ⟨x.val,hRet x.property⟩ (Set.projIcc 0 1 zero_le_one r))
      Lspec.Cnear MR ((Gap ⟨x.val,hRet x.property⟩).st.1:ℝ),
      MidRaw.β=Lspec.α ⟨x.val,hRet x.property⟩∧MidRaw.t=((Gap ⟨x.val,hRet x.property⟩).st.2:ℝ):=by
    intro x
    let z:TL:=⟨x.val,hRet x.property⟩
    have hSplit:actualH4RawSelectedV Sel s ht z (Gap z).st.1∉Xf:=by
      intro hY
      exact hY.2 (mem_iUnion.2 ⟨(Gap z).lo,(Gap z).at0⟩)
    exact actual_literal_middle_from_fixed_gap_prefix_exact
      (N:=physicalF (Sel.A.time.A (s*p)).D (actualSewnFineHole Sel.A Sel.Rel (s*p) Tst.S)) Lspec.Cnear MR
      (actualH4RawSelectedV Sel s ht z) (Gap z).st (fun _=>rfl) rfl (Gap z).contact.2.2.1
      hSplit (Lspec.α z) (Lspec.raw z) (hCorners x).1 (hCorners x).2
  choose Mid hMidEq using hM
  exact ⟨RetL,hRet,hMass',Mid,hMidEq⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
