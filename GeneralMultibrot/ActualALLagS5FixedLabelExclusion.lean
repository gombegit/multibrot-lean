/- Exact all-leaf S5 fixed original canonical selection. The true
cell divider and newest physical stage orbit are matched; one
rotation time is available inside the actual all-time good range
for every original label on the fixed chosen class. Source-only. -/
module
public import GeneralMultibrot.ActualALLagS5SameLeafRotation
public import GeneralMultibrot.ActualALOldStarHostCapacity

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualGlobalFlowerWidth
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalJointOpenLift
noncomputable section
open GeneralMultibrot.ActualFixedPortraitTransitive (NextGap)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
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

/-- The actual newest old-star orbit is the SAME physical orbit of
the divider stored in the chosen CellSystem, even when the
CellStateAt.y is a different cyclic phase. -/
theorem actual_AL_newest_star_inner_index (x:↥(M.Z i).X)
    (hx:x.1∈range (fun k:Fin (towerPeriod 1 T'.relative i)=>
      (criticalIter d A.support.a)^[k.val] (M.Z i).y)):
    ∃h:Fin p,x.1=(criticalIter d A.support.a)^[h.val] (M.Z i).cell.y:=by
  let f:=criticalIter d A.support.a
  let r:=towerPeriod 1 T'.relative i
  obtain ⟨k,hk⟩:=hx
  obtain ⟨u,hu⟩:=actual_AL_cell_divider_new_orbit A M i
  let v:ℕ:=r-u.val+k.val
  have hr:0<r:=(M.Z i).per.1
  have hu':u.val<r:=u.isLt
  have hk':k.val<r:=k.isLt
  have hvt:v<r*2:=by dsimp [v];omega
  have hp:r*2≤p:=by
    change r*2≤r*T'.relative i
    exact Nat.mul_le_mul_left _ (T'.bound i).1
  refine ⟨⟨v,hvt.trans_le hp⟩,?_⟩
  change x.1=f^[v] (M.Z i).cell.y
  rw [←hu,←iterate_add_apply]
  have hSum:v+u.val=k.val+r:=by dsimp [v];omega
  rw [hSum,iterate_add_apply,show f^[r] (M.Z i).y=(M.Z i).y from (M.Z i).per.periodic.2]
  exact hk.symm

include Mrect in
/-- Given the SAME fixed original actual F class on one canonical
measured rectangle and its true newest inner star, the actual
neighbor alternative is decided once; otherwise a fixed genuine
rotation time lies in the existing early range and every retained
original leaf of THAT canonical rectangle fails the unique
cross-island gap test there. The finite class mask can now be
charged at one actual time, without a per-leaf selection. -/
theorem actual_AL_S5_fixed_label_exclusion
    (hComplete:∀a':Arc P₀ h₀,2<a'.wid→∃k,a'.Rel M.marked.B.S.S.pos (a k))
    (hBudget:p+(18*m*b^2+3*(p+1)*b^2)≤l)
    {Dsrc:SideDatum P₀ h₀ b}
    (hF:Sum.inl (Quotient.mk (actualSideSetoid P₀ h₀ b) Dsrc)∈Q.F)
    (Ref:LagH1SourceReference A M P U Z C₁ Q.L₀ Q.L₁ Q.J Q.C Dsrc)
    (base:Fin p)
    (hNewest:Ref.x.1∈range (fun k:Fin (towerPeriod 1 T'.relative i)=>
      (criticalIter d A.support.a)^[k.val] (M.Z i).y))
    (kRect:Fin m)(hWhole:Dsrc.arc.Rel M.marked.B.S.S.pos (a kRect))
    (he:(a kRect).e=some Ref.Dmod.arc.e)(hf:(a kRect).f=some Ref.Dmod.arc.f):
    (∃u₀ v₀ u₂ v₂:ℝ,
      NextGap (landingAngles d hd A.support.a Ref.x.1) u₀ v₀∧
      NextGap (landingAngles d hd A.support.a Ref.x.1) u₂ v₂∧u₀<v₀∧v₀≤u₂∧u₂<v₂∧v₂≤u₀+1∧
      cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample Ref.Dmod.arc.e)⊆inside hd A.support.a Ref.x.1 u₀ v₀∧
      cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample Ref.Dmod.arc.f)⊆inside hd A.support.a Ref.x.1 u₂ v₂∧
      (v₀=u₂∨v₂=u₀+1))∨
    (∃t:Fin (l+1),0<t.val∧t.val<p∧(M.Z i).cell.oldPeriod∣t.val∧
      (criticalIter d A.support.a)^[t.val] Ref.x.1=Ref.x.1∧
      t.val+(18*m*b^2+3*(p+1)*b^2)≤l∧
      ∀ell:Fin m×ℝ,ell.1=kRect→∀g:CompleteTimeGoodLeaf A M P Z B D L R₀ ell,
      ∀S:RelativeFineTimeData A M t.val,∀st:I×I,
      let v:=actualSelectedDepthPath A (Nat.lt_succ_iff.1 t.isLt) g.γ g.γmem
      let C:=actualContactGaps (v⁻¹'(⋃j:Fin S.P.m,actualSewnFineHole A M t.val S j))
      st∈C→(∀st'∈C,(¬∃j:Fin S.P.m,v st'.1∈actualSewnFineHole A M t.val S j∧
        v st'.2∈actualSewnFineHole A M t.val S j)→st'=st)→False):=by
  obtain ⟨h,hInner⟩:=actual_AL_newest_star_inner_index A M Ref.x hNewest
  rcases actual_AL_lag_S5_fixed_inner_dichotomy A M P U Z C₁ Q.L₀ Q.L₁ Q.J Q.C hp Q.W Ref base h hInner with hn|hr
  · exact Or.inl hn
  · obtain ⟨s,hs,hsp,hDiv,hFix,F,rotM,R,rot,hE,hF',hR,_,_,hProd,hPin⟩:=hr
    have hEarly:s+(18*m*b^2+3*(p+1)*b^2)≤l:=(Nat.add_le_add_right hsp.le _).trans hBudget
    let t:Fin (l+1):=⟨s,by omega⟩
    refine Or.inr ⟨t,hs,hsp,hDiv,hFix,hEarly,?_⟩
    intro ell hEll g S st v C hst hUnique
    have hWhole':Dsrc.arc.Rel M.marked.B.S.S.pos (a ell.1):=by rwa [hEll]
    have he':(a ell.1).e=some Ref.Dmod.arc.e:=by rwa [hEll]
    have hf':(a ell.1).f=some Ref.Dmod.arc.f:=by rwa [hEll]
    exact actual_AL_S5_same_leaf_rotation_one_piece_impossible A M P Z B U C₁ hp D L R₀ Q Mrect
      hComplete hF Ref t (Nat.lt_succ_iff.1 t.isLt) hEarly F rotM R hE hF' (hR ▸ hProd) hPin
      g hWhole' he' hf' S st hst hUnique

end GeneralMultibrot.ActualALMeasuredSelection
