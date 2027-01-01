/- Actual S5 non-neighbour corollary: the genuine inner-star return
selects both rotated sides and their physical order, then transfers
that exact class to the same analytic measured LagCanonicalGap.
No independent four sides, linked width, or QC width. Source-only. -/
module
public import GeneralMultibrot.ActualALLagS5LiteralWidth
public import GeneralMultibrot.ActualALNonneighbourRotatedSides
public import GeneralMultibrot.ActualALPrescribedHostGapClassification
public import GeneralMultibrot.ActualALSameHostStarExclusion

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAStarDiskSetup
open GeneralMultibrot.ActualPhaseAStarPathClassification GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualCutCellSetup GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualGlobalFlowerWidth
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPhaseAStarAlternation
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.ActualALNonneighbourRotatedSides GeneralMultibrot.ActualALPrescribedHostGapClassification
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualOldAttachmentTransport
noncomputable section
open GeneralMultibrot.ActualFixedPortraitTransitive (NextGap)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4000000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')
    (P:RelativePhysicalMarkGeometry A M)(U:RelativeFineTimeData A M 1)
    (Z:CoarseMarkAtlas A M P)(C₁:ArbitraryTimeFineMarkAtlas A M P 1 U)
    (L₀:LagEmbeddedDisk A 0)(L₁:LagEmbeddedDisk A 1)
    (J:LagH1EndAtlas A M P U Z C₁ L₀ L₁)
    (C:LagChosenModelCutCells A M)

local notation "p"=>towerPeriod 1 T'.relative (i+1)
local notation "Pmod"=>(fun k:Fin p=>J.D₀.model.P (some k))
local notation "hmod"=>(fun k:Fin p=>J.D₀.model.h (some k))
local notation "Psrc"=>(fun k:Fin p=>M.marked.B.S.P (some k))
local notation "hsrc"=>(fun k:Fin p=>M.marked.B.S.h (some k))
local notation "Lm"=>(GeneralMultibrot.ActualGRLocalReturnShrink.MarkedReturnData.L (GeneralMultibrot.ActualALBoundedModelCellTower.ControlledStage.P (M.S (i+1))))
local notation "Hh"=>lagModelHeight A
local notation "S₀"=>(GeneralMultibrot.ActualALBoundedModelCellTower.CellStateAt.cell (M.Z i))
local notation "K₀"=>relativeCoarsePhysical A M

/-- A non-neighbouring actual selected INNER class: the two host
gaps are genuine consecutive physical gaps in one real turn with
both separating arcs nonempty. The actual dynamical successor
theorem, not independent selected ideal marks, constructs the
rotated class and source product bound. -/
theorem actual_AL_lag_S5_nonneighbour_width (hp:3≤p)
    {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))
    {t:ℕ}{D:RelativeFineTimeData A M t}{q:Quotient (actualSideSetoid M.marked.B.S.P M.marked.B.S.h b)}
    {γ:C(I,ℂ)}{i₀ i₁:Fin D.P.m}
    (G:LagCanonicalGap A M P U Z C₁ L₀ L₁ J C a Mrect t D q γ i₀ i₁)(base h:Fin p)
    (hInner:G.Ref.x.1=(criticalIter d A.support.a)^[h.val] (M.Z i).cell.y)
    {u₀ v₀ u₂ v₂:ℝ}
    (hG₀:NextGap (landingAngles d hd A.support.a G.Ref.x.1) u₀ v₀)
    (hG₂:NextGap (landingAngles d hd A.support.a G.Ref.x.1) u₂ v₂)
    (hSep₀:v₀<u₂)(hSep₂:v₂<u₀+1)
    (hK₀:cell d hd A.support.a (M.Z i).X Hh ((M.Z i).cell.sample G.Ref.Dmod.arc.e)⊆inside hd A.support.a G.Ref.x.1 u₀ v₀)
    (hK₂:cell d hd A.support.a (M.Z i).X Hh ((M.Z i).cell.sample G.Ref.Dmod.arc.f)⊆inside hd A.support.a G.Ref.x.1 u₂ v₂):
    ∃s:ℕ,0<s∧s<p∧(M.Z i).cell.oldPeriod∣s∧
      (criticalIter d A.support.a)^[s] G.Ref.x.1=G.Ref.x.1∧
    ∃F:∀k:Fin p,TopologicalEndTransport (Pmod k) (Psrc k) (J.D₀.emb∘A.support.J.symm) (hmod k) (hsrc k),
    ∃rotM:Arc Pmod hmod,∃R:ArcImage F rotM,
    ∃rot:Arc M.marked.B.S.P M.marked.B.S.h,
      rotM.e.val=(G.Ref.Dmod.arc.e.val+s)%p∧rotM.f.val=(G.Ref.Dmod.arc.f.val+s)%p∧
      rot=pushInnerArc R.arc∧rot.e=some rotM.e∧rot.f=some rotM.f∧
      (a G.k).wid*rot.wid≤1∧
      (∀a':Arc Pmod hmod,a'.e=rotM.e→a'.f=rotM.f→∀w:↥(M.Z i).X,ActualS5ModelStarRep Lm S₀ C w a'→a'.Eqv rotM):=by
  obtain ⟨j₀,hj₀⟩:∃k:Fin (C G.Ref.Dmod.arc.e).m,((C G.Ref.Dmod.arc.e).b k:ℂ)=G.Ref.x.1:=by
    rw [G.Ref.modE]; exact G.Ref.host0
  obtain ⟨j₂,hj₂⟩:∃k:Fin (C G.Ref.Dmod.arc.f).m,((C G.Ref.Dmod.arc.f).b k:ℂ)=G.Ref.x.1:=by
    rw [G.Ref.modF]; exact G.Ref.host1
  obtain ⟨s,hs,hsp,hDiv,hFix,o,ho,he₀,he₂,he₁,he₃,u,v,_,_,_,_,_,_,hGap,h01,h12,h23,h30,hInside,_⟩:=
    actual_AL_nonneighbour_rotated_sides hd A.support.ha (lagModelHeight_pos A) Lm (M.S i).geom S₀ C G.Ref.x
      h G.Ref.Dmod.arc.e G.Ref.Dmod.arc.f hInner j₀ j₂ hj₀ hj₂ hG₀ hG₂ hSep₀ hSep₂ hK₀ hK₂
  have hInj:Injective o:=by
    intro k l he
    apply ho
    exact congrArg (fun w=>w.1.1) he
  obtain ⟨F,rotM,R,rot,he,hf,hR,he',hf',hProd,hRotPin⟩:=
    actual_AL_lag_S5_measured_canonical_width A M P U Z C₁ L₀ L₁ J C hp a Mrect G base o hInj
      he₀.symm he₂.symm u v hGap h01 h12 h23 h30 hInside
  exact ⟨s,hs,hsp,hDiv,hFix,F,rotM,R,rot,by rw [he,he₁],by rw [hf,he₃],hR,
    by rw [he];exact he',by rw [hf];exact hf',hProd,hRotPin⟩

/-- No independently assumed angular order on the actual measured
class. Its SAME H1 reference yields distinct actual physical hosts.
Normalize the genuine consecutive gaps: either the *actual* two
hosts are neighbours, or the actual one-position rotate has width
bounded by the SAME analytic canonical rectangle. -/
theorem actual_AL_lag_S5_measured_inner_dichotomy (hp:3≤p)
    (W:LagH1ModelRegistry A M P U Z C₁ L₀ L₁ J)
    {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))
    {t:ℕ}{D:RelativeFineTimeData A M t}{q:Quotient (actualSideSetoid M.marked.B.S.P M.marked.B.S.h b)}
    {γ:C(I,ℂ)}{i₀ i₁:Fin D.P.m}
    (G:LagCanonicalGap A M P U Z C₁ L₀ L₁ J C a Mrect t D q γ i₀ i₁)(base h:Fin p)
    (hInner:G.Ref.x.1=(criticalIter d A.support.a)^[h.val] (M.Z i).cell.y):
    (∃u₀ v₀ u₂ v₂:ℝ,
      NextGap (landingAngles d hd A.support.a G.Ref.x.1) u₀ v₀∧
      NextGap (landingAngles d hd A.support.a G.Ref.x.1) u₂ v₂∧u₀<v₀∧v₀≤u₂∧u₂<v₂∧v₂≤u₀+1∧
      cell d hd A.support.a (M.Z i).X Hh ((M.Z i).cell.sample G.Ref.Dmod.arc.e)⊆inside hd A.support.a G.Ref.x.1 u₀ v₀∧
      cell d hd A.support.a (M.Z i).X Hh ((M.Z i).cell.sample G.Ref.Dmod.arc.f)⊆inside hd A.support.a G.Ref.x.1 u₂ v₂∧
      (v₀=u₂∨v₂=u₀+1))∨
    (∃s:ℕ,0<s∧s<p∧(M.Z i).cell.oldPeriod∣s∧
      (criticalIter d A.support.a)^[s] G.Ref.x.1=G.Ref.x.1∧
    ∃F:∀k:Fin p,TopologicalEndTransport (Pmod k) (Psrc k) (J.D₀.emb∘A.support.J.symm) (hmod k) (hsrc k),
    ∃rotM:Arc Pmod hmod,∃R:ArcImage F rotM,
    ∃rot:Arc M.marked.B.S.P M.marked.B.S.h,
      rotM.e.val=(G.Ref.Dmod.arc.e.val+s)%p∧rotM.f.val=(G.Ref.Dmod.arc.f.val+s)%p∧
      rot=pushInnerArc R.arc∧rot.e=some rotM.e∧rot.f=some rotM.f∧
      (a G.k).wid*rot.wid≤1∧
      (∀a':Arc Pmod hmod,a'.e=rotM.e→a'.f=rotM.f→∀w:↥(M.Z i).X,ActualS5ModelStarRep Lm S₀ C w a'→a'.Eqv rotM)):=by
  have hNe:G.Ref.Dmod.arc.e≠G.Ref.Dmod.arc.f:=by
    rw [G.Ref.modE,G.Ref.modF]
    exact actual_AL_H1_source_reference_distinct_coarse_ends A M P U Z C₁ L₀ L₁ J W C G.Ref
  obtain ⟨j₀,hj₀⟩:∃k:Fin (C G.Ref.Dmod.arc.e).m,((C G.Ref.Dmod.arc.e).b k:ℂ)=G.Ref.x.1:=by
    rw [G.Ref.modE]; exact G.Ref.host0
  obtain ⟨j₂,hj₂⟩:∃k:Fin (C G.Ref.Dmod.arc.f).m,((C G.Ref.Dmod.arc.f).b k:ℂ)=G.Ref.x.1:=by
    rw [G.Ref.modF]; exact G.Ref.host1
  have hFr₀:G.Ref.x.1∈frontier (cell d hd A.support.a (M.Z i).X Hh ((M.Z i).cell.sample G.Ref.Dmod.arc.e)):=
    hj₀ ▸ ((C G.Ref.Dmod.arc.e).b j₀).2.2
  have hFr₂:G.Ref.x.1∈frontier (cell d hd A.support.a (M.Z i).X Hh ((M.Z i).cell.sample G.Ref.Dmod.arc.f)):=
    hj₂ ▸ ((C G.Ref.Dmod.arc.f).b j₂).2.2
  obtain ⟨u₀,v₀,u₂,v₂,hG₀,hG₂,h₀,h₁,h₂,h₃,hK₀,hK₂,hCase⟩:=
    actual_AL_prescribed_host_gap_turn hd A.support.ha (lagModelHeight_pos A) S₀ G.Ref.x
      G.Ref.Dmod.arc.e G.Ref.Dmod.arc.f hNe hFr₀ hFr₂
  rcases hCase with he|he|he
  · exact Or.inl ⟨u₀,v₀,u₂,v₂,hG₀,hG₂,h₀,h₁,h₂,h₃,hK₀,hK₂,Or.inl he⟩
  · exact Or.inl ⟨u₀,v₀,u₂,v₂,hG₀,hG₂,h₀,h₁,h₂,h₃,hK₀,hK₂,Or.inr he⟩
  · exact Or.inr (actual_AL_lag_S5_nonneighbour_width A M P U Z C₁ L₀ L₁ J C hp a Mrect G base h hInner
      hG₀ hG₂ he.1 he.2 hK₀ hK₂)

end GeneralMultibrot.ActualALMeasuredSelection
