/- Actual S5 rotated class identity on the same analytic source.
Any literal later F reference of the exact rotated endpoint phases
uses the same selected model star and same two-cover ArcImage.
No QC width, no independently chosen source classes. Source-only. -/
module
public import GeneralMultibrot.ActualALLagS5SelectedRotationPhase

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

/-- The actual later H1 proper reference (from the same original F)
has exactly the analytic rotated whole width. Its own physical
star may initially be chosen independently; the universal actual
model pin from the SAME S5 rotation already identifies it by the
two true incidence labels. -/
theorem actual_AL_lag_S5_rotated_reference_width (hp:3≤p)
    (F:∀k:Fin p,TopologicalEndTransport (Pmod k) (Psrc k) (J.D₀.emb∘A.support.J.symm) (hmod k) (hsrc k))
    (rotM:Arc Pmod hmod)(R:ArcImage F rotM)
    (hPin:∀a':Arc Pmod hmod,a'.e=rotM.e→a'.f=rotM.f→∀w:↥(M.Z i).X,
      ActualS5ModelStarRep Lm S₀ C w a'→a'.Eqv rotM)
    {Dsrc:SideDatum M.marked.B.S.P M.marked.B.S.h b}
    (Ref:LagH1SourceReference A M P U Z C₁ L₀ L₁ J C Dsrc)
    (he:Ref.Dmod.arc.e=rotM.e)(hf:Ref.Dmod.arc.f=rotM.f):
    Dsrc.arc.wid=(pushInnerArc R.arc).wid:=by
  have hK(k:Fin p):A.support.J '' K₀ k=actualFlower Lm k:=M.packet.Cimg k
  have hDom:physicalDomain (lagModelDisk A 0) (fun k=>A.support.J '' K₀ k)=flowerComplement Lm Hh:=by
    ext z
    simp [physicalDomain,lagModelDisk,flowerComplement,outer,hK]
  let Hm:Sys (flowerComplement Lm Hh) (fun k:Fin p=>𝓝ˢ (actualFlower Lm k)) Pmod hmod:=by
    rw [←hDom]
    simpa only [hK,physicalDomain] using (lagH1ModelCoarseSys A M P U Z C₁ L₀ L₁ J hp)
  let Hs:=lagH1SourceCoarseSys A M hp
  have h0:Ref.ξm 0∈actualFlower Lm Ref.Dmod.arc.e:=by rw [Ref.modE];exact Ref.model0
  have h1:Ref.ξm 1∈actualFlower Lm Ref.Dmod.arc.f:=by rw [Ref.modF];exact Ref.model1
  have hEq:=hPin Ref.Dmod.arc he hf Ref.x ⟨Ref.ζm,Ref.ξm,h0,h1,Ref.star,Ref.modelTrace⟩
  have hS₀:Dsrc.arc.e=some Ref.D.arc.e:=congrArg (fun a=>a.arc.e) Ref.src.symm
  have hJS:Dsrc.arc.J=Ref.D.arc.J:=congrArg (fun a=>a.arc.J) Ref.src.symm
  let β:ProperIdealPath (hsrc Ref.D.arc.e) 0 (hsrc Ref.D.arc.e) univ Ref.D.arc.J:=
    ⟨Ref.ζs.path,fun r hr=>by dsimp only; rw [←hS₀];exact Ref.ζs.interior r hr,Ref.ζs.start,
      ⟨hJS ▸ Ref.ζs.finish.1,by dsimp only; rw [←hS₀];exact Ref.ζs.finish.2⟩⟩
  have hPhys:∀r∈Ioo (0:I) 1,Psrc Ref.D.arc.e (β.path r)=
      (J.D₀.emb∘A.support.J.symm) (Pmod Ref.Dmod.arc.e (Ref.ζm.path r)):=by
    intro r hr
    change M.marked.B.S.P (some Ref.D.arc.e) (Ref.ζs.path r)=_
    rw [Ref.modelTrace r hr,←hS₀,(Ref.trace r hr).2,(Ref.geom r).2.2.1,(Ref.geom r).1] <;> rfl
  have hSrc:=actual_AL_transferred_literal_pair_eqv Hm Hs F Ref.Dmod.arc rotM R Ref.D.arc hEq Ref.ζm β hPhys
  have hWidth:Ref.D.arc.wid=R.arc.wid:=Arc.Rel.wid Hs GeneralMultibrot.CanonicalQuadIntegral.quadMap (Or.inl hSrc)
  rw [←Ref.src]
  exact hWidth

variable (W:LagH1ModelRegistry A M P U Z C₁ L₀ L₁ J)
    {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))

include W in
/-- Exact contradiction for the actual S5 later one-piece wide
class at the very selected rotation time s. Its original endpoint
island labels are supplied by the same literal leaf contact
propagation. The source island membership of an original point
forces the rotated phase; neither a class equality nor rotation
of the whole open star is presumed. -/
theorem actual_AL_lag_S5_rotated_wide_contradiction (hp:3≤p)
    {D₀:RelativeFineTimeData A M 0}{q₀:Quotient (actualSideSetoid M.marked.B.S.P M.marked.B.S.h b)}
    {γ₀:C(I,ℂ)}{r₀ r₁:Fin D₀.P.m}
    (G₀:LagCanonicalGap A M P U Z C₁ L₀ L₁ J C a Mrect 0 D₀ q₀ γ₀ r₀ r₁)
    (s:ℕ){D₁:RelativeFineTimeData A M s}{q₁:Quotient (actualSideSetoid M.marked.B.S.P M.marked.B.S.h b)}
    {γ₁:C(I,ℂ)}{k₀ k₁:Fin D₁.P.m}
    (G₁:LagCanonicalGap A M P U Z C₁ L₀ L₁ J C a Mrect s D₁ q₁ γ₁ k₀ k₁)
    (hγ₁:∀r,γ₁ r∈(A.time.A s).D)
    (F:∀k:Fin p,TopologicalEndTransport (Pmod k) (Psrc k) (J.D₀.emb∘A.support.J.symm) (hmod k) (hsrc k))
    (rotM:Arc Pmod hmod)(R:ArcImage F rotM)
    (he:rotM.e.val=(G₀.Ref.Dmod.arc.e.val+s)%p)
    (hf:rotM.f.val=(G₀.Ref.Dmod.arc.f.val+s)%p)
    (hProd:(a G₀.k).wid*(pushInnerArc R.arc).wid≤1)
    (hPin:∀a':Arc Pmod hmod,a'.e=rotM.e→a'.f=rotM.f→∀w:↥(M.Z i).X,
      ActualS5ModelStarRep Lm S₀ C w a'→a'.Eqv rotM)
    {z₀ z₁:ℂ}(hz₀:z₀∈actualSewnFineHole A M s D₁ k₀)
    (hz₁:z₁∈actualSewnFineHole A M s D₁ k₁)
    (hCoarse₀:z₀∈(A.time.A s).H '' K₀ G₀.Ref.Dmod.arc.e)
    (hCoarse₁:z₁∈(A.time.A s).H '' K₀ G₀.Ref.Dmod.arc.f):
    False:=by
  have hIdx₀:=actual_AL_rotation_fine_hole_index A M s D₁ k₀ G₀.Ref.Dmod.arc.e hz₀ hCoarse₀
  have hIdx₁:=actual_AL_rotation_fine_hole_index A M s D₁ k₁ G₀.Ref.Dmod.arc.f hz₁ hCoarse₁
  obtain ⟨h₀,h₁⟩:=actual_AL_canonical_gap_literal_phase A M P U Z C₁ L₀ L₁ J C W a Mrect G₁ hγ₁
  have hE:G₁.Ref.Dmod.arc.e=rotM.e:=Fin.ext (by rw [←h₀,hIdx₀,he])
  have hF:G₁.Ref.Dmod.arc.f=rotM.f:=Fin.ext (by rw [←h₁,hIdx₁,hf])
  have hWide₀:5<(a G₀.k).wid:=by rw [(Mrect G₀.k).M.R.wid];exact G₀.wide
  have hWide₁:5<(a G₁.k).wid:=by rw [(Mrect G₁.k).M.R.wid];exact G₁.wide
  have hWidth:=actual_AL_lag_S5_rotated_reference_width A M P U Z C₁ L₀ L₁ J C hp F rotM R hPin G₁.Ref hE hF
  rw [G₁.wholeWidth] at hWidth
  rw [←hWidth] at hProd
  have hm:5*(a G₁.k).wid≤(a G₀.k).wid*(a G₁.k).wid:=mul_le_mul_of_nonneg_right hWide₀.le (by linarith)
  linarith

end GeneralMultibrot.ActualALMeasuredSelection
