/- Exact same-star ordered pair class injectivity on the SAME
actual analytic measured source, including returned classes having
no original retained labels. Actual model topology gives Eqv;
reciprocal physical transports preserve exact decks, not QC width.
Source-only. -/
module
public import GeneralMultibrot.ActualALPrescribedHostGapClassification
public import GeneralMultibrot.ActualALNonneighbourRotatedSides
public import GeneralMultibrot.ActualALModelSameStarPair
public import GeneralMultibrot.ActualALLagS5TopologicalSource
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

/-- Exact source two-deck equality of any same given transported
model class. Retains Arc.Eqv instead of just its width. -/
theorem actual_AL_lag_model_reference_arc_image_eqv (hp:3≤p)
    (F:∀k:Fin p,TopologicalEndTransport (Pmod k) (Psrc k) (J.D₀.emb∘A.support.J.symm) (hmod k) (hsrc k))
    (rotM:Arc Pmod hmod)(R:ArcImage F rotM)
    {Dsrc:SideDatum M.marked.B.S.P M.marked.B.S.h b}
    (Ref:LagH1SourceReference A M P U Z C₁ L₀ L₁ J C Dsrc)
    (hEq:Ref.Dmod.arc.Eqv rotM):
    Ref.D.arc.Eqv R.arc:=by
  have hK(k:Fin p):A.support.J '' K₀ k=actualFlower Lm k:=M.packet.Cimg k
  have hDom:physicalDomain (lagModelDisk A 0) (fun k=>A.support.J '' K₀ k)=flowerComplement Lm Hh:=by
    ext z
    simp [physicalDomain,lagModelDisk,flowerComplement,outer,hK]
  let Hm:Sys (flowerComplement Lm Hh) (fun k:Fin p=>𝓝ˢ (actualFlower Lm k)) Pmod hmod:=by
    rw [←hDom]
    simpa only [hK,physicalDomain] using (lagH1ModelCoarseSys A M P U Z C₁ L₀ L₁ J hp)
  let Hs:=lagH1SourceCoarseSys A M hp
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
  exact actual_AL_transferred_literal_pair_eqv Hm Hs F Ref.Dmod.arc rotM R Ref.D.arc hEq Ref.ζm β hPhys

/-- Any two actual H1 references on the SAME x and ordered host pair
represent exactly one analytic source whole class, even if their
literal paths and ordinary endpoint values differ. -/
theorem actual_AL_lag_H1_same_star_pair_eqv (hp:3≤p)
    (W:LagH1ModelRegistry A M P U Z C₁ L₀ L₁ J)
    {D₀ D₁:SideDatum M.marked.B.S.P M.marked.B.S.h b}
    (R₀:LagH1SourceReference A M P U Z C₁ L₀ L₁ J C D₀)
    (R₁:LagH1SourceReference A M P U Z C₁ L₀ L₁ J C D₁)
    (base:Fin p)(hx:R₀.x=R₁.x)
    (he:R₁.Dmod.arc.e=R₀.Dmod.arc.e)(hf:R₁.Dmod.arc.f=R₀.Dmod.arc.f):
    D₀.arc.Eqv D₁.arc:=by
  have hK(k:Fin p):A.support.J '' K₀ k=actualFlower Lm k:=M.packet.Cimg k
  have hDom:physicalDomain (lagModelDisk A 0) (fun k=>A.support.J '' K₀ k)=flowerComplement Lm Hh:=by
    ext z
    simp [physicalDomain,lagModelDisk,flowerComplement,outer,hK]
  let Hm:Sys (flowerComplement Lm Hh) (fun k:Fin p=>𝓝ˢ (actualFlower Lm k)) Pmod hmod:=by
    rw [←hDom]
    simpa only [hK,physicalDomain] using (lagH1ModelCoarseSys A M P U Z C₁ L₀ L₁ J hp)
  let Hs:=lagH1SourceCoarseSys A M hp
  let Ext(k:Fin p):ExteriorPair (actualFlower Lm k) (J.D₀.model.φ k) (J.D₀.model.θ k):=by
    rw [←hK k];exact J.D₀.model.ext k
  let Aend(k:Fin p):UniversalEnd (flowerComplement Lm Hh) (𝓝ˢ (actualFlower Lm k)) (J.D₀.model.θ k) (Pmod k) (hmod k):=by
    rw [←hDom,←hK k];exact J.D₀.model.Uend k
  have hNe:R₀.Dmod.arc.e≠R₀.Dmod.arc.f:=by
    rw [R₀.modE,R₀.modF]
    exact actual_AL_H1_source_reference_distinct_coarse_ends A M P U Z C₁ L₀ L₁ J W C R₀
  obtain ⟨j₀,hj₀⟩:∃k:Fin (C R₀.Dmod.arc.e).m,((C R₀.Dmod.arc.e).b k:ℂ)=R₀.x.1:=by
    rw [R₀.modE]; exact R₀.host0
  obtain ⟨j₁,hj₁⟩:∃k:Fin (C R₀.Dmod.arc.f).m,((C R₀.Dmod.arc.f).b k:ℂ)=R₀.x.1:=by
    rw [R₀.modF]; exact R₀.host1
  have hRep₀:ActualS5ModelStarRep Lm S₀ C R₀.x R₀.Dmod.arc:=
    ⟨R₀.ζm,R₀.ξm,by rw [R₀.modE];exact R₀.model0,by rw [R₀.modF];exact R₀.model1,R₀.star,R₀.modelTrace⟩
  have hRep₁:ActualS5ModelStarRep Lm S₀ C R₀.x R₁.Dmod.arc:=
    ⟨R₁.ζm,R₁.ξm,by rw [R₁.modE];exact R₁.model0,by rw [R₁.modF];exact R₁.model1,
      fun r hr=>hx.symm ▸ R₁.star r hr,R₁.modelTrace⟩
  have hEqM:=actual_AL_model_same_star_pair_eqv hd (T'.bound (i+1)).1 A.support.ha (M.Z (i+1)).per
    (lagModelHeight_pos A) (M.S i).P.L Lm (M.S i).geom (M.S (i+1)).geom S₀ M.New M.sub C
    Hm Ext Aend (fun k=>J.D₀.model.refl k) base R₀.x R₀.Dmod.arc R₁.Dmod.arc hNe he hf j₀ j₁ hj₀ hj₁ hRep₀ hRep₁
  obtain ⟨F,hFi⟩:=actual_AL_lag_S5_model_to_source_transport A M P U Z C₁ L₀ L₁ J
  have hFib:∀k z,z∈S (hmod k)→∀w∈S (hmod k),Pmod k z=Pmod k w→(F k).T z=(F k).T w→z=w:=
    fun k z hz w hw _ he=>hFi k hz hw he
  obtain ⟨AR⟩:=actual_arc_image_exists Hm Hs F hFib R₀.Dmod.arc
  have hEq₀:=actual_AL_lag_model_reference_arc_image_eqv A M P U Z C₁ L₀ L₁ J C hp F R₀.Dmod.arc AR R₀
    (Arc.Eqv.refl R₀.Dmod.arc)
  have hEq₁:=actual_AL_lag_model_reference_arc_image_eqv A M P U Z C₁ L₀ L₁ J C hp F R₀.Dmod.arc AR R₁ hEqM.symm
  obtain ⟨he',hf',n,m,hDeck⟩:=hEq₀.trans hEq₁.symm
  rw [←R₀.src,←R₁.src]
  exact ⟨congrArg some he',congrArg some hf',n,m,hDeck⟩

/-- A genuine nonrepeating canonical whole list has at most one
canonical class per fixed physical star and ordered incident host
pair. No assumption of active original label or positive measured
mass; the exact Arc.Rel and geometric class injection do all work. -/
theorem actual_AL_lag_H1_canonical_star_pair_injective (hp:3≤p)
    (W:LagH1ModelRegistry A M P U Z C₁ L₀ L₁ J)
    {D₀ D₁:SideDatum M.marked.B.S.P M.marked.B.S.h b}
    (R₀:LagH1SourceReference A M P U Z C₁ L₀ L₁ J C D₀)
    (R₁:LagH1SourceReference A M P U Z C₁ L₀ L₁ J C D₁)
    (base:Fin p)(hx:R₀.x=R₁.x)
    (he:R₁.Dmod.arc.e=R₀.Dmod.arc.e)(hf:R₁.Dmod.arc.f=R₀.Dmod.arc.f)
    {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)
    (hneq:∀k l,k≠l→¬(a k).Rel M.marked.B.S.S.pos (a l))
    (k l:Fin m)(hRel₀:D₀.arc.Rel M.marked.B.S.S.pos (a k))
    (hRel₁:D₁.arc.Rel M.marked.B.S.S.pos (a l)):
    k=l:=by
  have hEq:=actual_AL_lag_H1_same_star_pair_eqv A M P U Z C₁ L₀ L₁ J C hp W R₀ R₁ base hx he hf
  have hRel:D₀.arc.Rel M.marked.B.S.S.pos D₁.arc:=Or.inl hEq
  by_contra hne
  exact hneq k l hne (hRel₀.symm.trans (hRel.trans hRel₁))

end GeneralMultibrot.ActualALMeasuredSelection
