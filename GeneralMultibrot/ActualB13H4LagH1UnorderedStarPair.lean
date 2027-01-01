/-  Reversal of genuine ArcImage and the exact same-star
UNORDERED host-pair uniqueness on actual analytic H1 references.
This is needed when the physical returned essential path has
the opposite canonical orientation. -/
module
public import GeneralMultibrot.ActualALLagH1SameStarPair
public import GeneralMultibrot.ActualALCanonicalProperOrientation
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
open GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4000000


def actual_arc_image_reverse {ι:Type*}{P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}
    {E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i)}
    {a:Arc P h}(A:ArcImage E a)(hp:∀i,0<h i)(hk:∀i,0<k i):
    ArcImage E (a.rev hp):=by
  refine ⟨A.R,A.T,A.L.symm,A.nt.symm A.L (hk _),?_⟩
  intro z hz
  have he:=A.sq (a.T' z) (a.L.m' hz)
  rw[a.L.r _ hz] at he
  change A.R ((E a.f).T z) = (E a.e).T (a.T' z)
  rw[←he,A.L.l _ ((E a.e).maps (a.L.m' hz))]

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

theorem actual_AL_lag_H1_same_star_reversed_pair_rel (hp:3≤p)
    (W:LagH1ModelRegistry A M P U Z C₁ L₀ L₁ J)
    {D₀ D₁:SideDatum M.marked.B.S.P M.marked.B.S.h b}
    (R₀:LagH1SourceReference A M P U Z C₁ L₀ L₁ J C D₀)
    (R₁:LagH1SourceReference A M P U Z C₁ L₀ L₁ J C D₁)
    (base:Fin p)(hx:R₀.x=R₁.x)
    (he:R₁.Dmod.arc.e=R₀.Dmod.arc.f)(hf:R₁.Dmod.arc.f=R₀.Dmod.arc.e):
    D₀.arc.Rel M.marked.B.S.S.pos D₁.arc:=by
  have hK(k:Fin p):A.support.J '' K₀ k=actualFlower Lm k:=M.packet.Cimg k
  have hDom:physicalDomain (lagModelDisk A 0) (fun k=>A.support.J '' K₀ k)=flowerComplement Lm Hh:=by
    ext z
    simp [physicalDomain,lagModelDisk,flowerComplement,outer,hK]
  let Hm:Sys (flowerComplement Lm Hh) (fun k:Fin p=>𝓝ˢ (actualFlower Lm k)) Pmod hmod:=by
    rw [←hDom]
    simpa only [physicalDomain,hK] using! (lagH1ModelCoarseSys A M P U Z C₁ L₀ L₁ J hp)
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
  obtain ⟨β,hβ⟩:=actual_AL_reverse_proper_reference_exact Hm R₀.Dmod.arc R₀.ζm
  let ξ:C(I,ℂ):=R₀.ξm.comp ⟨unitInterval.symm,unitInterval.continuous_symm⟩
  have hRev(t:I)(ht:t∈Ioo (0:I) 1):unitInterval.symm t∈Ioo (0:I) 1:=by
    change 0<1-(t:ℝ)∧1-(t:ℝ)<1
    exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hRep₀:ActualS5ModelStarRep Lm S₀ C R₀.x (R₀.Dmod.arc.rev Hm.pos):=by
    refine ⟨β,ξ,?_,?_,?_,?_⟩
    · simpa [ξ,Arc.rev,R₀.modF] using R₀.model1
    · simpa [ξ,Arc.rev,R₀.modE] using R₀.model0
    · exact fun r hr=>R₀.star _ (hRev r hr)
    · intro r hr
      change J.D₀.model.P (some R₀.Dmod.arc.f) (β.path r) = ξ r
      rw[hβ r hr]
      exact R₀.modelTrace _ (hRev r hr)
  have hRep₁:ActualS5ModelStarRep Lm S₀ C R₀.x R₁.Dmod.arc:=
    ⟨R₁.ζm,R₁.ξm,by rw [R₁.modE];exact R₁.model0,by rw [R₁.modF];exact R₁.model1,
      fun r hr=>hx.symm ▸ R₁.star r hr,R₁.modelTrace⟩
  have hEqM:=actual_AL_model_same_star_pair_eqv hd (T'.bound (i+1)).1 A.support.ha (M.Z (i+1)).per
    (lagModelHeight_pos A) (M.S i).P.L Lm (M.S i).geom (M.S (i+1)).geom S₀ M.New M.sub C
    Hm Ext Aend (fun k=>J.D₀.model.refl k) base R₀.x (R₀.Dmod.arc.rev Hm.pos) R₁.Dmod.arc hNe.symm he hf j₁ j₀ hj₁ hj₀ hRep₀ hRep₁
  obtain ⟨F,hFi⟩:=actual_AL_lag_S5_model_to_source_transport A M P U Z C₁ L₀ L₁ J
  have hFib:∀k z,z∈S (hmod k)→∀w∈S (hmod k),Pmod k z=Pmod k w→(F k).T z=(F k).T w→z=w:=
    fun k z hz w hw _ he=>hFi k hz hw he
  obtain ⟨AR⟩:=actual_arc_image_exists Hm Hs F hFib R₀.Dmod.arc
  have hEq₀:=actual_AL_lag_model_reference_arc_image_eqv A M P U Z C₁ L₀ L₁ J C hp F R₀.Dmod.arc AR R₀
    (Arc.Eqv.refl R₀.Dmod.arc)
  let ARrev:=actual_arc_image_reverse AR Hm.pos Hs.pos
  have hEq₁:=actual_AL_lag_model_reference_arc_image_eqv A M P U Z C₁ L₀ L₁ J C hp F
    (R₀.Dmod.arc.rev Hm.pos) ARrev R₁ hEqM.symm
  have hEqS:(R₀.D.arc.rev Hs.pos).Eqv R₁.D.arc:=(hEq₀.rev Hs.pos).trans hEq₁.symm
  obtain ⟨he',hf',n,m,hDeck⟩:=hEqS
  have hRevEq:(D₀.arc.rev M.marked.B.S.S.pos).Eqv D₁.arc:=by
    rw[←R₀.src,←R₁.src]
    exact ⟨congrArg some he',congrArg some hf',n,m,hDeck⟩
  exact Or.inr (by simpa using hRevEq.rev M.marked.B.S.S.pos)

end GeneralMultibrot.ActualALMeasuredSelection
