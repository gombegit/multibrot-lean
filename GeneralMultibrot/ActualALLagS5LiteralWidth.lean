/- Actual S5 width of the SAME original analytic H1 class and
actual rotated class in the SAME lagged original marked system.
The normalized model contributes only actual star geometry and
proper-class equivalence, never analytic width. Source-only. -/
module
public import GeneralMultibrot.ActualALLagS5TopologicalSource
public import GeneralMultibrot.ActualALLagH1CanonicalGap
public import GeneralMultibrot.ActualPhaseAStarAlternation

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

/-- One true H1 reference determines the original exact source
class; four actually alternating old-host sides of that SAME star
then give the actual rotated opposite pair and its analytic
source product ≤1. Retain the exact topological image of the
rotated model class, not merely existence of some narrow arc. -/
theorem actual_AL_lag_S5_literal_width (hp:3≤p)
    {Dsrc:SideDatum M.marked.B.S.P M.marked.B.S.h b}
    (Ref:LagH1SourceReference A M P U Z C₁ L₀ L₁ J C Dsrc)
    {ψ:ℂ→ℂ}
    (hψ:TauCeti.IsNormalizedRiemannMapOn ψ (connectedComponentIn (obstacle (Lnew:=Lm) S₀ C)ᶜ Ref.x.1) Ref.x.1)
    (base:Fin p)
    (o:Fin 4→{a:Σk:Fin p,Fin (C k).m // ((C a.1).b a.2:ℂ)=Ref.x.1})(ho:Injective o)
    (he₀:Ref.Dmod.arc.e=(o 0).1.1)(he₂:Ref.Dmod.arc.f=(o 2).1.1)
    (s:Fin 4→ℝ)(hs:∀i:Fin 4,s i∈Ioo ((C (o i).1.1).r (o i).1.2) ((C (o i).1.1).r ((o i).1.2.val+1)))
    (j:Fin 4→ℂ)(hJ:∀i:Fin 4,Tendsto (ψ∘(C (o i).1.1).R)
      (𝓝[cutSector (C (o i).1.1).h ((C (o i).1.1).r (o i).1.2) ((C (o i).1.1).r ((o i).1.2.val+1))] ((s i:ℂ)*Complex.I)) (𝓝 (j i)))
    (hOrder:∃a b c d:ℝ,phaseAngle a=j 0∧phaseAngle b=j 1∧phaseAngle c=j 2∧phaseAngle d=j 3∧
      a<b∧a<c∧a<d∧b<a+1∧c<a+1∧d<a+1∧((b<c∧c<d)∨(d<c∧c<b))):
    ∃F:∀k:Fin p,TopologicalEndTransport (Pmod k) (Psrc k) (J.D₀.emb∘A.support.J.symm) (hmod k) (hsrc k),
    ∃rotM:Arc Pmod hmod,∃R:ArcImage F rotM,
    ∃rot:Arc M.marked.B.S.P M.marked.B.S.h,
      rotM.e=(o 1).1.1∧rotM.f=(o 3).1.1∧rot=pushInnerArc R.arc∧
      rot.e=some (o 1).1.1∧rot.f=some (o 3).1.1∧Dsrc.arc.wid*rot.wid≤1∧
      (∀a':Arc Pmod hmod,a'.e=rotM.e→a'.f=rotM.f→∀w:↥(M.Z i).X,ActualS5ModelStarRep Lm S₀ C w a'→a'.Eqv rotM):=by
  classical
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
  obtain ⟨F,hFi⟩:=actual_AL_lag_S5_model_to_source_transport A M P U Z C₁ L₀ L₁ J
  let aL:Lift (Pmod (o 0).1.1) (Pmod (o 2).1.1) (hmod (o 0).1.1) (hmod (o 2).1.1)
      Ref.Dmod.arc.T Ref.Dmod.arc.T':=by rw [←he₀,←he₂];exact Ref.Dmod.arc.L
  let aN:Nt (hmod (o 0).1.1) (hmod (o 2).1.1) Ref.Dmod.arc.T:=by rw [←he₀,←he₂];exact Ref.Dmod.arc.N
  let aM:Arc Pmod hmod:=⟨(o 0).1.1,(o 2).1.1,Ref.Dmod.arc.T,Ref.Dmod.arc.T',aL,aN⟩
  have hJM:aM.J=Ref.Dmod.arc.J:=by
    change Jv (hmod (o 0).1.1) (hmod (o 2).1.1) Ref.Dmod.arc.T=Ref.Dmod.arc.J
    rw [←he₀,←he₂];rfl
  let α:ProperIdealPath (hmod (o 0).1.1) 0 (hmod (o 0).1.1) univ aM.J:=
    ⟨Ref.ζm.path,fun r hr=>by rw [←he₀];exact Ref.ζm.interior r hr,Ref.ζm.start,
      ⟨hJM.symm ▸ Ref.ζm.finish.1,by rw [←he₀];exact Ref.ζm.finish.2⟩⟩
  have hS₀:Dsrc.arc.e=some Ref.D.arc.e:=congrArg (fun a=>a.arc.e) Ref.src.symm
  have hJS:Dsrc.arc.J=Ref.D.arc.J:=congrArg (fun a=>a.arc.J) Ref.src.symm
  let β:ProperIdealPath (hsrc Ref.D.arc.e) 0 (hsrc Ref.D.arc.e) univ Ref.D.arc.J:=
    ⟨Ref.ζs.path,fun r hr=>by dsimp only; rw [←hS₀];exact Ref.ζs.interior r hr,Ref.ζs.start,
      ⟨hJS ▸ Ref.ζs.finish.1,by dsimp only; rw [←hS₀];exact Ref.ζs.finish.2⟩⟩
  have hξ0:Ref.ξm 0∈actualFlower Lm (o 0).1.1:=by rw [←he₀,Ref.modE];exact Ref.model0
  have hξ1:Ref.ξm 1∈actualFlower Lm (o 2).1.1:=by rw [←he₂,Ref.modF];exact Ref.model1
  have hTrace:∀r∈Ioo (0:I) 1,Pmod (o 0).1.1 (α.path r)=Ref.ξm r:=by
    intro r hr
    change Pmod (o 0).1.1 (Ref.ζm.path r)=Ref.ξm r
    rw [←he₀];exact Ref.modelTrace r hr
  have hPhys:∀r∈Ioo (0:I) 1,Psrc Ref.D.arc.e (β.path r)=J.D₀.emb (A.support.J.symm (Ref.ξm r)):=by
    intro r hr
    change M.marked.B.S.P (some Ref.D.arc.e) (Ref.ζs.path r)=_
    rw [←hS₀,(Ref.trace r hr).2,(Ref.geom r).2.2.1,(Ref.geom r).1]
  obtain ⟨Tm,Rm,Wm,Ts,Rs,Ws,hSq,_,_,hProd,hRotPin⟩:=actual_AL_source_width_from_four_actual_star_sides hd
    (T'.bound (i+1)).1 A.support.ha (M.Z (i+1)).per (lagModelHeight_pos A)
    (M.S i).P.L Lm (M.S i).geom (M.S (i+1)).geom S₀ M.New M.sub C Hm Ext Aend
    (fun k=>J.D₀.model.refl k) Hs F base (hFi base) Ref.x hψ o ho s hs j hJ hOrder aL aN α
    Ref.ξm hξ0 hξ1 Ref.star hTrace Ref.D.arc β hPhys
  let he:Injective (fun i:Fin 4=>(o i).1.1):=(actual_star_flower_index_injective S₀ C Ref.x).comp ho
  let rotM:=global_pair_arc Hm (Wm 1) (Wm 3) (he.ne (by decide:(1:Fin 4)≠3))
  let rotS:=global_pair_arc Hs (Ws 1) (Ws 3) (he.ne (by decide:(1:Fin 4)≠3))
  have hsquare:=actual_AL_transferred_pair_square Hm Hs F (Wm 1) (Wm 3) (Ws 1) (Ws 3)
    (hSq 1) (hSq 3) (he.ne (by decide:(1:Fin 4)≠3))
  let R:ArcImage F rotM:=⟨rotS.T,rotS.T',rotS.L,rotS.N,hsquare⟩
  let rot:=pushInnerArc rotS
  have hWidth:Dsrc.arc.wid=Ref.D.arc.wid:=congrArg (fun a=>a.arc.wid) Ref.src.symm
  exact ⟨F,rotM,R,rot,rfl,rfl,rfl,rfl,rfl,by rw [hWidth];exact hProd,hRotPin⟩

/-- The ordered TRUE dynamical ray sectors provide the actual
normalized Riemann/ideal arc data internally, by the established
Phase A star alternation theorem. No hypothesized ideal-circle
order or independent source linked class is an input. -/
theorem actual_AL_lag_S5_from_actual_sector_order (hp:3≤p)
    {Dsrc:SideDatum M.marked.B.S.P M.marked.B.S.h b}
    (Ref:LagH1SourceReference A M P U Z C₁ L₀ L₁ J C Dsrc)(base:Fin p)
    (o:Fin 4→{a:Σk:Fin p,Fin (C k).m // ((C a.1).b a.2:ℂ)=Ref.x.1})(ho:Injective o)
    (he₀:Ref.Dmod.arc.e=(o 0).1.1)(he₂:Ref.Dmod.arc.f=(o 2).1.1)
    (u v:Fin 4→ℝ)(hGap:∀i:Fin 4,NextGap (landingAngles d hd A.support.a Ref.x.1) (u i) (v i)∧v i<u i+1)
    (h01:u 0<u 1)(h12:u 1<u 2)(h23:u 2<u 3)(h30:u 3<u 0+1)
    (hInside:∀i:Fin 4,(C (o i).1.1).sector (o i).1.2⊆ActualOldAttachmentTransport.inside hd A.support.a Ref.x.1 (u i) (v i)):
    ∃F:∀k:Fin p,TopologicalEndTransport (Pmod k) (Psrc k) (J.D₀.emb∘A.support.J.symm) (hmod k) (hsrc k),
    ∃rotM:Arc Pmod hmod,∃R:ArcImage F rotM,
    ∃rot:Arc M.marked.B.S.P M.marked.B.S.h,
      rotM.e=(o 1).1.1∧rotM.f=(o 3).1.1∧rot=pushInnerArc R.arc∧
      rot.e=some (o 1).1.1∧rot.f=some (o 3).1.1∧Dsrc.arc.wid*rot.wid≤1∧
      (∀a':Arc Pmod hmod,a'.e=rotM.e→a'.f=rotM.f→∀w:↥(M.Z i).X,ActualS5ModelStarRep Lm S₀ C w a'→a'.Eqv rotM):=by
  obtain ⟨ψ,Jideal,hψ,hJ,_,_,hOrder⟩:=actual_state_four_flower_sides_alternate hd (T'.bound (i+1)).1
    A.support.ha (M.Z (i+1)).per (lagModelHeight_pos A) (M.S i).P.L Lm (M.S i).geom (M.S (i+1)).geom
    S₀ M.New M.sub C Ref.x
  let s:Fin 4→ℝ:=fun i=>((C (o i).1.1).r (o i).1.2+(C (o i).1.1).r ((o i).1.2.val+1))/2
  have hs(i:Fin 4):s i∈Ioo ((C (o i).1.1).r (o i).1.2) ((C (o i).1.1).r ((o i).1.2.val+1)):=by
    have hlt:=(C (o i).1.1).inc _ (o i).1.2.isLt
    unfold s
    exact ⟨by linarith,by linarith⟩
  let j:Fin 4→ℂ:=fun i=>Jideal (o i) (s i)
  have hJL(i:Fin 4):Tendsto (ψ∘(C (o i).1.1).R)
      (𝓝[cutSector (C (o i).1.1).h ((C (o i).1.1).r (o i).1.2) ((C (o i).1.1).r ((o i).1.2.val+1))] ((s i:ℂ)*Complex.I)) (𝓝 (j i)):=
    ((hJ (o i)).2.2.1 (s i) (hs i)).2
  have hO:=hOrder (o 0) (o 1) (o 2) (o 3)
    (ho.ne (by decide:(0:Fin 4)≠1)) (ho.ne (by decide:(0:Fin 4)≠2)) (ho.ne (by decide:(0:Fin 4)≠3))
    (ho.ne (by decide:(1:Fin 4)≠2)) (ho.ne (by decide:(1:Fin 4)≠3)) (ho.ne (by decide:(2:Fin 4)≠3))
    u v hGap h01 h12 h23 h30 (hInside 0) (hInside 1) (hInside 2) (hInside 3)
    (s 0) (hs 0) (s 1) (hs 1) (s 2) (hs 2) (s 3) (hs 3)
  exact actual_AL_lag_S5_literal_width A M P U Z C₁ L₀ L₁ J C hp Ref hψ base o ho he₀ he₂ s hs j hJL hO

/-- The exact original chosen canonical rectangle of a `LagCanonicalGap`
uses the same width as its H1 source Arc via the retained WHOLE
actual Arc.Rel. Consequently the rotated class has the S5 product
bound for that SAME measured canonical rectangle. -/
theorem actual_AL_lag_S5_measured_canonical_width (hp:3≤p)
    {m:ℕ}(a:Fin m→Arc M.marked.B.S.P M.marked.B.S.h)
    (Mrect:∀k,FullMarkedFlower M.marked.B.S.S (a k))
    {t:ℕ}{D:RelativeFineTimeData A M t}{q:Quotient (actualSideSetoid M.marked.B.S.P M.marked.B.S.h b)}
    {γ:C(I,ℂ)}{i₀ i₁:Fin D.P.m}
    (G:LagCanonicalGap A M P U Z C₁ L₀ L₁ J C a Mrect t D q γ i₀ i₁)(base:Fin p)
    (o:Fin 4→{a:Σk:Fin p,Fin (C k).m // ((C a.1).b a.2:ℂ)=G.Ref.x.1})(ho:Injective o)
    (he₀:G.Ref.Dmod.arc.e=(o 0).1.1)(he₂:G.Ref.Dmod.arc.f=(o 2).1.1)
    (u v:Fin 4→ℝ)(hGap:∀i:Fin 4,NextGap (landingAngles d hd A.support.a G.Ref.x.1) (u i) (v i)∧v i<u i+1)
    (h01:u 0<u 1)(h12:u 1<u 2)(h23:u 2<u 3)(h30:u 3<u 0+1)
    (hInside:∀i:Fin 4,(C (o i).1.1).sector (o i).1.2⊆ActualOldAttachmentTransport.inside hd A.support.a G.Ref.x.1 (u i) (v i)):
    ∃F:∀k:Fin p,TopologicalEndTransport (Pmod k) (Psrc k) (J.D₀.emb∘A.support.J.symm) (hmod k) (hsrc k),
    ∃rotM:Arc Pmod hmod,∃R:ArcImage F rotM,
    ∃rot:Arc M.marked.B.S.P M.marked.B.S.h,
      rotM.e=(o 1).1.1∧rotM.f=(o 3).1.1∧rot=pushInnerArc R.arc∧
      rot.e=some (o 1).1.1∧rot.f=some (o 3).1.1∧(a G.k).wid*rot.wid≤1∧
      (∀a':Arc Pmod hmod,a'.e=rotM.e→a'.f=rotM.f→∀w:↥(M.Z i).X,ActualS5ModelStarRep Lm S₀ C w a'→a'.Eqv rotM):=by
  obtain ⟨F,rotM,R,rot,he,hf,hR,he',hf',hProd,hRotPin⟩:=actual_AL_lag_S5_from_actual_sector_order A M P U Z C₁ L₀ L₁ J C hp G.Ref base o ho he₀ he₂ u v hGap h01 h12 h23 h30 hInside
  exact ⟨F,rotM,R,rot,he,hf,hR,he',hf',by rw [←G.wholeWidth];exact hProd,hRotPin⟩

end GeneralMultibrot.ActualALMeasuredSelection
