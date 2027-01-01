/- Reconstructed same-normalization relative lag model. The exact
physical-to-model flower identity is derived directly from the
actual iterate exponent and chosen child fill, for all residues
including wrap. Fresh kernel verification pending. -/
module
public import GeneralMultibrot.ActualALPhysicalLagContext
public import GeneralMultibrot.ActualALBoundedModelCellTower
public import GeneralMultibrot.ActualPhaseAFlowerGrowth
public import GeneralMultibrot.ActualPhaseAFlowerAnnulus
public import GeneralMultibrot.ActualGRStageZeroAnchors
public import GeneralMultibrot.ActualALRelativeFlowerFull
public import GeneralMultibrot.ActualALPhysicalMarkedEndSystem

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRStageZeroAnchors
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualALFixedTailModelTower GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.ActualGRModelStageRealization
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4000000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N:ℕ}
  (A:PhysicalLagContext G V A₀ N)
  (i:ℕ)(T':BoundedTower hd E A.support.a b)

structure RelativeLagPacket (S:∀l,ControlledStage T' l) where
  Child:MarkedReturnData d ((towerPeriod base T.q (j+1)*towerPeriod 1 T'.relative (i+1))*T'.relative (i+1)) c
  r:Fin (towerPeriod 1 T'.relative (i+1))→Fin (towerPeriod base T.q (j+1)*towerPeriod 1 T'.relative (i+1))
  r_formula:∀k,(r k).val+1=towerPeriod base T.q (j+1)*(k.val+1)
  Cimg:∀k,A.support.J '' actualFlower Child.L (r k)=actualFlower (S (i+1)).P.L k
  Csub:∀k,actualFlower Child.L (r k)⊆G.K 0
  childFill:A.support.J '' littleFill Child.L=littleFill (S (i+1)).P.L

structure RelativeCoarseGeometry {p:ℕ}(C:Fin p→Set ℂ) where
  compact:∀i,IsCompact (C i)
  conn:∀i,IsPreconnected (C i)
  full:∀i,IsPreconnected (C i)ᶜ
  nontrivial:∀i,(C i).Nontrivial
  disjoint:Pairwise (Disjoint on C)

structure RelativeTargetSystem (S:∀l,ControlledStage T' l)(P:RelativeLagPacket A i T' S) where
  S₀:MarkedSystem (A.time.A 0).D (fun k=>(A.time.A 0).H '' actualFlower P.Child.L (P.r k))

def RelativeTargetSystem.S {S:∀l,ControlledStage T' l}{P:RelativeLagPacket A i T' S}
    (B:RelativeTargetSystem A i T' S P):=B.S₀

structure RelativeLagMarks (S:∀l,ControlledStage T' l)(P:RelativeLagPacket A i T' S) where
  coarse:RelativeCoarseGeometry (fun k=>actualFlower P.Child.L (P.r k))
  coarseSub:∀k,actualFlower P.Child.L (P.r k)⊆G.K 0
  cv:∀k t,Disjoint (G.Y V k) (criticalValueSet d c t)
  B:RelativeTargetSystem A i T' S P

structure RelativeLagModel where
  relative:T'.relative=(fun l=>T.q ((j+1)+l))
  fill:∀l,T'.zero l=A.support.J '' sourceZero T ((j+1)+l)
  S:∀l,ControlledStage T' l
  Z:∀l,CellStateAt S (A.support.H/(d:ℝ)^N) l
  X0:(Z 0).X={(Z 0).y}
  Xstep:∀l,(Z (l+1)).X=(Z l).X∪range (fun k:Fin (towerPeriod 1 T'.relative (l+1))=>(criticalIter d A.support.a)^[k.val] (Z (l+1)).y)
  New:CellSystem hd A.support.a (A.support.H/(d:ℝ)^N) (S (i+1)).P.L
    ((Z i).X∪range (fun k:Fin (towerPeriod 1 T'.relative (i+1))=>(criticalIter d A.support.a)^[k.val] (Z (i+1)).y))
  sub:littleFill (S (i+1)).P.L⊆littleFill (S i).P.L
  packet:RelativeLagPacket A i T' S
  marked:RelativeLagMarks A i T' S packet
  pPos:2≤towerPeriod 1 T'.relative (i+1)

private theorem cast_stage_child_survivor_eq {d p q q':ℕ}{hd:2≤d}{E:ExteriorData d}{c a:ℂ}
    (h:q=q')(S:Stage hd E a p q):
    stageZeroSurvivor (show Stage hd E a p q' from h ▸ S) c=stageZeroSurvivor S c:=by
  cases h
  rfl

theorem actual_AL_relative_lag_model
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)(hb:∀l,T.q l≤b):
    ∃T':BoundedTower hd E A.support.a b,Nonempty (RelativeLagModel A i T'):=by
  classical
  let n:=towerPeriod base T.q (j+1)
  let J:=A.support.J
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let g:=criticalIter d A.support.a
  have hNest:sourceZero T (j+1)⊆littleFill A.support.P.L:=A.support.fill.symm ▸ actual_arbitrary_base_zero_nested hE T (Nat.le_succ j)
  obtain ⟨T',hRel,hPer,hFill⟩:=actual_AL_fixed_tail_model T hE hc hb (j+1) A.support.P G.per.1 hNest
    A.support.ha J A.support.zero A.support.conjugacy A.support.image
  let p:=towerPeriod 1 T'.relative (i+1)
  let q:=T'.relative (i+1)
  have hH:0<A.support.H/(d:ℝ)^N:=div_pos A.support.pos (pow_pos (by positivity) _)
  obtain ⟨S,Z,hX0,hXnext⟩:=actual_bounded_model_cell_tower T' hE A.support.ha hH
  let New:CellSystem hd A.support.a (A.support.H/(d:ℝ)^N) (S (i+1)).P.L
    ((Z i).X∪range (fun k:Fin p=>g^[k.val] (Z (i+1)).y)):=hXnext i ▸ (Z (i+1)).cell
  have hSub:littleFill (S (i+1)).P.L⊆littleFill (S i).P.L:=by
    rw [(S (i+1)).fill,(S i).fill]
    exact T'.zero_nested hE (Nat.le_succ i)
  have hp:0<p:=(Z (i+1)).per.1
  have hp2:2≤p:=by
    unfold p
    rw [towerPeriod]
    have hp0:0<towerPeriod 1 T'.relative i:=(Z i).per.1
    have hq:2≤T'.relative i:=(T'.bound i).1
    simpa using Nat.mul_le_mul (show 1≤towerPeriod 1 T'.relative i by omega) hq
  let l:ℕ:=(j+1)+(i+1)
  have hPeriod:towerPeriod base T.q l=n*p:=by
    dsimp [l,n,p]
    rw [hRel,towerPeriod_factor,actual_tower_period_shift]
  have hQ:T.q l=q:=by simp [l,q,hRel]
  let Ch:Stage hd E c (n*p) q:=hQ ▸ (hPeriod ▸ (T.stage l).S)
  obtain ⟨Child,hChild,x,hx,hExact,α,β,hα,hβ,hAB,hAP,hAM⟩:=actual_stage_zero_return_divider hd E hE Ch
  have hChildEq:littleFill Child.L=sourceZero T l:=by
    rw [hChild]
    change stageZeroSurvivor (hQ ▸ (hPeriod ▸ (T.stage l).S):Stage hd E c (n*p) q) c=_
    rw [cast_stage_child_survivor_eq,stage_cast_parent_survivor_eq]
    rfl
  have hChildImg:J '' littleFill Child.L=littleFill (S (i+1)).P.L:=by
    rw [hChildEq,(S (i+1)).fill,hFill (i+1)]
    rfl
  have hn:0<n:=G.per.1
  let r:Fin p→Fin (n*p):=fun k=>⟨n*(k.val+1)-1,by
    have h0:0<n*(k.val+1):=Nat.mul_pos hn (by omega)
    have hLe:n*(k.val+1)≤n*p:=Nat.mul_le_mul_left n (by omega)
    omega⟩
  have hr(k:Fin p):(r k).val+1=n*(k.val+1):=by dsimp [r];have :=Nat.mul_pos hn (show 0<k.val+1 by omega);omega
  have hCore:littleFill Child.L⊆G.K 0:=by
    rw [hChildEq,G.baseCap,G.centerEq]
    have hZ:sourceZero T l⊆sourceZero T (j+1):=actual_arbitrary_base_zero_nested hE T (by dsimp [l];omega)
    have hB:sourceZero T (j+1)⊆sourceFlower T (j+1) 0:=by
      intro v hv
      exact mem_iUnion₂.mpr ⟨0,Finset.mem_range.mpr (by have:2≤T.q (j+1):=(T.stage (j+1)).S.q_ge;omega),v,hv,by simp⟩
    exact hZ.trans hB
  have hBase:MapsTo F (G.K 0) (G.K 0):=by
    rw [G.baseCap,G.centerEq]
    exact GeneralMultibrot.ActualALStageBushDynamics.actual_stage_flower_return_invariant T hE (j+1) 0
  obtain ⟨_,_,hConj⟩:=A.normalized_iterate
  let C:Fin p→Set ℂ:=fun k=>actualFlower Child.L (r k)
  have hExp(k:Fin p)(z:Fin q):z.val*(n*p)+(r k).val+1=n*(z.val*p+k.val+1):=by
    rw [show z.val*(n*p)+(r k).val+1=z.val*(n*p)+((r k).val+1) by omega,hr]
    ring
  have hCsub:∀k,C k⊆G.K 0:=by
    intro k v hv
    obtain ⟨z,w,hw,rfl⟩:=mem_iUnion.mp hv
    change ((criticalIter d c)^[z.val*(n*p)+(r k).val+1]) w∈G.K 0
    rw [hExp,iterate_mul]
    exact (hBase.iterate _) (hCore hw)
  have hCimg:∀k,J '' C k=actualFlower (S (i+1)).P.L k:=by
    intro k
    ext v;constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨z,w,hw,rfl⟩:=mem_iUnion.mp hu
      refine mem_iUnion.mpr ⟨z,J w,hChildImg ▸ mem_image_of_mem _ hw,?_⟩
      change g^[z.val*p+k.val+1] (J w)=J ((criticalIter d c)^[z.val*(n*p)+(r k).val+1] w)
      rw [hExp,hConj 0 _ _ (hCore hw)]
    · intro hv
      obtain ⟨z,w,hw,he⟩:=mem_iUnion.mp hv
      obtain ⟨u,hu,he'⟩:=hChildImg.symm ▸ hw
      refine ⟨(criticalIter d c)^[z.val*(n*p)+(r k).val+1] u,mem_iUnion.mpr ⟨z,u,hu,rfl⟩,?_⟩
      rw [hExp,hConj 0 _ _ (hCore hu),he',he]
  let pack:RelativeLagPacket A i T' S:=⟨Child,r,hr,hCimg,hCsub,hChildImg⟩
  have hGeo:=actual_state_next_flowers hd (T'.bound (i+1)).1 A.support.ha (Z (i+1)).per hH
    (S i).P.L (S (i+1)).P.L (S i).geom (S (i+1)).geom (Z i).cell New hSub
  have hFull:=actual_state_next_flower_full hd (T'.bound (i+1)).1 A.support.ha (Z (i+1)).per
    (S i).P.L (S (i+1)).P.L (S i).geom (S (i+1)).geom (Z i).cell New hSub
  have hSymm(k:Fin p):C k=J.symm '' actualFlower (S (i+1)).P.L k:=by
    rw [←hCimg,image_image]
    simp
  have hDis:Pairwise (Disjoint on C):=by
    intro l r hne
    apply disjoint_left.2
    intro z hz hz'
    exact disjoint_left.1 ((Z i).cell.disjoint hne)
      ((hGeo l).2.2.2.2.2.2 (hCimg l ▸ mem_image_of_mem _ hz))
      ((hGeo r).2.2.2.2.2.2 (hCimg r ▸ mem_image_of_mem _ hz'))
  have hCV:∀k t,Disjoint (G.Y V k) (criticalValueSet d c t):=by
    intro k t
    apply disjoint_left.2
    intro z hz hz'
    obtain ⟨r,hr,hrz⟩:=hz'
    obtain ⟨a,ha⟩:=G.cv
    have hC:(criticalIter d c)^[r-1] c∈⋃u,actualFlower G.R.L u:=
      mem_iUnion.mpr ⟨_,actual_cycle_iterate_maps (finRotate n) (actualFlower G.R.L) G.maps (r-1) a ha⟩
    have hR:(criticalIter d c)^[r-1] c=z:=by
      change (criticalIter d c)^[r] 0 = z at hrz
      rw [←show (r-1).succ = r from Nat.sub_add_cancel hr.1, iterate_succ_apply,
        criticalIter_zero (by omega : 0 < d)] at hrz
      exact hrz
    rw [hR] at hC
    obtain ⟨a,ha⟩:=mem_iUnion.mp hC
    exact hz.2 (mem_iUnion.mpr ⟨_,actual_cycle_iterate_maps (finRotate n) (actualFlower G.R.L) G.maps (n*k) a ha⟩)
  let coarse:RelativeCoarseGeometry C:=⟨fun k=>by rw [hSymm];exact (hGeo k).1.image J.symm.continuous,
    fun k=>by rw [hSymm];exact (hGeo k).2.1.image _ J.symm.continuous.continuousOn,
    fun k=>by rw [hSymm,←J.symm.image_compl];exact (hFull k).1.image _ J.symm.continuous.continuousOn,
    fun k=>by rw [hSymm];exact (hFull k).2.image J.symm.injective,hDis⟩
  let A₁:=A.time.A 0
  let D:Fin p→Set ℂ:=fun k=>A₁.H '' C k
  have hDsub:∀k,D k⊆A₁.D:=fun k=>((image_mono (hCsub k)).trans A₁.HC.le).trans A₁.CD
  have hDc:∀k,IsCompact (D k):=fun k=>(coarse.compact k).image A₁.H.continuous
  have hDd:Pairwise (Disjoint on D):=fun l r hne=>Set.disjoint_image_of_injective A₁.H.injective (coarse.disjoint hne)
  have hDH:PhysicalHoles A₁.D D:=⟨hp2,A₁.Dopen,hDc,hDsub,hDd⟩
  obtain ⟨B⟩:=actual_AL_physical_marked_end_system hDH A₁.Dbounded A₁.Dsimply
    (fun k=>(coarse.conn k).image _ A₁.H.continuous.continuousOn)
    (fun k=>by change IsPreconnected (A₁.H '' C k)ᶜ;rw [←A₁.H.image_compl];exact (coarse.full k).image _ A₁.H.continuous.continuousOn)
    (fun k=>(coarse.nontrivial k).image A₁.H.injective)
  let marked:RelativeLagMarks A i T' S pack:=⟨coarse,hCsub,hCV,⟨B⟩⟩
  exact ⟨T',⟨⟨hRel,hFill,S,Z,hX0,hXnext,New,hSub,pack,marked,hp2⟩⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
