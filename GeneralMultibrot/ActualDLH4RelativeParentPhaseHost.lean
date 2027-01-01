/- Exact physical parent-phase and Jordan host transport from the SAME relative
AL newest-star phase to the SAME original absolute Fat context.
The relative hybrid J is used only on its true filled support.
The absolute Level is only a uniqueness proof comparator for
the old physical phase, and never replaces F or a measured chart. -/
module
public import GeneralMultibrot.ActualDLH4RelativeRootAbsoluteFat
public import GeneralMultibrot.ActualDLStateHostMaterial
public import GeneralMultibrot.ActualDLRelativeSelectedEarlier
public import GeneralMultibrot.ActualALGlobalOuterRoute
public import GeneralMultibrot.ActualDLStageMarkedReturn
@[expose] public section
open Set Function Filter Topology Complex Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualALFixedTailModelTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFinePeriodicDegree
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLStageGeometry
open GeneralMultibrot.ActualDLStageMarkedReturn GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDLStateHostMaterial
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}
    {V:Set ℂ}{A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}
    (A:PhysicalLagContext G V A₀ N){T':BoundedTower hd E A.support.a b}
    (M:RelativeLagModel A i T')

theorem actual_H4_relative_parent_phase_image
    (Gp:StageCyclicData T (j+i))(Gn:StageCyclicData T (j+i+1))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (k:Fin (towerPeriod 1 T'.relative (i+1)))
    (k':Fin (towerPeriod base T.q (j+i+2)))(hk':k'.val=(M.packet.r k).val):
    A.support.J ''(F.C k').K=(criticalIter d A.support.a)^[k.val+1] ''littleFill (M.S i).P.L:=by
  let f:=criticalIter d c
  let g:=criticalIter d A.support.a
  let n:=towerPeriod base T.q (j+1)
  let J:=A.support.J
  let L:=A.support.P.L
  have hImage:J ''littleFill Gp.R.L=littleFill (M.S i).P.L:=by
    rw [(M.S i).fill,M.fill i,Gp.fill]
    rw [show j+1+i=j+i+1 by omega]
  have hInv:MapsTo (f^[n]) (littleFill L) (littleFill L):=fun _ hz=>littleFill_return_invariant L hz
  have hCon:∀t:ℕ,∀z∈littleFill L,J (f^[n*t] z)=g^[t] (J z):=by
    intro t z hz
    rw [iterate_mul]
    induction t with
    | zero=>rfl
    | succ t ih=>
      rw [iterate_succ_apply',iterate_succ_apply']
      rw [A.support.conjugacy _ (littleFill_subset_U L (hInv.iterate t hz)),ih]
  have hSub:littleFill Gp.R.L⊆littleFill L:=by
    intro z hz
    have hJz:J z∈littleFill (M.S i).P.L:=hImage ▸ mem_image_of_mem _ hz
    have hJz':J z∈filledJuliaSet d A.support.a:=littleCycle_subset_filled (Nat.zero_lt_of_lt k.isLt)
      (M.S i).P.L (mem_littleCycle.2 ⟨0,Nat.zero_lt_of_lt k.isLt,J z,hJz,by simp⟩)
    obtain ⟨w,hw,he⟩:=(A.support.image.symm ▸ hJz' : J z∈J ''littleFill L)
    exact (J.injective he) ▸ hw
  have hPhaseEq:k'.val+1=n*(k.val+1):=by rw [hk'];exact M.packet.r_formula k
  erw [F.material k',hPhaseEq]
  apply subset_antisymm
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    rw [hCon _ _ (hSub hz)]
    exact mem_image_of_mem _ (hImage ▸ mem_image_of_mem _ hz)
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨z,hz,he⟩:=(hImage.symm ▸ hu : u∈J ''littleFill Gp.R.L)
    exact ⟨_,mem_image_of_mem _ hz,by rw [hCon _ _ (hSub hz),he]⟩

/-- The actual old host is the physical inverse image of the SAME
relative model Jordan cell. Every old parent material point except
the selected divider is inside, and the divider belongs to the
frontier. No identification with an independently chosen absolute
puzzle cell or its arbitrary vertical truncation. -/
theorem actual_H4_relative_parent_phase_host
    (Gp:StageCyclicData T (j+i))(Gn:StageCyclicData T (j+i+1))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    {x:↥(M.Z i).X}
    (k:Fin (towerPeriod 1 T'.relative (i+1)))
    (hx:x.val=(criticalIter d A.support.a)^[k.val] (M.Z i).cell.y)
    (k':Fin (towerPeriod base T.q (j+i+2)))(hk':k'.val=(M.packet.r k).val)
    (hFat:A.support.J.symm x.val=(F.C k').H.symm F.β)
    (hH:0<lagModelHeight A)
    (hFr:x.val∈frontier (cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample k))):
    let Ω:=A.support.J.symm '' cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample k)
    TauCeti.IsJordanDomain Ω∧(F.C k').K\{(F.C k').H.symm F.β}⊆Ω∧
      (F.C k').H.symm F.β∈frontier Ω:=by
  let U:=cell d hd A.support.a (M.Z i).X (lagModelHeight A) ((M.Z i).cell.sample k)
  let Ω:=A.support.J.symm ''U
  have hU:TauCeti.IsJordanDomain U:=(M.Z i).cell.jordan k
  have hΩ:TauCeti.IsJordanDomain Ω:=by
    refine ⟨A.support.J.symm.isOpenMap _ hU.isOpen,
      hU.isConnected.image _ A.support.J.symm.continuous.continuousOn,
      (hU.isBounded.isCompact_closure.image A.support.J.symm.continuous).isBounded.subset (image_mono subset_closure),?_⟩
    change TauCeti.IsJordanCurve (frontier (A.support.J.symm '' U))
    rw [←A.support.J.symm.image_frontier]
    exact hU.isJordanCurve_frontier.image_homeomorph A.support.J.symm
  have hPhase:=actual_H4_relative_parent_phase_image A M Gp Gn F k k' hk'
  have hPuncture:=actual_state_punctured_phase_in_host hd A.support.ha hH (M.S i).P.L (M.Z i).cell k
  refine ⟨hΩ,?_,?_⟩
  · intro z hz
    have hzModel:A.support.J z∈(criticalIter d A.support.a)^[k.val+1] ''littleFill (M.S i).P.L:=
      hPhase ▸ mem_image_of_mem _ hz.1
    have hzNe:A.support.J z≠x.val:=by
      intro he
      apply hz.2
      have he':z=A.support.J.symm x.val:=by rw [←he,A.support.J.symm_apply_apply]
      exact mem_singleton_iff.2 (he'.trans hFat)
    have hzU:A.support.J z∈U:=hPuncture ⟨hzModel,by rw [←hx];exact hzNe⟩
    exact ⟨_,hzU,A.support.J.symm_apply_apply _⟩
  · rw [←hFat,←A.support.J.symm.image_frontier]
    exact mem_image_of_mem _ hFr

end GeneralMultibrot.ActualALMeasuredSelection
