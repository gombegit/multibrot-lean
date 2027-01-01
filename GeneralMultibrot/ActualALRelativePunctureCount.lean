/- Critical-value census on the actual selected lagged cap.
Only every n-th original iterate can lie in the chosen old
phase. Through the true normalized conjugacy, the physical
punctures are therefore counted by one relative cycle, not
by the absolute period of the original parameter. -/
module
public import GeneralMultibrot.ActualALRelativeLagFineTime
public import GeneralMultibrot.ActualALSewnCriticalCensus
public import GeneralMultibrot.ActualALSewnRegularCover
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Fin.NatCast
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualALSewnCriticalCensus GeneralMultibrot.ActualALSewnRegularCover
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualFineIslandReturnPeriod GeneralMultibrot.ActualFineIslandComponentChain
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2300000
set_option Elab.async false

theorem actual_AL_relative_critical_value_image {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}(G:StageCyclicData T j){V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N:ℕ}(A:PhysicalLagContext G V A₀ N)(t:ℕ):
    let n:=towerPeriod base T.q (j+1)
    A.support.J '' (G.K 0∩criticalValueSet d c (n*t))⊆criticalValueSet d A.support.a t:=by
  intro n z hz
  obtain ⟨v,⟨hv,hCV⟩,rfl⟩:=hz
  obtain ⟨k,hk,hkV⟩:=hCV
  have hn:0<n:=G.per.1
  haveI:NeZero n:=⟨Nat.ne_of_gt hn⟩
  let f:=criticalIter d c
  let g:=criticalIter d A.support.a
  let old:=actualFlower G.R.L
  have hOld:f^[k] 0∈old (((finRotate n:Fin n→Fin n)^[k]) G.center):=
    actual_cycle_iterate_maps (finRotate n) old G.maps k G.center G.centerZero
  have hvOld:v∈old G.center:=by
    change v∈actualFlower G.R.L G.center
    rw[←A.baseCap];exact hv
  have he:((finRotate n:Fin n→Fin n)^[k]) G.center=G.center:=by
    by_contra hne
    have hz:criticalOrbit d c k∈old G.center:=by rw[hkV];exact hvOld
    exact disjoint_left.1 (G.disjoint _ _ hne) hOld hz
  have ht:∀t:ℕ,∀l:Fin n,((finRotate n:Fin n→Fin n)^[t]) l=l+(Nat.cast t:Fin n):=by
    intro t;induction t with
    |zero=>intro l;simp
    |succ t ih=>intro l;rw[iterate_succ_apply',finRotate_apply,ih,Nat.cast_succ,add_assoc]
  rw[ht] at he
  have hZero:(Nat.cast k:Fin n)=0:=add_left_cancel (he.trans (add_zero _).symm)
  have hMod:k%n=0:=by simpa only[Fin.val_natCast,Fin.val_zero] using congrArg Fin.val hZero
  let r:=k/n
  have hkr:k=n*r:=by have h:=Nat.mod_add_div k n;rw[hMod,zero_add] at h;exact h.symm
  have hr:0<r:=by
    apply Nat.pos_of_ne_zero
    intro h₀
    have h₁:1≤k:=hk.1
    rw[hkr,h₀,Nat.mul_zero] at h₁
    exact (Nat.not_succ_le_zero 0) h₁
  have hr':r≤t:=Nat.le_of_mul_le_mul_left (hkr ▸ hk.2) hn
  obtain ⟨_,_,hConj⟩:=A.normalized_iterate
  have hJ:=hConj 0 r 0 A.zero
  change A.support.J (f^[n*r] 0)=g^[r] (A.support.J 0) at hJ
  rw[A.support.zero] at hJ
  refine ⟨r,⟨hr,hr'⟩,?_⟩
  change g^[r] 0=A.support.J v
  rw[←hJ,←hkr]
  exact congrArg A.support.J hkV

theorem actual_AL_relative_sewn_puncture_count {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')(s:ℕ):
    let p:=towerPeriod 1 T'.relative (i+1)
    let t:=s*p
    let C:=fun k=>actualFlower M.packet.Child.L (M.packet.r k)
    ∀U:RelativeFineTimeData A M t,
      punctures U.R⊆(⋃k:Fin p,(A.time.A 0).H '' C k)∧
      ∀k:Fin p,(punctures U.R∩(A.time.A 0).H '' C k).encard≤s:=by
  intro p t C U
  let n:=towerPeriod base T.q (j+1)
  let g:=criticalIter d A.support.a
  let J:=A.support.J
  let L:=(M.S (i+1)).P.L
  let B:=actualFlower L
  have hH:0<A.support.H/(d:ℝ)^N:=div_pos A.support.pos (pow_pos (by positivity) _)
  have hC(z:Fin p):J '' C z=B z:=M.packet.Cimg z
  have hGeo:=actual_state_next_flowers hd (T'.bound (i+1)).1 A.support.ha (M.Z (i+1)).per hH
    (M.S i).P.L L (M.S i).geom (M.S (i+1)).geom (M.Z i).cell M.New M.sub
  have hp:0<p:=(M.Z (i+1)).per.1
  let i₀:Fin p:=⟨0,hp⟩
  have hc:A.support.a∈B i₀:=by
    let q:=T'.relative (i+1)
    let k₀:Fin q:=⟨0,by have:2≤q:=(T'.bound (i+1)).1;omega⟩
    refine mem_iUnion.2 ⟨k₀,?_⟩
    change A.support.a∈(g^[k₀.val*p+i₀.val+1]) '' littleFill L
    simp only[k₀,i₀,Nat.zero_mul,Nat.zero_add,iterate_one]
    exact ⟨0,(M.S (i+1)).geom.zero,criticalIter_zero (by omega) _⟩
  have hBd:Pairwise (Disjoint on B):=fun l r hne=>
    ((M.Z i).cell.disjoint hne).mono (hGeo l).2.2.2.2.2.2 (hGeo r).2.2.2.2.2.2
  have hMove:∀z:Fin p,MapsTo g (B z) (B (finRotate p z)):=actual_flower_forward_rotate L
  have hCycle:=actual_finRotate_full_cycle hp
  have hCv:=actual_AL_relative_critical_value_image G A t
  have hPhys:∀k,C k⊆G.K 0:=M.marked.coarseSub
  constructor
  · rintro w ⟨v,⟨hv,hcv⟩,rfl⟩
    have hz:J v∈criticalValueSet d A.support.a t:=hCv (mem_image_of_mem J ⟨hv,hcv⟩)
    have hB:=actual_cycle_critical_values_union hd A.support.a (finRotate p) B hMove hc (t:=t) hz
    obtain ⟨k,hk⟩:=mem_iUnion.1 hB
    rw[←hC] at hk
    obtain ⟨z,hz,he⟩:=hk
    exact mem_iUnion.2 ⟨k,mem_image_of_mem _ (J.injective he ▸ hz)⟩
  · intro k
    have hSub:punctures U.R∩(A.time.A 0).H '' C k⊆(A.time.A 0).H '' (criticalValueSet d c (n*t)∩C k):=by
      rintro w ⟨⟨v,⟨hv,hcv⟩,rfl⟩,⟨z,hz,he⟩⟩
      exact ⟨v,⟨hcv,(A.time.A 0).H.injective he ▸ hz⟩,rfl⟩
    have hJSub:J '' (criticalValueSet d c (n*t)∩C k)⊆criticalValueSet d A.support.a t∩B k:=by
      rintro _ ⟨v,⟨hv,hvC⟩,rfl⟩
      exact ⟨hCv (mem_image_of_mem _ ⟨hPhys k hvC,hv⟩),hC k ▸ mem_image_of_mem _ hvC⟩
    calc
      _≤((A.time.A 0).H '' (criticalValueSet d c (n*t)∩C k)).encard:=encard_le_encard hSub
      _=(J '' (criticalValueSet d c (n*t)∩C k)).encard:=by rw[(A.time.A 0).H.injective.encard_image,J.injective.encard_image]
      _≤(criticalValueSet d A.support.a t∩B k).encard:=encard_le_encard hJSub
      _≤s:=actual_cycle_critical_values_encard hd A.support.a (finRotate p) B hBd hMove hc hCycle s k

end GeneralMultibrot.ActualALMeasuredSelection
