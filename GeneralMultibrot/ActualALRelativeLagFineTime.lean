/- Reconstructed actual relative fine-time data. Same selected physical
filled caps, same normalized model and same actual finite all-component
palette; genuine whole regular covering plus all marked peripheral
cover isomorphisms. Pending kernel check. -/
module
public import GeneralMultibrot.ActualALRelativeLagModel
public import GeneralMultibrot.ActualALFineTimePalette
public import GeneralMultibrot.ActualDLSewnFineIslandCover
public import GeneralMultibrot.ActualFineReturnPeripheralDegree
public import GeneralMultibrot.CanonicalActualALCoverPinning
public import GeneralMultibrot.CanonicalActualPeripheralCoverLift
public import GeneralMultibrot.ActualPrimitiveFactorCoverChain
public import GeneralMultibrot.ActualFilledPairChildCycle
public import GeneralMultibrot.ActualPhysicalFilledEndFamily

@[expose] public section
open Set Filter Topology Complex Function Fin.NatCast
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualFineIslandReturnPeriod GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualDLSewnFineIslandCover GeneralMultibrot.ActualFineReturnPeripheralDegree
open GeneralMultibrot.ActualPrimitiveFiniteCoverFactorProper GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualPhysicalFilledEndFamily
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4000000

theorem actual_AL_relative_cv_image_for_cover {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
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

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')

theorem actual_AL_relative_retains_critical_values (t:ℕ):
    G.K 0∩criticalValueSet d c (towerPeriod base T.q (j+1)*t)⊆⋃k,actualFlower M.packet.Child.L (M.packet.r k):=by
  let p:=towerPeriod 1 T'.relative (i+1)
  let C:=fun k=>actualFlower M.packet.Child.L (M.packet.r k)
  let B:=actualFlower (M.S (i+1)).P.L
  let g:=criticalIter d A.support.a
  let J:=A.support.J
  let i₀:Fin p:=⟨0,by have:=M.pPos;omega⟩
  have hCrit:A.support.a∈B i₀:=by
    let q:=T'.relative (i+1)
    let k₀:Fin q:=⟨0,by have:2≤q:=(T'.bound (i+1)).1;omega⟩
    refine mem_iUnion.2 ⟨k₀,?_⟩
    change A.support.a∈(g^[k₀.val*p+i₀.val+1]) '' littleFill (M.S (i+1)).P.L
    simp only [k₀,i₀,Nat.zero_mul,Nat.zero_add,iterate_one]
    exact ⟨0,(M.S (i+1)).geom.zero,criticalIter_zero (by omega) _⟩
  have hMove:∀k:Fin p,MapsTo g (B k) (B (finRotate p k)):=actual_flower_forward_rotate (M.S (i+1)).P.L
  intro z hz
  have hCv:=actual_AL_relative_cv_image_for_cover G A t (mem_image_of_mem J hz)
  obtain ⟨r,hr,he⟩:=hCv
  have hR:g^[r-1] A.support.a=J z:=by
    rw [←criticalIter_zero (by omega:0<d) A.support.a,←iterate_succ_apply,show (r-1).succ=r from Nat.sub_add_cancel hr.1]
    exact he
  have hM:g^[r-1] A.support.a∈B (((finRotate p:Fin p→Fin p)^[r-1]) i₀):=
    actual_cycle_iterate_maps (finRotate p) B hMove (r-1) i₀ hCrit
  let k:=((finRotate p:Fin p→Fin p)^[r-1]) i₀
  have hJ:J z∈B k:=hR ▸ hM
  unfold B at hJ
  rw [←M.packet.Cimg k] at hJ
  obtain ⟨w,hw,he'⟩ := hJ
  exact mem_iUnion.mpr ⟨k,J.injective he' ▸ hw⟩

structure RelativeFineTimeData (t:ℕ) where
  P:FineTimePalette (a:=A.support.a) hd A.time A.support.J (fun k=>actualFlower M.packet.Child.L (M.packet.r k)) t t
  R:MarkedReturn (A.time.A t) (A.time.A 0) ((criticalIter d c)^[towerPeriod base T.q (j+1)*t]) (d^t)
  S:MarkedSystem (A.time.A t).D (fun k=>(A.time.A t).H '' P.D k)
  L:∀k,MarkedCoverIso (S.P (some k)) (M.marked.B.S.P (some (P.index k))) R.G
    (S.h (some k)) (M.marked.B.S.h (some (P.index k)))
  f:MapsTo R.G (physicalDomain (A.time.A t).D (fun k=>(A.time.A t).H '' P.D k))
    (physicalDomain (A.time.A 0).D (fun k=>(A.time.A 0).H '' actualFlower M.packet.Child.L (M.packet.r k)))
  cover:IsCoveringMap f.restrict
  reg:∀z∈physicalDomain (A.time.A t).D (fun k=>(A.time.A t).H '' P.D k),deriv R.G z≠0
  proper:IsProperMap f.restrict
  fibers:∀w∈physicalDomain (A.time.A 0).D (fun k=>(A.time.A 0).H '' actualFlower M.packet.Child.L (M.packet.r k)),
    {z:ℂ|z∈physicalDomain (A.time.A t).D (fun k=>(A.time.A t).H '' P.D k)∧R.G z=w}.Finite∧
      {z:ℂ|z∈physicalDomain (A.time.A t).D (fun k=>(A.time.A t).H '' P.D k)∧R.G z=w}.ncard=d^t
  ends:∀k,FilledEnd (physicalDomain (A.time.A t).D (fun k=>(A.time.A t).H '' P.D k)) ((A.time.A t).H '' P.D k)

/-- Exact actual fine-time geometry, including its complete local
marked-strip return atlas. -/
theorem actual_AL_relative_lag_fine_time (t:ℕ):Nonempty (RelativeFineTimeData A M t):=by
  classical
  let C:=fun k=>actualFlower M.packet.Child.L (M.packet.r k)
  let n:=towerPeriod base T.q (j+1)
  obtain ⟨hSub,hImage,hConj⟩:=A.normalized_iterate
  obtain ⟨P⟩:=actual_AL_fine_time_palette A.time A.support.J C t t M.pPos M.marked.coarseSub
    M.marked.coarse.compact M.marked.coarse.conn M.marked.coarse.full M.marked.coarse.nontrivial M.marked.coarse.disjoint
    (hImage t).symm.le (hConj t t)
  let A₁:=A.time.A t
  let B:=A.time.A 0
  let R:MarkedReturn A₁ B ((criticalIter d c)^[n*t]) (d^t):=by
    have h := A.time.ret 0 t
    rw [Nat.zero_add] at h
    rw [Nat.mul_comm n t]
    exact h
  let D:=fun k=>A₁.H '' P.D k
  let K:=fun k=>B.H '' C k
  let X:=physicalDomain A₁.D D
  let Y:=physicalDomain B.D K
  have hDsub:∀k,D k⊆A₁.D:=fun k=>((image_mono (P.sub k)).trans A₁.HC.le).trans A₁.CD
  have hDc:∀k,IsCompact (D k):=fun k=>(P.compact k).image A₁.H.continuous
  have hDconn:∀k,IsPreconnected (D k):=fun k=>(P.conn k).image _ A₁.H.continuous.continuousOn
  have hDf:∀k,IsPreconnected (D k)ᶜ:=by
    intro k;change IsPreconnected (A₁.H '' P.D k)ᶜ
    rw [←A₁.H.image_compl];exact (P.full k).image _ A₁.H.continuous.continuousOn
  have hDn:∀k,(D k).Nontrivial:=fun k=>(P.nontrivial k).image A₁.H.injective
  have hDd:Pairwise (Disjoint on D):=fun l r hne=>Set.disjoint_image_of_injective A₁.H.injective (P.disjoint hne)
  let hDH:PhysicalHoles A₁.D D:=⟨P.count,A₁.Dopen,hDc,hDsub,fun _ _ h=>hDd h⟩
  obtain ⟨S⟩:=actual_AL_physical_marked_end_system hDH A₁.Dbounded A₁.Dsimply hDconn hDf hDn
  have hYo:IsOpen Y:=B.Dopen.sdiff (isCompact_iUnion fun k=>(M.marked.coarse.compact k).image B.H.continuous).isClosed
  have hYn:Y.Nonempty:=by
    let z:ℂ:=(M.marked.B.S.h none/2:ℝ)*I
    have hz:z∈CanonicalQuadCore.S (M.marked.B.S.h none):=by
      simpa [z,CanonicalQuadCore.S] using And.intro (half_pos (M.marked.B.S.S.pos none)) (half_lt_self (M.marked.B.S.S.pos none))
    exact ⟨_,(M.marked.B.S.S.af none).maps hz⟩
  have hYpath:IsPathConnected Y:=hYo.isConnected_iff_isPathConnected.1 ⟨hYn,M.marked.B.S.conn⟩
  have hZc:IsCompact (⋃k,C k):=isCompact_iUnion M.marked.coarse.compact
  have hZsub:(⋃k,C k)⊆G.K 0:=iUnion_subset M.marked.coarseSub
  have hYeq:B.D\B.H '' (⋃k,C k)=Y:=by rw [image_iUnion];rfl
  have hXeq:A₁.D\A₁.H '' (G.K t∩((criticalIter d c)^[n*t])⁻¹'(⋃k,C k))=X:=by
    rw [←P.sewnUnion];rfl
  have hFull:=actual_sewn_multi_hole_cover hd A₁ B R hZc hZsub
    (actual_AL_relative_retains_critical_values A M t) (M.marked.cv 0 (n*t)) (hYeq.symm ▸ hYpath)
  dsimp only at hFull
  rw [hXeq,hYeq] at hFull
  obtain ⟨fm,hCov,hReg,hFib⟩:=hFull
  have hXo:IsOpen X:=hDH.openDomain
  have hFin:∀w:Y,(fm.restrict ⁻¹'{w}).Finite:=fun w=>
    ((hFib w.1 w.2).1.preimage Subtype.val_injective.injOn).subset (fun v hv=>⟨v.2,congrArg Subtype.val (mem_singleton_iff.mp hv)⟩)
  have hProp:=actual_finite_cover_proper hCov hFin
  have hMap(k:Fin P.m):MapsTo R.G (D k) (K (P.index k)):=by
    rintro _ ⟨v,hv,rfl⟩
    rw [actual_marked_return_cap_point A₁ B R (P.sub k hv) (M.marked.coarseSub _ (P.maps k hv))]
    exact mem_image_of_mem _ (P.maps k hv)
  have hL(k:Fin P.m):Nonempty (MarkedCoverIso (S.P (some k)) (M.marked.B.S.P (some (P.index k))) R.G
      (S.h (some k)) (M.marked.B.S.h (some (P.index k)))):=by
    have hLow:=actual_local_physical_cover_end_approach A₁.Dopen (show X⊆A₁.D from sdiff_subset)
      (hDsub k) R.diff.continuousOn (hMap k) (S.S.af (some k))
    obtain ⟨T₁,R₁,e,he,Td,Rd,Tm,Rm,Te,Re,RT,TR,hPer,hLow'⟩:=actual_cover_low_peripheral_equiv
      (S.S.af (some k)) (M.marked.B.S.Uend (P.index k)) hXo (R.diff.mono sdiff_subset) hReg fm hCov hLow
    obtain ⟨L,_,_,_⟩:=actual_AL_cover_iso_from_lift (S.S.pos _) he Td Rd Tm Rm RT TR Te hPer hLow'
    exact ⟨L⟩
  have hE(k:Fin P.m):Nonempty (FilledEnd X (D k)):=actual_filled_end_family D A₁.Dopen A₁.Dbounded
    A₁.Dsimply.isPathConnected.isConnected.isPreconnected hDsub hDc hDconn hDf hDn (fun _ _ h=>hDd h) k
  exact ⟨⟨P,R,S,fun k=>Classical.choice (hL k),fm,hCov,hReg,hProp,hFib,fun k=>Classical.choice (hE k)⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
