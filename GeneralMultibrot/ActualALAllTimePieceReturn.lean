/- Reconstructed true full regular proper return at each literal
time piece, paid at the relative depth rather than absolute
polynomial degree. All physical inverse holes are retained,
including nonperiodic inverse components. Unchecked recovery. -/
module
public import GeneralMultibrot.ActualALCoherentCoarseTimeAtlas
public import GeneralMultibrot.ActualALRelativeLagFineTime
public import GeneralMultibrot.CanonicalActualALRealizationStep

@[expose] public section
open Set Function Topology Complex Filter unitInterval
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualDLSewnFineIslandCover GeneralMultibrot.ActualDLFilledPrunedTreeCover
open GeneralMultibrot.ActualPrimitiveFiniteCoverFactorProper GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
open GeneralMultibrot.ActualPhaseAFlowerGrowth (actualFlower)
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
  {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}

def CoherentTimeTower.retBack (C:CoherentTimeTower G V A₀)(k t l:ℕ)(h:k+t=l):
    MarkedReturn (C.A l) (C.A k)
    ((criticalIter d c)^[towerPeriod base T.q (j+1)*t]) (d^t):=by
  rw [show towerPeriod base T.q (j+1)*t=t*towerPeriod base T.q (j+1) from Nat.mul_comm _ _]
  subst l
  exact C.ret k t

variable (A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')

def relativeCoarseUnion:Set ℂ:=⋃k,relativeCoarsePhysical A M k

def relativeTimeObstacle (t:ℕ):Set ℂ:=
  G.K t∩((criticalIter d c)^[towerPeriod base T.q (j+1)*t])⁻¹'(relativeCoarseUnion A M)

theorem relativeCoarseUnion_sub:relativeCoarseUnion A M⊆G.K 0:=
  iUnion_subset M.marked.coarseSub

theorem relativeCoarseUnion_compact:IsCompact (relativeCoarseUnion A M):=
  isCompact_iUnion M.marked.coarse.compact

/-- The actual selected grown compact K_k contains no critical
orbit values outside the one original old central flower.
This proves the precise retained-critical-values input also when
the chosen target is an arbitrary true earlier sewn time. -/
theorem actual_AL_all_time_critical_retention (k t:ℕ):
    G.K k∩criticalValueSet d c (towerPeriod base T.q (j+1)*t)⊆relativeCoarseUnion A M:=by
  let n:=towerPeriod base T.q (j+1)
  intro z hz
  have hV:z∈A.support.P.L.V:=
    A.support.P.L.closureIn (subset_closure (littleFill_subset_U _ (A.capSub k hz.1)))
  obtain ⟨u,hu,he⟩:=hz.2
  have hOld:z∈⋃a,actualFlower G.R.L a:=by
    rw [←he]
    exact mem_iUnion.mpr ⟨_,actual_cycle_iterate_maps (finRotate n) (actualFlower G.R.L)
      G.maps u G.center G.centerZero⟩
  have hBase:z∈G.K 0:=by
    by_contra h
    exact disjoint_left.1 A.support.noOther hV ⟨hOld,h⟩
  exact actual_AL_relative_retains_critical_values A M t ⟨hBase,hz.2⟩

/-- The entire inverse obstacle in a deeper marked cap is exactly
the earlier relative t obstacle, not an arbitrarily selected
periodic subset. Uses the same normalized chart at all times. -/
theorem actual_AL_all_time_physical_preimage {t l:ℕ}(ht:t≤l):
    G.K l∩((criticalIter d c)^[towerPeriod base T.q (j+1)*t])⁻¹'(relativeCoarseUnion A M)=
      relativeTimeObstacle A M t:=by
  obtain ⟨_,hImage,hConj⟩:=A.normalized_iterate
  ext z;constructor
  · rintro ⟨hz,hF⟩
    have hB:((criticalIter d c)^[towerPeriod base T.q (j+1)*t]) z∈G.K 0:=
      relativeCoarseUnion_sub A M hF
    have hJ:A.support.J z∈((criticalIter d A.support.a)^[t])⁻¹'(A.support.J ''G.K 0):=by
      change ((criticalIter d A.support.a)^[t]) (A.support.J z)∈A.support.J '' G.K 0
      rw [←hConj l t z hz]
      exact mem_image_of_mem _ hB
    obtain ⟨w,hw,he⟩:=(hImage t).symm ▸ hJ
    exact ⟨A.support.J.injective he ▸ hw,hF⟩
  · rintro ⟨hz,hF⟩
    exact ⟨G.nested_caps ht hz,hF⟩

theorem relativeTimeObstacle_compact(t:ℕ):IsCompact (relativeTimeObstacle A M t):=
  (G.K_geometry t).1.inter_right ((relativeCoarseUnion_compact A M).isClosed.preimage
    ((show Continuous (criticalIter d c) by unfold criticalIter;fun_prop).iterate _))

structure AllTimePieceReturn (l t:ℕ) where
  R:MarkedReturn (A.time.A l) (A.time.A (l-t))
    ((criticalIter d c)^[towerPeriod base T.q (j+1)*t]) (d^t)
  exactHole:(A.time.A l).D∩R.G⁻¹'((A.time.A (l-t)).H '' relativeCoarseUnion A M)=
    (A.time.A l).H ''relativeTimeObstacle A M t
  Xopen:IsOpen ((A.time.A l).D\(A.time.A l).H ''relativeTimeObstacle A M t)
  Yopen:IsOpen ((A.time.A (l-t)).D\(A.time.A (l-t)).H ''relativeCoarseUnion A M)
  maps:MapsTo R.G ((A.time.A l).D\(A.time.A l).H ''relativeTimeObstacle A M t)
    ((A.time.A (l-t)).D\(A.time.A (l-t)).H ''relativeCoarseUnion A M)
  cover:IsCoveringMap maps.restrict
  regular:∀z∈(A.time.A l).D\(A.time.A l).H ''relativeTimeObstacle A M t,deriv R.G z≠0
  fibers:∀w∈(A.time.A (l-t)).D\(A.time.A (l-t)).H ''relativeCoarseUnion A M,
    {z:ℂ|z∈(A.time.A l).D\(A.time.A l).H ''relativeTimeObstacle A M t∧R.G z=w}.Finite∧
    {z:ℂ|z∈(A.time.A l).D\(A.time.A l).H ''relativeTimeObstacle A M t∧R.G z=w}.ncard=d^t

theorem actual_AL_all_time_piece_return {l t:ℕ}(ht:t≤l)
    (B:MarkedSystem (A.time.A (l-t)).D
      (fun k=>(A.time.A (l-t)).H ''relativeCoarsePhysical A M k)):
    Nonempty (AllTimePieceReturn A M l t):=by
  let X:=A.time.A l
  let Y:=A.time.A (l-t)
  let Z:=relativeCoarseUnion A M
  let n:=towerPeriod base T.q (j+1)
  let R:=A.time.retBack (l-t) t l (by omega)
  have hZL:Z⊆G.K (l-t):=(relativeCoarseUnion_sub A M).trans (G.nested_caps (Nat.zero_le _))
  have hYeq:Y.D\Y.H ''Z=physicalDomain Y.D (fun k=>Y.H ''relativeCoarsePhysical A M k):=by
    dsimp [Z,relativeCoarseUnion]
    rw [image_iUnion]
    rfl
  have hYo:IsOpen (Y.D\Y.H ''Z):=Y.Dopen.sdiff ((relativeCoarseUnion_compact A M).image Y.H.continuous).isClosed
  have hYn:(Y.D\Y.H ''Z).Nonempty:=by
    rw [hYeq]
    let z:ℂ:=(B.h none/2:ℝ)*Complex.I
    have hz:z∈S (B.h none):=by
      change 0 < z.im ∧ z.im < B.h none
      simpa [z] using And.intro (half_pos (B.S.pos none)) (half_lt_self (B.S.pos none))
    exact ⟨_,(B.S.af none).maps hz⟩
  have hPath:IsPathConnected (Y.D\Y.H ''Z):=hYo.isConnected_iff_isPathConnected.1
    ⟨hYn,hYeq.symm ▸ B.conn⟩
  have hExact:=actual_filled_cap_pruned_preimage_eq X Y R hZL
  rw [actual_AL_all_time_physical_preimage A M ht] at hExact
  have hCover:=actual_sewn_multi_hole_cover hd X Y R
    (relativeCoarseUnion_compact A M) hZL
    (actual_AL_all_time_critical_retention A M (l-t) t) (M.marked.cv (l-t) (n*t)) hPath
  dsimp only at hCover
  rw [actual_AL_all_time_physical_preimage A M ht] at hCover
  obtain ⟨hm,hCov,hReg,hFib⟩:=hCover
  exact ⟨⟨R,hExact,X.Dopen.sdiff ((relativeTimeObstacle_compact A M t).image X.H.continuous).isClosed,
    hYo,hm,hCov,hReg,hFib⟩⟩

variable {l t:ℕ}(R:AllTimePieceReturn A M l t)

abbrev AllTimePieceReturn.X (_R:AllTimePieceReturn A M l t):Set ℂ:=(A.time.A l).D\(A.time.A l).H ''relativeTimeObstacle A M t

abbrev AllTimePieceReturn.Y (_R:AllTimePieceReturn A M l t):Set ℂ:=(A.time.A (l-t)).D\(A.time.A (l-t)).H ''relativeCoarseUnion A M

/-- Exact finite fiber bound in the subtype used by analytic
length-area, including targets outside the actual domain. -/
theorem AllTimePieceReturn.fiber_bound (w:ℂ):
    ((fun z:R.X=>R.R.G z)⁻¹'{w}).encard≤d^t:=by
  by_cases hw:w∈R.Y
  · obtain ⟨hFin,hCard⟩:=R.fibers w hw
    have he:((↑):R.X→ℂ) '' ((fun z:R.X=>R.R.G z)⁻¹'{w})=
        {z:ℂ|z∈R.X∧R.R.G z=w}:=by
      ext v;constructor
      · rintro ⟨z,hz,rfl⟩;exact ⟨z.property,hz⟩
      · rintro ⟨hv,hG⟩;exact ⟨⟨v,hv⟩,hG,rfl⟩
    rw [←Subtype.val_injective.encard_image,he]
    exact Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨hFin,hCard.le⟩
  · have hEmpty:((fun z:R.X=>R.R.G z)⁻¹'{w})=∅:=by
      ext v;simp only [mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
      intro he;exact hw (he ▸ R.maps v.property)
    rw [hEmpty,encard_empty]
    exact zero_le

/-- Every literal contact gap is sent into the genuine regular
return domain, with both endpoint contacts in the exact earlier
coarse union. No completion by a different representative. -/
theorem AllTimePieceReturn.literal_gap
    (γ:C(I,ℂ))(hγ:∀s,γ s∈(A.time.A l).D)
    (st:I×I)(hs:st∈actualContactGaps (γ⁻¹'((A.time.A l).H ''relativeTimeObstacle A M t))):
    let δ:=literalGap γ st
    let β:=actualReturnPath (A.time.A l) (A.time.A (l-t)) R.R δ
      (fun r=>hγ (Icc.convexComb st.1 st.2 r))
    (∀r,δ r∈(A.time.A l).D)∧
      (∀r∈Ioo (0:I) 1,δ r∈R.X)∧
      β 0∈(A.time.A (l-t)).H ''relativeCoarseUnion A M∧
      β 1∈(A.time.A (l-t)).H ''relativeCoarseUnion A M∧
      ∀r∈Ioo (0:I) 1,β r∈R.Y:=by
  intro δ β
  have hp:∀r,δ r∈(A.time.A l).D:=fun r=>hγ (Icc.convexComb st.1 st.2 r)
  have hq:∀r∈Ioo (0:I) 1,δ r∈R.X:=by
    intro r hr
    refine ⟨hp r,?_⟩
    have hmid:Icc.convexComb st.1 st.2 r∈Ioo st.1 st.2:=by
      exact actual_contact_affine_mem_open hs.2.2.1 hr
    exact hs.2.2.2 _ hmid
  refine ⟨hp,hq,?_,?_,fun r hr=>R.maps (hq r hr)⟩
  · change R.R.G (γ (Icc.convexComb st.1 st.2 0))∈_
    simp
    have hm:γ st.1∈(A.time.A l).H ''relativeTimeObstacle A M t:=hs.1
    exact (R.exactHole.symm ▸ hm).2
  · change R.R.G (γ (Icc.convexComb st.1 st.2 1))∈_
    simp
    have hm:γ st.2∈(A.time.A l).H ''relativeTimeObstacle A M t:=hs.2.1
    exact (R.exactHole.symm ▸ hm).2

end GeneralMultibrot.ActualALMeasuredSelection
