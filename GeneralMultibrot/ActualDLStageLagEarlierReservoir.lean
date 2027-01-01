/-
The immediate earlier physical stage supplies the failed-prefix
reservoir. Use its OWN genuine marked return of degree d^(s*q),
on the SAME caller-selected earlier time tower. This is not
the return to the much older lagged cap. The current physical
base flower lies inside the selected earlier inflated cap,
by actual nested stage dynamics.
Source recovery: verification pending.
-/
module
public import GeneralMultibrot.ActualALCoherentTimeTower
public import GeneralMultibrot.ActualDLSourcePrefixReservoir
public import GeneralMultibrot.ActualDLPrunedSewnRings
public import GeneralMultibrot.ActualDLCompleteRefinedPreimagePalette
public import GeneralMultibrot.ActualDLDoubleSewnRefinedCap
@[expose] public section
noncomputable section
open Set Function Topology Complex Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDLCompleteRefinedPreimagePalette
open GeneralMultibrot.ActualALStageBushDynamics GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualPeriodicPhysicalEndTower
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLPrunedSewnRings
open GeneralMultibrot.ActualDLSourcePrefixReservoir GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualFineIslandComponentChain
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000
variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}

/-- The actual earlier physical cycle union contains every
positive critical orbit value, regardless of return depth. -/
theorem actual_stage_cyclic_critical_values {j:ℕ}(G:StageCyclicData T j)(t:ℕ):
    criticalValueSet d c t⊆⋃i,actualFlower G.R.L i:=by
  let f:=criticalIter d c
  let B:=actualFlower G.R.L
  have hInv:MapsTo f (⋃i,B i) (⋃i,B i):=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨finRotate _ i,G.maps i hi⟩
  obtain ⟨i₀,hi₀⟩:=G.cv
  have hc:c∈⋃i,B i:=mem_iUnion.2 ⟨i₀,hi₀⟩
  rintro z ⟨k,hk,rfl⟩
  obtain ⟨a,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (show k≠0 from Nat.ne_of_gt hk.1)
  change (f^[a+1]) 0∈⋃i,B i
  rw [iterate_succ_apply]
  have he:f 0=c:=by simp [f,criticalIter,zero_pow (show d≠0 by omega)]
  rw [he]
  exact (hInv.iterate a) hc

theorem actual_stage_base_cycle_critical_avoid {j:ℕ}(G:StageCyclicData T j)(V:Set ℂ)(t:ℕ):
    Disjoint (G.Y V 0) (criticalValueSet d c t):=by
  rw [disjoint_left]
  intro z hz hcv
  have hY:z∈V\⋃i,actualFlower G.R.L i:=by simpa [StageCyclicData.Y,depthDomain] using hz
  exact hY.2 (actual_stage_cyclic_critical_values G t hcv)

/-- Whole physical flower unions are nested at arbitrary later
stages, not only consecutive stages. The old actual union is
forward invariant, and contains the old zero-return fill. -/
theorem actual_stage_cyclic_union_nested (hE:∀c,E.chart c=parameterPhi d hd c)
    {l j:ℕ}(Gl:StageCyclicData T l)(Gj:StageCyclicData T j)(hlj:l≤j):
    (⋃i,actualFlower Gj.R.L i)⊆⋃i,actualFlower Gl.R.L i:=by
  let f:=criticalIter d c
  let B:=actualFlower Gl.R.L
  let p:=towerPeriod base T.q (l+1)
  have hInv:MapsTo f (⋃i,B i) (⋃i,B i):=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨finRotate p i,Gl.maps i hi⟩
  have hZero:sourceZero T (l+1)⊆sourceFlower T (l+1) 0:=by
    intro z hz
    apply mem_iUnion₂.2
    exact ⟨0,Finset.mem_range.2 (by have:=(T.stage (l+1)).S.q_ge;omega),by simpa using hz⟩
  have hOld:sourceZero T (j+1)⊆⋃i,B i:=
    ((actual_arbitrary_base_zero_nested hE T) (Nat.succ_le_succ hlj)).trans
      (hZero.trans (fun z hz=>mem_iUnion.2 ⟨Gl.center,show z ∈ actualFlower Gl.R.L Gl.center by rw [Gl.centerEq]; exact hz⟩))
  rw [Gj.whole]
  intro z hz
  obtain ⟨i,hi,hz'⟩:=mem_iUnion₂.1 hz
  obtain ⟨a,ha,v,hv,rfl⟩:=mem_iUnion₂.1 hz'
  exact (hInv.iterate _) (hOld hv)

/-- Actual selected new central flower is contained in the
earlier central flower; both actual named sets contain zero. -/
theorem actual_stage_central_flower_nested (hE:∀c,E.chart c=parameterPhi d hd c)
    {l j:ℕ}(Gl:StageCyclicData T l)(Gj:StageCyclicData T j)(hlj:l≤j):
    actualFlower Gj.R.L Gj.center⊆actualFlower Gl.R.L Gl.center:=by
  apply actual_finite_closed_partition_member Gl.compact (fun _ _ h=>Gl.disjoint _ _ h)
    (Gj.conn Gj.center)
  · exact (subset_iUnion (actualFlower Gj.R.L) Gj.center).trans
      (actual_stage_cyclic_union_nested hE Gl Gj hlj)
  · exact ⟨0,Gj.centerZero,Gl.centerZero⟩

/-- The immediate earlier selected all-time filled chart at
s times the current absolute period. The actual proper return
to its original chosen base has degree d^(s*q), not d raised to
the whole lag or to an absolute iterate number. -/
theorem actual_stage_earlier_prefix_reservoir {j:ℕ}(Gp:StageCyclicData T j)
    (Gn:StageCyclicData T (j+1))(V:Set ℂ)
    (Bprev:FilledEnd (Gp.Y V 0) (Gp.K 0))(U:CoherentTimeTower Gp V Bprev)
    (hE:∀c,E.chart c=parameterPhi d hd c)
    (s b:ℕ)(hs:s≤10*b)(hq:T.q (j+1)≤b){M:ℝ}(hM:0≤M)(hWidth:Bprev.h⁻¹≤M):
    let t:=s*T.q (j+1)
    let B:=actualFlower Gn.R.L Gn.center
    let A:=U.A t
    B⊆Gp.K t∧
    ∃R:RingCoordinates A.D (A.H ''B),R.h⁻¹≤(d:ℝ)^(10*b*b)*M:=by
  dsimp only
  let n:=towerPeriod base T.q (j+1)
  let q:=T.q (j+1)
  let t:=s*q
  let f:=criticalIter d c
  let B:=actualFlower Gn.R.L Gn.center
  let A:=U.A t
  have hBprev:B⊆actualFlower Gp.R.L Gp.center:=
    actual_stage_central_flower_nested hE Gp Gn (by omega)
  have hN:n*q=towerPeriod base T.q (j+2):=by
    -- towerPeriod uses multiplication at each new stage.
    change towerPeriod base T.q (j+1)*T.q (j+1)=towerPeriod base T.q ((j+1)+1)
    rfl
  have hInv:MapsTo (f^[n*q]) B B:=by
    unfold B
    rw [hN,Gn.centerEq]
    exact actual_stage_flower_return_invariant T hE (j+2) 0
  have hMap:MapsTo (f^[n*t]) B (actualFlower Gp.R.L Gp.center):=by
    have he:n*t=(n*q)*s:=by dsimp[t];ring
    rw [he,iterate_mul]
    intro z hz
    exact hBprev ((hInv.iterate s) hz)
  have hB:B⊆Gp.K t:=by
    rw [Gp.K_eq]
    exact (Gn.conn Gn.center).subset_connectedComponentIn Gn.centerZero hMap
  have hGeo:=Gp.K_geometry t
  have hGeo0:=Gp.K_geometry 0
  have hRet:MarkedReturn A Bprev (f^[t*n]) (d^t):=by
    have H:=U.ret 0 t
    rw [Nat.zero_add, U.baseEq] at H
    exact H
  obtain ⟨R,hR⟩:=actual_sewn_ring_coordinates A (Gn.compact Gn.center)
    ⟨(Gn.nontrivial Gn.center).nonempty,Gn.conn Gn.center⟩
    (Gn.full Gn.center) (Gn.nontrivial Gn.center) hB
  have hBound:=actual_source_prefix_reservoir hd c A Bprev hRet hGeo.2.1 hGeo.2.2.1 hGeo.2.2.2
    hGeo0.2.1 hGeo0.2.2.1 hGeo0.2.2.2 (actual_stage_base_cycle_critical_avoid Gp V (t*n))
    hB (Gn.nontrivial Gn.center).nonempty R hWidth
  have ht:t≤10*b*b:=by
    dsimp[t,q]
    exact (Nat.mul_le_mul hs hq)
  have hPow:(d:ℝ)^t≤(d:ℝ)^(10*b*b):=pow_le_pow_right₀ (by exact_mod_cast (show 1≤d by omega)) ht
  refine ⟨hB,R,?_⟩
  exact (by simpa using hBound : R.h⁻¹≤(d:ℝ)^t*M).trans (mul_le_mul_of_nonneg_right hPow hM)

end GeneralMultibrot.ActualALMeasuredSelection
