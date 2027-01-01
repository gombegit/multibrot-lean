/- Reconstructed after rollback. Actual all-time selected filled surfaces,
with literal supplied depth-zero chart and all genuine marked returns.
Fresh kernel check pending. -/
module
public import GeneralMultibrot.ActualALStageCyclicData
public import GeneralMultibrot.ActualNestedBushInverse
public import GeneralMultibrot.ActualNestedFilledEndInclusion
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree
public import GeneralMultibrot.ActualLittleConnected
public import GeneralMultibrot.UnboundedEquipotentialRiemann
public import GeneralMultibrot.ActualALStageBushDynamics

@[expose] public section
open Set Function Topology Complex Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualPeriodicPhysicalEndTower
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualNestedBushInverse GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualGRStageSemicontinuity GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.ActualALStageBushDynamics
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2500000
variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}

theorem StageCyclicData.K_eq (G:StageCyclicData T j)(t:ℕ):
    G.K t=connectedComponentIn (((criticalIter d c)^[towerPeriod base T.q (j+1)*t])⁻¹'actualFlower G.R.L G.center) 0:=by
  let n:=towerPeriod base T.q (j+1)
  let B:=actualFlower G.R.L
  let b:=fun i:Fin n=>(criticalIter d c)^[i.val] G.y
  have hr:=actual_full_cycle_iterate_return (finRotate n) (actual_finRotate_full_cycle G.per.1) t G.center
  rw [Nat.mul_comm] at hr
  have h0:0∈connectedComponentIn (((criticalIter d c)^[n*t])⁻¹'B G.center) (b G.center):=by
    apply (G.conn G.center).subset_connectedComponentIn (G.anchor G.center) _ G.centerZero
    have hM:=actual_cycle_iterate_maps (finRotate n) B G.maps (n*t) G.center
    change MapsTo ((criticalIter d c)^[n*t]) (B G.center) (B G.center)
    simpa only [hr] using hM
  change connectedComponentIn (((criticalIter d c)^[n*t])⁻¹'B (((finRotate n:Fin n→Fin n)^[n*t]) G.center)) (b G.center)=_
  rw [hr,connectedComponentIn_eq h0]

theorem StageCyclicData.baseCap (G:StageCyclicData T j):G.K 0=actualFlower G.R.L G.center:=by
  rw [G.K_eq]
  simp only [Nat.mul_zero,iterate_zero,preimage_id]
  exact subset_antisymm (connectedComponentIn_subset _ _) ((G.conn G.center).subset_connectedComponentIn G.centerZero subset_rfl)

theorem StageCyclicData.K_geometry (G:StageCyclicData T j)(t:ℕ):
    IsCompact (G.K t)∧IsPreconnected (G.K t)∧IsPreconnected (G.K t)ᶜ∧(G.K t).Nontrivial:=by
  let n:=towerPeriod base T.q (j+1)
  have hr:=actual_full_cycle_iterate_return (finRotate n) (actual_finRotate_full_cycle G.per.1) t G.center
  rw [Nat.mul_comm] at hr
  have hInv:MapsTo ((criticalIter d c)^[n*t]) (actualFlower G.R.L G.center) (actualFlower G.R.L G.center):=by
    simpa only [hr] using actual_cycle_iterate_maps (finRotate n) (actualFlower G.R.L) G.maps (n*t) G.center
  rw [G.K_eq]
  obtain ⟨hc,hc',hf⟩:=actual_inverse_component_compact_full hd c (G.compact G.center) (G.full G.center) (hInv G.centerZero)
  exact ⟨hc,hc'.isPreconnected,hf,(G.nontrivial G.center).mono
    ((G.conn G.center).subset_connectedComponentIn G.centerZero hInv)⟩

private def cast_marked_return_source_index {Y K:ℕ→Set ℂ}{l m:ℕ}
    (h:l=m)(A:FilledEnd (Y l) (K l)){Y' K':Set ℂ}(B:FilledEnd Y' K')
    {F:ℂ→ℂ}{D:ℕ}(R:MarkedReturn (h ▸ A:FilledEnd (Y m) (K m)) B F D):
    MarkedReturn A B F D:=by
  cases h
  exact R

structure CoherentTimeTower (G:StageCyclicData T j)(V:Set ℂ)(A₀:FilledEnd (G.Y V 0) (G.K 0)) where
  A:(k:ℕ)→FilledEnd (G.Y V k) (G.K k)
  baseEq:A 0=A₀
  ret:∀k s,MarkedReturn (A (k+s)) (A k) ((criticalIter d c)^[s*towerPeriod base T.q (j+1)]) (d^s)
  inc:∀k s,NestedInclusion (A (k+s)) (A k)

/-- A genuine local return of the actual central old phase gives the
exact earlier-hole exclusion, all-time nested physical cap and full
normalized compact support for coherent sewings. -/
theorem actual_AL_stage_relative_caps (G:StageCyclicData T j)
    (hE:∀c,E.chart c=parameterPhi d hd c)
    (P:MarkedReturnData d (towerPeriod base T.q (j+1)) c)
    (hP:littleFill P.L=sourceZero T j):
    (∀t,G.K t=relativeBush P.L (G.K 0) t)∧
    (∀t,G.K t⊆littleFill P.L)∧
    (∀s t,G.K (s+t)∩((criticalIter d c)^[towerPeriod base T.q (j+1)*s])⁻¹'(⋃i,actualFlower G.R.L i)=G.K s):=by
  let n:=towerPeriod base T.q (j+1)
  let B:=sourceFlower T (j+1) 0
  let Z:=⋃i∈Finset.range n,sourceFlower T (j+1) i
  obtain ⟨h0,hBL,hBZ,hB,hBad,hDis,hFB,hNo⟩:=actual_AL_stage_central_bush_dynamics T hE j
  have hB':G.K 0=B:=G.baseCap.trans G.centerEq
  have hBC:IsPreconnected B:=by
    change IsPreconnected (sourceFlower T (j+1) 0)
    rw [←G.centerEq]
    exact G.conn G.center
  have hBK:B⊆littleFill P.L:=hP.symm ▸ hBL
  have hUni:∀z∈P.L.U,((criticalIter d c)^[n]) z=((criticalIter d c)^[n]) 0→z=0:=by
    intro z hz
    exact critical_return_fiber_unique hd c G.per.1 P.L.Vopen P.bounded P.full
      (P.L.maps (littleFill_subset_U P.L P.zero)) (P.component ▸ P.skip)
      z (P.component ▸ hz)
  obtain ⟨hFam,hNest,hExact⟩:=actual_relative_bush_family hd P.L hB hBC hBK h0 hFB hUni
  have hK(t:ℕ):G.K t=relativeBush P.L B t:=by
    rw [G.K_eq,G.centerEq,iterate_mul]
    exact (hExact t 0 h0).symm
  refine ⟨fun t=>by rw [hB',hK],fun t=>hK t ▸ (hFam t).2.2.2,?_⟩
  intro s t
  rw [hK,hK,G.whole,iterate_mul]
  exact actual_later_bush_meets_earlier_union_exact hd P.L hB hBC hBK h0 hFB hUni hBZ hNo s t

/-- Actual caller-chosen base is retained at depth zero; the same
physical family supports all earlier/deeper inclusions and proper
full-cycle returns, derived from the exact physical cap intersection. -/
theorem actual_AL_coherent_time_tower (G:StageCyclicData T j)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    (P:MarkedReturnData d (towerPeriod base T.q (j+1)) c)
    (hP:littleFill P.L=sourceZero T j){H:ℝ}(hH:0<H)
    (A₀:FilledEnd (G.Y {z:ℂ|greenPotential d c z<H} 0) (G.K 0)):
    Nonempty (CoherentTimeTower G {z:ℂ|greenPotential d c z<H} A₀):=by
  classical
  let n:=towerPeriod base T.q (j+1)
  let f:=criticalIter d c
  let B:=actualFlower G.R.L
  let b:=fun i:Fin n=>f^[i.val] G.y
  let V:Set ℂ:={z:ℂ|greenPotential d c z<H}
  obtain ⟨hVo,hVs,hVb⟩:=actual_green_sublevel_properties hd hc.1 hH
  have hVK:filledJuliaSet d c⊆V:=fun z hz=>by
    change greenPotential d c z<H
    rw [greenPotential_zero_of_mem_filled hd hz];exact hH
  have hBV:∀i,B i⊆V:=fun i=>(G.global i).trans hVK
  obtain ⟨i₀,hi₀⟩:=G.cv
  have hCycle:=actual_finRotate_full_cycle G.per.1
  have hDom:=actual_periodic_full_preimage_domains hd c (finRotate n) B G.maps hi₀ hBV
    hVo hVb hVs.isPathConnected.isConnected.isPreconnected
  have hA(k:ℕ):Nonempty (FilledEnd (G.Y V k) (G.K k)):=
    actual_periodic_depth_filled_end hd c (finRotate n) B b G.anchor G.compact
      (fun i=>⟨⟨b i,G.anchor i⟩,G.conn i⟩) G.full G.nontrivial G.disjoint G.maps hVo hBV (n*k)
        (hDom (n*k)).1 (hDom (n*k)).2 G.center
  let A:(k:ℕ)→FilledEnd (G.Y V k) (G.K k):=fun k=>if h:k=0 then h.symm ▸ A₀ else Classical.choice (hA k)
  have hA0:A 0=A₀:=by simp [A]
  have hRet(k s:ℕ):Nonempty (MarkedReturn (A (k+s)) (A k) (f^[s*n]) (d^s)):=by
    have ht:n*(k+s)=n*k+s*n:=by ring
    let W:FilledEnd (((f^[n*k+s*n])⁻¹'(V\⋃i,B i)))
      (connectedComponentIn ((f^[n*k+s*n])⁻¹'B (((finRotate n:Fin n→Fin n)^[n*k+s*n]) G.center)) (b G.center)):=
      ht ▸ (A (k+s):FilledEnd ((f^[n*(k+s)])⁻¹'(V\⋃i,B i))
        (connectedComponentIn ((f^[n*(k+s)])⁻¹'B (((finRotate n:Fin n→Fin n)^[n*(k+s)]) G.center)) (b G.center)))
    obtain ⟨_,_,_,R,Rm,Rd,Rp,RC,RA,RR,Rcnt⟩:=actual_periodic_filled_tower_return_all hd c
      (finRotate n) B b G.anchor G.compact (fun i=>⟨⟨b i,G.anchor i⟩,G.conn i⟩)
      G.full G.nontrivial G.disjoint G.maps hi₀ hCycle hVo (n*k) s G.center W (A k)
    let ret:MarkedReturn W (A k) (f^[s*n]) (d^s):=⟨R,Rm,Rd,Rp,RC,RA,RR,Rcnt⟩
    -- Transport at the absolute depth index, not at a composite equation.
    refine ⟨cast_marked_return_source_index
      (Y:=fun l=>(f^[l])⁻¹'(V\⋃i,B i))
      (K:=fun l=>connectedComponentIn ((f^[l])⁻¹'B (((finRotate n:Fin n→Fin n)^[l]) G.center)) (b G.center))
      ht (A (k+s)) (A k) ret⟩
  obtain ⟨hCaps,hSub,hEarlier⟩:=actual_AL_stage_relative_caps G hE P hP
  have hKglob(k:ℕ):G.K k⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled G.per.1 P.L (mem_littleCycle.2 ⟨0,G.per.1,z,hSub k hz,by simp⟩)
  have hInv:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=fun z hz=>by rwa [←preimage_filledJuliaSet hd c] at hz
  have hVnest(t:ℕ):(f^[t])⁻¹'V⊆V:=by
    intro z hz
    change greenPotential d c (f^[t] z)<H at hz
    rw [greenPotential_iterate d hd] at hz
    have hd1:1≤(d:ℝ)^t:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
    change greenPotential d c z<H
    nlinarith [greenPotential_nonneg d hd c z]
  have hUnion:MapsTo f (⋃i,B i) (⋃i,B i):=by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨finRotate n i,G.maps i hi⟩
  have hInc(k s:ℕ):Nonempty (NestedInclusion (A (k+s)) (A k)):=by
    let V₀:=(f^[n*k])⁻¹'V
    let Z₀:=(f^[n*k])⁻¹'(⋃i,B i)
    have hV₀:IsBounded V₀:=(hDom (n*k)).1
    have hEq:G.Y V k=V₀\Z₀:=by
      change (f^[n*k])⁻¹'(V\⋃i,B i)=_
      rfl
    have hKV:G.K (k+s)⊆V₀:=fun z hz=>hVK ((hInv.iterate _) (hKglob _ hz))
    have hYS:G.Y V (k+s)⊆G.Y V k:=by
      intro z hz
      change f^[n*(k+s)] z∈V\⋃i,B i at hz
      have hF:f^[n*s] (f^[n*k] z)=f^[n*(k+s)] z:=by rw [←iterate_add_apply];congr 2;ring
      change f^[n*k] z∈V\⋃i,B i
      have hForward: f^[n*s] (f^[n*k] z) ∈ V := by rw [hF]; exact hz.1
      refine ⟨hVnest (n*s) hForward,?_⟩
      intro hw
      apply hz.2
      rw [←hF]
      exact (hUnion.iterate _) hw
    have hGeo:=G.K_geometry k
    exact actual_filled_inclusion_from_earlier_intersection (A (k+s)) (A k)
      hGeo.1 hGeo.2.1 hGeo.2.2.1 hGeo.2.2.2 hKV hEq (hEarlier k s) hYS hV₀
  exact ⟨⟨A,hA0,fun k s=>Classical.choice (hRet k s),fun k s=>Classical.choice (hInc k s)⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
