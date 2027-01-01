/-
The H1 selected neighboring phase need not be the critical
one. This all-phase adapter uses the true earlier periodic
phase containing that selected current base flower. It keeps
the caller's exact original filled end at that earlier phase,
constructs its actual full inverse cap, and derives the
returned earlier width at exactly d^(s*q) sheets.
Source-only, pending kernel revalidation.
-/
module
public import GeneralMultibrot.ActualDLStageLagEarlierReservoir
public import GeneralMultibrot.ActualDLReindexFilledCharts
public import GeneralMultibrot.ActualDLFilledPhaseReservoir
public import GeneralMultibrot.UnboundedEquipotentialRiemann
@[expose] public section
noncomputable section
open Set Function Topology Complex Bornology
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualPeriodicPhysicalEndTower
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLPrunedSewnRings
open GeneralMultibrot.ActualDLSourcePrefixReservoir GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.UnboundedEquipotentialRiemann
open GeneralMultibrot.ActualDLFilledPhaseReservoir GeneralMultibrot.ActualALStageBushDynamics
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualGRLocalReturnShrink
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000
variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}

/-- There is exactly one earlier physical phase containing the
whole specified current phase. Closed partition connectedness
is used, not branch-index equality. -/
theorem actual_stage_phase_flower_parent (hE:∀c,E.chart c=parameterPhi d hd c)
    {l j:ℕ}(Gl:StageCyclicData T l)(Gj:StageCyclicData T j)(hlj:l≤j)
    (k:Fin (towerPeriod base T.q (j+1))):
    ∃!i:Fin (towerPeriod base T.q (l+1)),actualFlower Gj.R.L k⊆actualFlower Gl.R.L i:=by
  have hNest:actualFlower Gj.R.L k⊆⋃i,actualFlower Gl.R.L i:=
    (subset_iUnion (actualFlower Gj.R.L) k).trans (actual_stage_cyclic_union_nested hE Gl Gj hlj)
  obtain ⟨z,hz⟩:=(Gj.nontrivial k).nonempty
  obtain ⟨i,hi⟩:=mem_iUnion.1 (hNest hz)
  have hSub:=actual_finite_closed_partition_member Gl.compact (fun _ _ h=>Gl.disjoint _ _ h)
    (Gj.conn k) hNest (show (actualFlower Gj.R.L k∩actualFlower Gl.R.L i).Nonempty from ⟨z,hz,hi⟩)
  exact ⟨i,hSub,fun j hj=>by
    by_contra hne
    exact disjoint_left.1 (Gl.disjoint _ _ hne) (hj hz) hi⟩

/-- Earlier actual all-phase degree-height comparator for the
caller-selected original ends, including the actual center
index rather than an unrelated numerical last index. -/
theorem actual_stage_all_phase_reservoir {j:ℕ}(G:StageCyclicData T j)
    (A:∀i:Fin (towerPeriod base T.q (j+1)),FilledEnd (flowerComplement G.R.L 1) (actualFlower G.R.L i))
    {M:ℝ}(hM:(A G.center).h⁻¹≤M):
    ∀i,(A i).h⁻¹≤M:=by
  have hCenter:G.center=⟨towerPeriod base T.q (j+1)-1,by have:=G.per.1;omega⟩:=Fin.ext (by change G.center.val = towerPeriod base T.q (j+1)-1; have he:=G.centerLast;omega)
  exact actual_filled_phase_widths_le_central hd G.per.1 (by have:=(T.stage (j+1)).S.q_ge;omega)
    G.R.L G.R.zero G.compact (fun i=>⟨(G.nontrivial i).nonempty,G.conn i⟩) G.full G.nontrivial
    (fun _ _ h=>G.disjoint _ _ h) A (hCenter ▸ hM)

/-- Genuine inflated source of any selected earlier phase,
at s full CURRENT periods, and exact failed-prefix reservoir.
All covers remain on the true original-plane physical domain.
No fully lagged degree enters the coefficient. -/
theorem actual_stage_earlier_phase_prefix_reservoir {j:ℕ}
    (Gp:StageCyclicData T j)(Gn:StageCyclicData T (j+1))
    (hc:c∈multibrotSet d)
    (A:∀i:Fin (towerPeriod base T.q (j+1)),FilledEnd (flowerComplement Gp.R.L 1) (actualFlower Gp.R.L i))
    (s b:ℕ)(hs:s≤10*b)(hq:T.q (j+1)≤b){M:ℝ}(hM:0≤M)(hWidth:(A Gp.center).h⁻¹≤M)
    (k:Fin (towerPeriod base T.q (j+2)))(i:Fin (towerPeriod base T.q (j+1)))
    (hParent:actualFlower Gn.R.L k⊆actualFlower Gp.R.L i):
    let n:=towerPeriod base T.q (j+1)
    let t:=s*T.q (j+1)*n
    let F:ℂ→ℂ:=(criticalIter d c)^[t]
    let K:=connectedComponentIn (F⁻¹'actualFlower Gp.R.L i) ((criticalIter d c)^[i.val] Gp.y)
    let B:=actualFlower Gn.R.L k
    ∃Z:FilledEnd (F⁻¹'flowerComplement Gp.R.L 1) K,
      Nonempty (MarkedReturn Z (A i) F (d^(s*T.q (j+1))))∧B⊆K∧
      ∃R:RingCoordinates Z.D (Z.H ''B),R.h⁻¹≤(d:ℝ)^(10*b*b)*M:=by
  classical
  dsimp only
  let n:=towerPeriod base T.q (j+1)
  let m:=s*T.q (j+1)
  let t:=m*n
  let f:=criticalIter d c
  let V:Set ℂ:={z|greenPotential d c z<1}
  let P:=actualFlower Gp.R.L
  let a:=fun l:Fin n=>f^[l.val] Gp.y
  let K:=connectedComponentIn ((f^[t])⁻¹'P i) (a i)
  let B:=actualFlower Gn.R.L k
  have hDomain:flowerComplement Gp.R.L 1=V\⋃l,P l:=by
    ext z
    simp [flowerComplement,V,outer,P,not_le]
  obtain ⟨hVo,hVs,hVb⟩:=actual_green_sublevel_properties hd hc (show (0:ℝ)<1 by norm_num)
  have hPV:∀l,P l⊆V:=fun l z hz=>by
    change greenPotential d c z<1
    rw [greenPotential_zero_of_mem_filled hd (Gp.global l hz)]
    norm_num
  obtain ⟨i₀,hi₀⟩:=Gp.cv
  have hCycle:=GeneralMultibrot.ActualPhaseAFinePeriodicDegree.actual_finRotate_full_cycle Gp.per.1
  have hPhase:((finRotate n:Fin n→Fin n)^[t]) i=i:=
    actual_full_cycle_iterate_return (finRotate n) hCycle m i
  have hMap:MapsTo (f^[t]) (P i) (P i):=by
    simpa only [hPhase] using actual_cycle_iterate_maps (finRotate n) P Gp.maps t i
  have hPK:P i⊆K:=(Gp.conn i).subset_connectedComponentIn (Gp.anchor i) hMap
  have hBK:B⊆K:=hParent.trans hPK
  have hComp:=actual_inverse_component_compact_full hd c (Gp.compact i) (Gp.full i) (hMap (Gp.anchor i))
  have hDom:=actual_periodic_full_preimage_domains hd c (finRotate n) P Gp.maps hi₀
    hPV hVo hVb hVs.isPathConnected.isConnected.isPreconnected
  let C₀ : ∀l:Fin n,IsConnected (P l):=fun l=>⟨(Gp.nontrivial l).nonempty,Gp.conn l⟩
  obtain ⟨Z₀⟩:=actual_periodic_depth_filled_end hd c (finRotate n) P a Gp.anchor Gp.compact
    C₀ Gp.full Gp.nontrivial Gp.disjoint Gp.maps hVo hPV t (hDom t).1 (hDom t).2 i
  have hEQ:(connectedComponentIn ((f^[t])⁻¹'P (((finRotate n:Fin n→Fin n)^[t]) i)) (a i))=K:=by rw [hPhase]
  have hYD:(f^[t])⁻¹'(V\⋃l,P l)=(f^[t])⁻¹'flowerComplement Gp.R.L 1:=by rw [hDomain]
  let Z:=reindexFilled hYD hEQ Z₀
  have h0:connectedComponentIn ((f^[0])⁻¹'P (((finRotate n:Fin n→Fin n)^[0]) i)) (a i)=P i:=by
    simp only [iterate_zero,id_eq,preimage_id]
    exact (connectedComponentIn_subset _ _).antisymm ((Gp.conn i).subset_connectedComponentIn (Gp.anchor i) subset_rfl)
  have hY0:flowerComplement Gp.R.L 1=(f^[0])⁻¹'(V\⋃l,P l):=by simp [hDomain]
  let E₀:=reindexFilled hY0 h0.symm (A i)
  have hYidx:(f^[t])⁻¹'(V\⋃l,P l)=(f^[0+m*n])⁻¹'(V\⋃l,P l):=by simp [t]
  have hKidx:connectedComponentIn ((f^[t])⁻¹'P (((finRotate n:Fin n→Fin n)^[t]) i)) (a i)=
      connectedComponentIn ((f^[0+m*n])⁻¹'P (((finRotate n:Fin n→Fin n)^[0+m*n]) i)) (a i):=by simp [t]
  let Z':=reindexFilled hYidx hKidx Z₀
  -- The original physical base chart E₀ is merely reindexed,
  -- and the source chart Z' is the very same true chosen cap.
  obtain ⟨_,_,_,G,Gm,Gd,Gp',Gc,Ga,Gr,Gn'⟩:=actual_periodic_filled_tower_return_all hd c
    (finRotate n) P a Gp.anchor Gp.compact C₀ Gp.full Gp.nontrivial Gp.disjoint Gp.maps
    hi₀ hCycle hVo 0 m i Z' E₀
  let Ret₀:MarkedReturn Z' E₀ (f^[t]) (d^m):=⟨G,Gm,Gd,Gp',Gc,Ga,Gr,Gn'⟩
  have r:MarkedReturn Z₀ E₀ (f^[t]) (d^m):=
    unindexMarkedReturn hYidx hKidx rfl rfl Ret₀
  have hRetZ:MarkedReturn Z E₀ (f^[t]) (d^m):=
    reindexMarkedReturn hYD hEQ rfl rfl r
  have Ret:MarkedReturn Z (A i) (f^[t]) (d^m):=
    unindexMarkedReturn rfl rfl hY0 h0.symm hRetZ
  obtain ⟨R,hR⟩:=actual_sewn_ring_coordinates Z (Gn.compact k)
    ⟨(Gn.nontrivial k).nonempty,Gn.conn k⟩ (Gn.full k) (Gn.nontrivial k) hBK
  have hCV:Disjoint (flowerComplement Gp.R.L 1) (criticalValueSet d c t):=by
    rw [hDomain,disjoint_left]
    intro z hz hcv
    exact hz.2 (actual_stage_cyclic_critical_values Gp t hcv)
  have hW:=actual_stage_all_phase_reservoir Gp A hWidth i
  have hReservoir:=actual_source_prefix_reservoir hd c Z (A i) Ret hComp.2.1.isPreconnected hComp.2.2
    ((Gp.nontrivial i).mono hPK) (Gp.conn i) (Gp.full i) (Gp.nontrivial i)
    hCV hBK (Gn.nontrivial k).nonempty R hW
  have hm:m≤10*b*b:=Nat.mul_le_mul hs hq
  have hPow:(d:ℝ)^m≤(d:ℝ)^(10*b*b):=pow_le_pow_right₀
    (by exact_mod_cast (show 1≤d by omega)) hm
  refine ⟨Z,⟨Ret⟩,hBK,R,?_⟩
  exact (by simpa using hReservoir : R.h⁻¹≤(d:ℝ)^m*M).trans (mul_le_mul_of_nonneg_right hPow hM)

end GeneralMultibrot.ActualALMeasuredSelection
