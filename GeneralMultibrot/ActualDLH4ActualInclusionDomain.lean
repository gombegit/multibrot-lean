/- Actual fixed all-time nested inclusion maps the entire
punctured fine source into the original coarse target domain.
The original whole coarse obstacle is contained in EVERY
relative-time obstacle by its actual forward-invariance.
No assumption that the full inclusion is a global one-hole
map, or that annular vertical cuts are invariant. -/
module
public import GeneralMultibrot.ActualALTimeRefinedPieces
public import GeneralMultibrot.ActualALConcreteDepthModelRoutes
public import GeneralMultibrot.ActualALLagH1SelectedRegistryModelReference
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
@[expose] public section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower GeneralMultibrot.ActualDLRealAttachment
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection

variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
    {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N i:ℕ}(A:PhysicalLagContext G V A₀ N)
    {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A i T')

theorem actual_H4_coarse_in_time_obstacle (t:ℕ):
    relativeCoarseUnion A M⊆relativeTimeObstacle A M t:=by
  intro z hz
  refine ⟨G.nested_caps (Nat.zero_le _) (relativeCoarseUnion_sub A M hz),?_⟩
  rw [iterate_mul]
  exact (relativeCoarseUnion_maps A M).iterate t hz

theorem actual_H4_actual_inclusion_domain (t:ℕ)(D:RelativeFineTimeData A M t):
    MapsTo (A.time.incAt 0 t (Nat.zero_le _)).G
      (actualSewnFineDomain A M t D)
      ((A.time.A 0).D\(A.time.A 0).H ''relativeCoarseUnion A M):=by
  let B:=relativeCoarseUnion A M
  let R:=A.time.A t
  let T:=A.time.A 0
  let I:=A.time.incAt 0 t (Nat.zero_le _)
  have hMap:=I.earlierMaps B (relativeCoarseUnion_sub A M)
  have hSub:R.D\R.H ''relativeTimeObstacle A M t⊆R.D\R.H ''B:=
    by
      intro z hz
      exact ⟨hz.1, fun h=>hz.2 (image_mono (actual_H4_coarse_in_time_obstacle A M t) h)⟩
  have he:actualSewnFineDomain A M t D=R.D\R.H ''relativeTimeObstacle A M t:=
    actual_AL_selected_fine_domain_eq A M t D
  exact hMap.mono_left (he.symm ▸ hSub)

/-- In particular the exact inclusion avoids the chosen physical older
phase compact, even in the globally multiply covered sewn domain. -/
theorem actual_H4_actual_inclusion_phase_domain (t:ℕ)(D:RelativeFineTimeData A M t)
    (k:Fin (towerPeriod 1 T'.relative (i+1))):
    MapsTo (A.time.incAt 0 t (Nat.zero_le _)).G
      (actualSewnFineDomain A M t D)
      ((A.time.A 0).D∩(A.time.A 0).Q⁻¹'(relativeCoarsePhysical A M k)ᶜ):=by
  let C:=A.time.A 0
  let B:=relativeCoarsePhysical A M k
  have hBK:B⊆G.K 0:=M.marked.coarseSub k
  have hBU:B⊆relativeCoarseUnion A M:=subset_iUnion (relativeCoarsePhysical A M) k
  have hEq:C.D∩C.Q⁻¹'B=C.H ''B:=
    actual_H4_filled_subcompact_preimage C (actual_depth_exterior_disjoint (G:=G) (V:=V) 0) hBK
  intro z hz
  have hj:=actual_H4_actual_inclusion_domain A M t D hz
  refine ⟨hj.1,?_⟩
  intro hB
  exact hj.2 (image_mono hBU (hEq ▸ ⟨hj.1,hB⟩))

end GeneralMultibrot.ActualALMeasuredSelection
