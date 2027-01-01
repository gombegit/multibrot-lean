/- Fine child transitions follow from actual nested phase membership
and disjointness, without any fragile arithmetic identification of
rotation labels when the relative cycle wraps. -/
module
public import GeneralMultibrot.ActualFineReturnPeripheralDegree
public import GeneralMultibrot.ActualPhaseAChildReservoir
public import GeneralMultibrot.ActualPeriodicPhysicalEndTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualFineReturnPeripheralDegree
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualPeriodicPhysicalEndTower
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_cross_phase_child_successors {p r:ℕ}{F:ℂ→ℂ}
    (σ:Fin p≃Fin p)(τ:Fin (p*r)≃Fin (p*r))
    (B:Fin p→Set ℂ)(T:Fin (p*r)→Set ℂ)
    (hBD:∀i j,i≠j→Disjoint (B i) (B j))
    (hT:∀i:Fin p,∀j:Fin r,T (childPhase i j)⊆B i)
    (hTn:∀k,(T k).Nonempty)
    (hB:∀i,MapsTo F (B i) (B (σ i)))
    (hF:∀k,MapsTo F (T k) (T (τ k)))
    (t:ℕ)(i:Fin p):
    ∃next:Fin r→Fin r,Injective next∧
      ∀j,MapsTo (F^[t]) (T (childPhase i j))
        (T (childPhase (((σ:Fin p→Fin p)^[t]) i) (next j))):=by
  classical
  let i':=((σ:Fin p→Fin p)^[t]) i
  have hIndex:∀j:Fin r,∃k:Fin r,((τ:Fin (p*r)→Fin (p*r))^[t]) (childPhase i j)=childPhase i' k:=by
    intro j
    obtain ⟨l,k,hidx⟩:=childPhase_surjective_pair (((τ:Fin (p*r)→Fin (p*r))^[t]) (childPhase i j))
    obtain ⟨z,hz⟩:=hTn (childPhase i j)
    have hzB:F^[t] z∈B i':=actual_cycle_iterate_maps σ B hB t i (hT i j hz)
    have hzT:=actual_cycle_iterate_maps τ T hF t (childPhase i j) hz
    rw[←hidx] at hzT
    have hl:l=i':=by
      by_contra h
      exact disjoint_left.1 (hBD l i' h) (hT l k hzT) hzB
    exact ⟨k,hl ▸ hidx.symm⟩
  let next:Fin r→Fin r:=fun j=>Classical.choose (hIndex j)
  have hNext:∀j,((τ:Fin (p*r)→Fin (p*r))^[t]) (childPhase i j)=childPhase i' (next j):=
    fun j=>Classical.choose_spec (hIndex j)
  have hinj:Injective next:=by
    intro j k he
    apply childPhase_injective i
    apply τ.injective.iterate t
    rw[hNext j,hNext k,he]
  refine ⟨next,hinj,?_⟩
  intro j
  rw[←hNext j]
  exact actual_cycle_iterate_maps τ T hF t (childPhase i j)

end GeneralMultibrot.ActualNormalizedFilledEnd
