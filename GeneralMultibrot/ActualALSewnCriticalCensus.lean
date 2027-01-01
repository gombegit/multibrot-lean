module
public import GeneralMultibrot.ActualALSewnRegularCover
public import GeneralMultibrot.ActualFineIslandReturnPeriod
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFineIslandReturnPeriod GeneralMultibrot.ActualFineIslandReturnDegree
open GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover
namespace GeneralMultibrot.ActualALSewnCriticalCensus
set_option maxHeartbeats 2600000
set_option Elab.async false

theorem actual_critical_orbit_phase {ι:Type*}{d:ℕ}(hd:2≤d)(c:ℂ)(σ:ι≃ι)(B:ι→Set ℂ)
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i))){i₀:ι}(hc:c∈B i₀)
    (n:ℕ):criticalOrbit d c (n+1)∈B (((σ:ι→ι)^[n]) i₀):=by
  unfold criticalOrbit
  rw[iterate_succ_apply,criticalIter_zero (by omega) c]
  exact actual_cycle_iterate_maps σ B hF n i₀ hc

theorem actual_cycle_critical_values_encard {ι:Type*}[DecidableEq ι]
    {d:ℕ}(hd:2≤d)(c:ℂ)(σ:ι≃ι)(B:ι→Set ℂ)
    (hBd:Pairwise (Disjoint on B))(hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:ι}(hc:c∈B i₀){p:ℕ}(hCycle:∀i j:ι,∃!r:Fin p,((σ:ι→ι)^[r.val]) i=j)
    (T:ℕ)(i:ι):(criticalValueSet d c (T*p)∩B i).encard≤T:=by
  let r:Finset ℕ:=(Finset.range (T*p)).filter fun k=>((σ:ι→ι)^[k]) i₀=i
  have hCard:r.card=T:=by
    have h:=criticalVisits_full_cycles σ i hCycle T (σ.symm i₀)
    rw[criticalVisits_sum,σ.apply_symm_apply] at h
    simpa only[r,Finset.card_filter] using h
  have hSub:criticalValueSet d c (T*p)∩B i⊆(fun k:ℕ=>criticalOrbit d c (k+1)) '' (r:Set ℕ):=by
    rintro w ⟨⟨k,hk,rfl⟩,hw⟩
    let j:=k-1
    have hj:j+1=k:=by dsimp[j];have:=hk.1;omega
    have hlt:j<T*p:=by dsimp[j];have:=hk.2;omega
    have hP:=actual_critical_orbit_phase hd c σ B hF hc j
    have hEq:((σ:ι→ι)^[j]) i₀=i:=by
      by_contra hne
      exact disjoint_left.1 (hBd hne) hP (hj.symm ▸ hw)
    exact ⟨j,Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt,hEq⟩,congrArg (criticalOrbit d c) hj⟩
  exact (encard_le_encard hSub).trans ((encard_image_le _ _).trans (by rw[encard_coe_eq_coe_finsetCard,hCard]))

theorem actual_cycle_critical_values_union {ι:Type*}{d t:ℕ}(hd:2≤d)(c:ℂ)(σ:ι≃ι)(B:ι→Set ℂ)
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i))){i₀:ι}(hc:c∈B i₀):
    criticalValueSet d c t⊆⋃i,B i:=by
  rintro w ⟨k,hk,rfl⟩
  let j:=k-1
  have hj:j+1=k:=by dsimp[j];have:=hk.1;omega
  exact mem_iUnion.2 ⟨_,hj ▸ actual_critical_orbit_phase hd c σ B hF hc j⟩
end GeneralMultibrot.ActualALSewnCriticalCensus
