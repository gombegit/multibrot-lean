/-
Private general-degree Multibrot AL S4. Count exact critical visits
in the genuine full cycle of actual periodic flowers. Combined with
ActualFineIslandReturnDegree, this yields d^s on every true periodic
fine inverse island for s whole cycle turns, not d^(absolute period).
-/
module
public import GeneralMultibrot.ActualFineIslandReturnDegree

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualFineIslandReturnDegree GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualFineIslandReturnPeriod
set_option maxHeartbeats 1000000

/-- True positive target-critical visits split by successive return
blocks, with the next block starting at the actual forward phase. -/
theorem criticalVisits_add {ι:Type*}[DecidableEq ι](σ:ι≃ι)(i₀:ι)(s t:ℕ)(i:ι):
    criticalVisits σ i₀ (s+t) i=criticalVisits σ i₀ s i+criticalVisits σ i₀ t (((σ:ι→ι)^[s]) i):=by
  induction s generalizing i with
  | zero=>simp [criticalVisits]
  | succ s ih=>
    rw [Nat.succ_add,criticalVisits,ih,criticalVisits,iterate_succ_apply]
    omega

/-- Explicit finite count of actual positive visits in a true phase
itinerary; starts at σ i, not at the source i. -/
theorem criticalVisits_sum {ι:Type*}[DecidableEq ι](σ:ι≃ι)(i₀:ι)(t:ℕ)(i:ι):
    criticalVisits σ i₀ t i=∑r∈Finset.range t,(if ((σ:ι→ι)^[r]) (σ i)=i₀ then 1 else 0):=by
  induction t generalizing i with
  | zero=>simp [criticalVisits]
  | succ t ih=>
    rw [criticalVisits,ih,Finset.sum_range_succ']
    simp only [iterate_zero,id_eq,iterate_succ_apply]
    exact Nat.add_comm _ _

/-- A full genuine p-cycle has exactly one critical target visit per
p steps, uniformly at every starting periodic flower. -/
theorem criticalVisits_one_full_cycle {ι:Type*}[DecidableEq ι](σ:ι≃ι)(i₀:ι){p:ℕ}
    (hCycle:∀i j:ι,∃!r:Fin p,((σ:ι→ι)^[r.val]) i=j)(i:ι):
    criticalVisits σ i₀ p i=1:=by
  classical
  obtain ⟨r,hr,hUnique⟩:=hCycle (σ i) i₀
  rw [criticalVisits_sum,←Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_eq_single r]
  · simp [hr]
  · intro j _ hne
    have hnj:((σ:ι→ι)^[j.val]) (σ i)≠i₀:=fun he=>hne (hUnique j he)
    simp [hnj]
  · simp

/-- Exact local critical count over s whole actual phase cycles. -/
theorem criticalVisits_full_cycles {ι:Type*}[DecidableEq ι](σ:ι≃ι)(i₀:ι){p:ℕ}
    (hCycle:∀i j:ι,∃!r:Fin p,((σ:ι→ι)^[r.val]) i=j)(s:ℕ)(i:ι):
    criticalVisits σ i₀ (s*p) i=s:=by
  induction s with
  | zero=>simp [criticalVisits]
  | succ s ih=>
    rw [Nat.succ_mul,criticalVisits_add,ih,criticalVisits_one_full_cycle σ i₀ hCycle]

/-- Exact d^s regular fiber multiplicity on the actual periodic fine
inverse island after s whole physical phase cycles. -/
theorem actual_periodic_fine_full_cycle_degree {ι:Type*}[DecidableEq ι][Fintype ι]
    {d:ℕ}(hd:2≤d)(c:ℂ)(σ:ι≃ι)(B:ι→Set ℂ)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))(hBf:∀i,IsPreconnected (B i)ᶜ)
    (hBn:∀i,(B i).Nontrivial)(hBd:∀i j,i≠j→Disjoint (B i) (B j))
    (hF:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:ι}(hc:c∈B i₀){p:ℕ}
    (hCycle:∀i j:ι,∃!r:Fin p,((σ:ι→ι)^[r.val]) i=j)(s:ℕ)(i:ι){x w:ℂ}
    (hx:x∈B i)(hw:w∈B (((σ:ι→ι)^[s*p]) i))(hwcv:w∉criticalValueSet d c (s*p)):
    let A:=connectedComponentIn (((criticalIter d c)^[s*p]) ⁻¹'B (((σ:ι→ι)^[s*p]) i)) x
    {z:ℂ|z∈A∧((criticalIter d c)^[s*p]) z=w}.ncard=d^s:=by
  have h:=actual_periodic_fine_return_degree hd c σ B hBc hBconn hBf hBn hBd hF hc (s*p) i x w hx hw hwcv
  rw [criticalVisits_full_cycles σ i₀ hCycle] at h
  exact h

end GeneralMultibrot.ActualFineIslandReturnPeriod
