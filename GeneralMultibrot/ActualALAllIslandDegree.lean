/- Recovery reconstruction: genuine local regular fibers in every
compact inverse component, not only the periodic component. -/
module
public import GeneralMultibrot.ActualFineIslandReturnPeriod
@[expose] public section
noncomputable section
open Set Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFineIslandReturnDegree GeneralMultibrot.ActualFineIslandReturnPeriod
open GeneralMultibrot.ActualFineIslandComponentChain
namespace GeneralMultibrot.ActualALAllIslandDegree
set_option maxHeartbeats 2600000
set_option Elab.async false

def incomingVisits {ι:Type*}[DecidableEq ι](σ:ι≃ι)(i₀:ι)(t:ℕ)(i:ι):ℕ:=
  ∑r∈Finset.range t,(if ((σ:ι→ι)^[r]) i₀=i then 1 else 0)

theorem actual_arbitrary_fine_degree_le {ι:Type*}[DecidableEq ι]
    {d:ℕ}(hd:2≤d)(c:ℂ)(σ:ι≃ι)(B:ι→Set ℂ)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))
    (hBfull:∀i,IsPreconnected (B i)ᶜ)(hBnt:∀i,(B i).Nontrivial)
    (hBd:Pairwise (Disjoint on B))
    (hMove:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:ι}(hc:c∈B i₀):
    ∀t i x w,((criticalIter d c)^[t]) x∈B i→w∈B i→w∉criticalValueSet d c t→
      {z:ℂ|z∈connectedComponentIn (((criticalIter d c)^[t])⁻¹'B i) x∧
        ((criticalIter d c)^[t]) z=w}.ncard≤d^(incomingVisits σ i₀ t i):=by
  let F:=criticalIter d c
  intro t
  induction t with
  | zero =>
    intro i x w hx hw _
    have he:{z:ℂ|z∈connectedComponentIn ((F^[0])⁻¹'B i) x∧(F^[0]) z=w}⊆{w}:=by
      intro z hz
      simpa using hz.2
    exact (Set.ncard_le_ncard he (Set.finite_singleton w)).trans (by simp[incomingVisits])
  | succ t ih =>
    intro i x w hx hw hReg
    have hx':(F^[t]) (F x)∈B i:=by rwa [←iterate_succ_apply]
    have hReg':w∉criticalValueSet d c t:=by
      rintro ⟨r,hr,he⟩
      exact hReg ⟨r,⟨hr.1,hr.2.trans (Nat.le_succ _)⟩,he⟩
    let C:=connectedComponentIn ((F^[t])⁻¹'B i) (F x)
    have hCrit:c∈C→((σ:ι→ι)^[t]) i₀=i:=by
      intro h
      have h₁:(F^[t]) c∈B i:=by
        change c∈((F^[t])⁻¹' B i)
        exact connectedComponentIn_subset (((F^[t])⁻¹' B i)) (F x) h
      have h₂:(F^[t]) c∈B (((σ:ι→ι)^[t]) i₀):=actual_cycle_iterate_maps σ B hMove t i₀ hc
      by_contra hne
      exact disjoint_left.1 (hBd hne) h₂ h₁
    have hStep:=actual_fine_degree_step hd c t (hBc i) (hBconn i) (hBfull i) (hBnt i) hx hw hReg
    have hPrev:=ih i (F x) w hx' hw hReg'
    rw[hStep]
    change (if c∈C then d else 1)*{v:ℂ|v∈C∧(F^[t]) v=w}.ncard≤_
    have hFactor:(if c∈C then d else 1)≤d^(if ((σ:ι→ι)^[t]) i₀=i then 1 else 0):=by
      by_cases h:c∈C
      · simp[h,hCrit h]
      · by_cases h' : ((σ:ι→ι)^[t]) i₀=i
        · simp[h,h'];omega
        · simp[h,h']
    rw[show incomingVisits σ i₀ (t+1) i=incomingVisits σ i₀ t i+(if ((σ:ι→ι)^[t]) i₀=i then 1 else 0) by simp only[incomingVisits,Finset.sum_range_succ],pow_add]
    exact (Nat.mul_le_mul hFactor hPrev).trans_eq (Nat.mul_comm _ _)

/-- The bound counts full actual phase cycles, not the absolute degree
of the return or the number of inverse islands. -/
theorem actual_arbitrary_fine_full_cycles_degree_le {ι:Type*}[DecidableEq ι]
    {d:ℕ}(hd:2≤d)(c:ℂ)(σ:ι≃ι)(B:ι→Set ℂ)
    (hBc:∀i,IsCompact (B i))(hBconn:∀i,IsConnected (B i))
    (hBfull:∀i,IsPreconnected (B i)ᶜ)(hBnt:∀i,(B i).Nontrivial)
    (hBd:Pairwise (Disjoint on B))
    (hMove:∀i,MapsTo (criticalIter d c) (B i) (B (σ i)))
    {i₀:ι}(hc:c∈B i₀){p:ℕ}
    (hCycle:∀i j:ι,∃!r:Fin p,((σ:ι→ι)^[r.val]) i=j)
    (s:ℕ)(i:ι){x w:ℂ}(hx:((criticalIter d c)^[s*p]) x∈B i)
    (hw:w∈B i)(hReg:w∉criticalValueSet d c (s*p)):
    {z:ℂ|z∈connectedComponentIn (((criticalIter d c)^[s*p])⁻¹'B i) x∧
      ((criticalIter d c)^[s*p]) z=w}.ncard≤d^s:=by
  have hCount:=criticalVisits_full_cycles σ i hCycle s (σ.symm i₀)
  rw[criticalVisits_sum,σ.apply_symm_apply] at hCount
  have h:=actual_arbitrary_fine_degree_le hd c σ B hBc hBconn hBfull hBnt hBd hMove hc (s*p) i x w hx hw hReg
  rw[incomingVisits,hCount] at h
  exact h

end GeneralMultibrot.ActualALAllIslandDegree
