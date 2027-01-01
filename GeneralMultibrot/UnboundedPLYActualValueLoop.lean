/- Genuine actual f^n-renormalization at the critical-value phase. All
analytic PLY inputs except the physical short marked loop and the
actual ordered ray portrait are derived from the real LittleReturn. -/
module
public import GeneralMultibrot.UnboundedPLYActualMarks
public import GeneralMultibrot.UnboundedPLYActualRays
public import GeneralMultibrot.UnboundedPLYFromActualLoop

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ENNReal
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedPLYExterior GeneralMultibrot.UnboundedPLYActualValuePhase
open GeneralMultibrot.UnboundedPLYActualMarks GeneralMultibrot.UnboundedPLYActualRays
open GeneralMultibrot.UnboundedPLYFromActualLoop GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.UnboundedPLYRayFan
open GeneralMultibrot.UnboundedPLYActualAnnulus GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.UnboundedPLYActualValueLoop
set_option maxHeartbeats 1500000

/-- True critical-value small Julia sets with simple repelling phase
contacts satisfy PLY with actual return multiplier of absolute period nm,
for a genuine p-ray portrait and any explicit physical marked loop. -/
theorem actual_critical_value_PLY_from_loop {d n m p:ℕ} (hd:2≤d) (hn:0<n) (hm:0<m) {c:ℂ}
    (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    (hTouch:∀ i<n,∀ j<n,i≠j→∀ z∈((criticalIter d c)^[i] '' littleFill L)∩((criticalIter d c)^[j] '' littleFill L),
      (criticalIter d c)^[n] z=z ∧ 1<‖deriv ((criticalIter d c)^[n]) z‖)
    {φ Θ:ℂ→ℂ} (X:Ext (criticalIter d c '' littleFill L) φ Θ)
    {ℓ:ℝ} (hℓ:0<ℓ) {γ:ℝ→ℂ} (hγ:PwSmooth γ)
    (hMark:MarkedLoop (criticalIter d c '' littleFill L∪otherCriticalValues d c n)ᶜ φ γ)
    (hLen:len (criticalIter d c '' littleFill L∪otherCriticalValues d c n)ᶜ γ≤ENNReal.ofReal ℓ)
    {z:ℂ} (hzK:z∈criticalIter d c '' littleFill L) (hz:orbitPoint d c z (n*m)=z)
    (hRep:1<‖cycleMultiplier d c z (n*m)‖) (hp:0<p)
    {a:ℤ} (hcop:IsCoprime a (p:ℤ)) {θ:ℤ→ℝ}
    (hθ:Angles d (n*m) p a θ) (hland:∀ j,θ j∈landingAngles d hd c z) :
    ‖cycleMultiplier d c z (n*m)-exp (2*π*I*(a/p))‖≤Real.exp
      (2*(Real.log d+4*π*(1+d))*m*(1+2*π*ℓ)/p)-1 := by
  let K₁:=criticalIter d c '' littleFill L
  have hK₀ : littleFill L⊆filledJuliaSet d c := by
    intro w hw
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,w,hw,rfl⟩)
  have hK₁:K₁⊆filledJuliaSet d c:=by
    rintro _ ⟨w,hw,rfl⟩
    change w∈criticalIter d c ⁻¹' filledJuliaSet d c
    rw [preimage_filledJuliaSet hd]
    exact hK₀ hw
  have hc : c∈multibrotSet d := (mem_multibrotSet_iff_zero_mem_filled d c).2 (hK₀ h0)
  obtain ⟨D,D',hD,Y⟩:=actual_critical_value_dyn hd hn L hU hVc hVb hVf hSkip h0
  obtain ⟨S,fan⟩:=actual_ray_fan hd (Nat.mul_pos hn hm) hc hz hRep (hK₁ hzK) hp hcop hθ hland
  let P:=iteratedPolynomial d c n
  have he : (fun w=>P.eval w)=(criticalIter d c)^[n]:=funext (fun w=>iteratedPolynomial_eval d c w n)
  have hiter : (fun w=>P.eval w)^[m]=(criticalIter d c)^[n*m]:=by rw [he,iterate_mul]
  have hY : Dyn d (fun w=>P.eval w) K₁ D D' := he.symm ▸ Y
  have hFan : RayFan ((fun w=>P.eval w)^[m]) z (cycleMultiplier d c z (n*m)) p a
      (Real.log ((d:ℝ)^(n*m))) (fun j=>pr d hd c (θ j)) S := hiter.symm ▸ fan
  exact actual_PLY_from_marked_loop hY X (otherCriticalValues_finite d c n)
    (disjoint_other_critical_values hd hn L hU hVb hVf hSkip h0 hTouch)
    (actual_critical_values_cover hd L h0) hℓ hγ hMark hLen hFan hzK
    (fun s h=>ray_not_mem_filledJulia hd (globalChart d hd) hc (norm_phaseAngle (θ 0)) (Real.exp_pos s) (hK₁ h))

end GeneralMultibrot.UnboundedPLYActualValueLoop
