/- The actual regular normalized degree-d return above any open
physical target avoiding the critical value. This is the true
cover of the full preimage in the plane (automatically in the
unit disk if the target lies there). -/
module
public import GeneralMultibrot.ActualHyperbolicCoverArea
public import GeneralMultibrot.ActualLittleConnected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualHyperbolicCoverArea
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualMarkedPreimageIsolation
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_power_regular_cover {d:ℕ}(hd:2≤d){S:Set ℂ}
    (hS:IsOpen S)(h0:(0:ℂ)∉S):
    let g:ℂ→ℂ:=fun z=>z^d
    UnboundedCuspTheory.Cov g (g⁻¹'S) S:=by
  intro g
  let U:=g⁻¹'S
  have hg:criticalIter d 0=g:=by funext z; simp [criticalIter,g]
  have hF:((criticalIter d 0)^[1])=g:=by simpa only [iterate_one] using hg
  have hU:IsOpen U:=hS.preimage (continuous_id.pow d)
  have hProp:∀K:Set ℂ,IsCompact K→K⊆S→IsCompact (U∩((criticalIter d 0)^[1])⁻¹'K):=by
    intro K hK hKS
    have he:U∩((criticalIter d 0)^[1])⁻¹'K=((criticalIter d 0)^[1])⁻¹'K:=by
      rw [hF]
      exact inter_eq_right.2 (preimage_mono hKS)
    rw [he]
    exact isCompact_of_isClosed_isBounded (hK.isClosed.preimage (return_continuous d 0 1))
      (iterate_preimage_bounded hd 0 1 hK.isBounded)
  have hCrit:∀z∈U,deriv ((criticalIter d 0)^[1]) z=0→((criticalIter d 0)^[1]) z∈(∅:Finset ℂ):=by
    intro z hz hd0
    have hZ:z≠0:=fun he=>h0 (by
      have H:g z∈S:=hz
      simpa [g,he,zero_pow (show d≠0 by omega)] using H)
    have hF0:deriv ((criticalIter d 0)^[1]) z≠0:=by
      rw [hF,show g=(fun z:ℂ=>z^d) from rfl,(hasDerivAt_pow d z).deriv]
      exact mul_ne_zero (Nat.cast_ne_zero.2 (show d≠0 by omega)) (pow_ne_zero _ hZ)
    exact False.elim (hF0 hd0)
  have C:=actual_proper_iterate_regular_cover hd 0 hU hS hProp (∅:Finset ℂ) hCrit
  simp only [Finset.coe_empty,sdiff_empty,hF] at C
  have hEq:U∩g⁻¹'S=U:=inter_self _
  rwa [hEq] at C

end GeneralMultibrot.ActualNormalizedFilledEnd
