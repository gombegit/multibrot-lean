/- Degree-neutral PLY whole-copy bootstrap using an open (possibly
branched) true multiplier inverse chart, including inactive co-roots. -/
module
public import GeneralMultibrot.UnboundedPLYLoopWitness
public import GeneralMultibrot.UnboundedOrdinaryPreimageCopyTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedPreimagePLYLoopWitness
open UnboundedOrdinaryPreimageCopyTransfer UnboundedPLYLoopWitness
set_option maxHeartbeats 1500000

/-- Full ordinary record-case actual parameter copy contraction from the
explicit physical marked-loop witnesses, on the actual local chart root
component only. In particular this is not a bound on the component alone. -/
theorem actual_preimage_copy_shrink_from_loop_witnesses {d:ℕ} (hd:2≤d)
    {A t α θ:ℝ} (hA:0≤A) (ht:0<t) (hα:0≤α) (hθ:0≤θ) (hexp:α+θ<3/4) :
    let β:=1-α-θ
    ∃ p₀:ℕ,1≤p₀ ∧ ∀ p:ℕ,p₀≤p→∀ a:ℤ,∀ N:Set ℂ,IsCompact N→IsPreconnected N→
      ∀ P:ℂ→ℂ,∀ ξ:ℂ,ξ=exp (2*π*I*(a/p))→P ξ∈N→∀ s M:ℝ,0≤s→0≤M→
      AnalyticOnNhd ℂ P (ball ξ t)→(¬∃ z:ℂ,∀w∈ball ξ t,P w=z)→
      (∀ w∈closedBall ξ t,‖deriv P w‖≤M*s)→
      (∀ w∈connectedComponentIn (closedBall ξ ((p:ℝ)^(-(1/4:ℝ))/2)∩P⁻¹' N) ξ,w≠ξ→
        ∃ n m:ℕ,∃ ℓ:ℝ,(m:ℝ)≤(p:ℝ)^θ∧ℓ≤A*(p:ℝ)^α∧ActualLoopWitness d hd n m p a (P w) w ℓ)→
      N⊆P '' closedBall ξ (2*PLYconstant d*(1+A)*(p:ℝ)^(-β)) ∧
      (∀ x∈N,∀ y∈N,‖x-y‖≤4*M*s*PLYconstant d*(1+A)*(p:ℝ)^(-β)):=by
  intro β
  obtain ⟨p₀,hp₀,hT⟩:=ordinary_preimage_copy_transfer (PLYconstant_nonneg hd) hA ht hα hθ hexp
  refine ⟨p₀,hp₀,?_⟩
  intro p hp a N hN hConn P ξ hξ ha s M hs hM hP hNe hDer hLoops
  apply hT p hp N hN hConn P ξ ha s M hs hM hP hNe hDer
  intro w hc hne
  obtain ⟨n,m,ℓ,hm,hℓ,hW⟩:=hLoops w hc hne
  exact ⟨(m:ℝ),ℓ,by positivity,hm,hℓ,hξ.symm ▸ hW.bound⟩

end GeneralMultibrot.UnboundedPreimagePLYLoopWitness
