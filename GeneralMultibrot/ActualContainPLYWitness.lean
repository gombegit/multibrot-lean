/- Exact interface joining the whole actual little-Julia-set contour
with the physical touching-cycle and ordered-ray portrait geometry.
No numerical multiplier conclusion is used in constructing a witness. -/
module
public import GeneralMultibrot.ActualContainBasicLogLoop
public import GeneralMultibrot.UnboundedPLYLoopWitness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.UnboundedPLYActualAnnulus GeneralMultibrot.UnboundedPLYLoopMetric
open GeneralMultibrot.UnboundedPLYActualValuePhase GeneralMultibrot.UnboundedPLYLoopWitness
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.UnboundedPLYActualRays
namespace GeneralMultibrot.ActualContain
set_option maxHeartbeats 1600000

/-- The contour around the whole actual value-phase filled set, actual
little-return configuration, and exact ordered angular portrait together
satisfy precisely the PLY witness consumed by the ordinary copy theorem. -/
theorem actual_loop_witness_of_geometry {d n m Q:ℕ}(hd:2≤d)(hn:0<n)(hm:0<m)(hQ:0<Q)
    {c μ:ℂ}{ℓ:ℝ}(hℓ:0<ℓ){a:ℤ}(ha:IsCoprime a (Q:ℤ))
    (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n])⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V)(hVb:Bornology.IsBounded L.V)(hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    (hTouch:∀i < n,∀j < n,i≠j → ∀z∈((criticalIter d c)^[i] '' littleFill L)∩((criticalIter d c)^[j] '' littleFill L),
      (criticalIter d c)^[n] z=z∧1<‖deriv ((criticalIter d c)^[n]) z‖)
    (hLoop:∃φ Θ:ℂ → ℂ,Ext (criticalIter d c '' littleFill L) φ Θ∧∃β:ℝ → ℂ,PwSmooth β∧
      MarkedLoop (criticalIter d c '' littleFill L∪otherCriticalValues d c n)ᶜ φ β∧
      len (criticalIter d c '' littleFill L∪otherCriticalValues d c n)ᶜ β≤ENNReal.ofReal ℓ)
    {z:ℂ}(hzK:z∈criticalIter d c '' littleFill L)(hz:orbitPoint d c z (n*m)=z)
    (hμ:cycleMultiplier d c z (n*m)=μ)(hRep:1<‖μ‖)
    {θ:ℤ → ℝ}(hθ:Angles d (n*m) Q a θ)(hland:∀j,θ j∈landingAngles d hd c z):
    ActualLoopWitness d hd n m Q a c μ ℓ:=by
  obtain ⟨φ,Θ,X,β,hβ,hMark,hLen⟩:=hLoop
  exact ⟨hn,hm,hQ,hℓ,ha,L,hU,hVc,hVb,hVf,hSkip,h0,hTouch,φ,Θ,X,β,hβ,hMark,hLen,z,hzK,hz,hμ,hRep,θ,hθ,hland⟩

/-- A longer certified budget keeps the exact same genuine physical
loop, little fill, multiplier and angular portrait. -/
theorem actual_loop_witness_mono_length {d n m Q:ℕ}{hd:2≤d}{a:ℤ}{c μ:ℂ}{ℓ ℓ':ℝ}
    (H:ActualLoopWitness d hd n m Q a c μ ℓ)(hLe:ℓ≤ℓ'):
    ActualLoopWitness d hd n m Q a c μ ℓ':=by
  obtain ⟨hn,hm,hQ,hℓ,ha,L,hU,hVc,hVb,hVf,hSkip,h0,hTouch,φ,Θ,X,β,hβ,hMark,hLen,z,hzK,hz,hμ,hRep,θ,hθ,hland⟩:=H
  exact ⟨hn,hm,hQ,hℓ.trans_le hLe,ha,L,hU,hVc,hVb,hVf,hSkip,h0,hTouch,φ,Θ,X,β,hβ,hMark,
    hLen.trans (ENNReal.ofReal_le_ofReal hLe),z,hzK,hz,hμ,hRep,θ,hθ,hland⟩

/-- Polynomial in the actual ordinary record budget, including δ.
Every true loop witness remains the same physical witness. -/
theorem actual_log_loop_witness_power {E a₀:ℝ}(hE:0<E)(ha₀:0<a₀)(s:ℕ):
    ∃C:ℝ,1≤C∧∀{d n m Q:ℕ}{hd:2≤d}{a:ℤ}{c μ:ℂ}{x ε W:ℝ},1≤x → 0<ε →
      Real.exp (Real.sqrt x)≤W → a₀/W^s≤ε →
      ActualLoopWitness d hd n m Q a c μ (Real.exp (E*(Real.sqrt x+Real.log (16/ε)))) →
      ActualLoopWitness d hd n m Q a c μ (W^C):=by
  obtain ⟨C,hC,hB⟩:=actual_log_budget_le_power hE ha₀ s
  refine ⟨C,hC,?_⟩
  intro d n m Q hd a c μ x ε W hx hε hW hεmin H
  exact actual_loop_witness_mono_length H (hB hx hε hW hεmin)

end GeneralMultibrot.ActualContain
