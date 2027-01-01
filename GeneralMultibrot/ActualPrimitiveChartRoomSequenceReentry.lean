/- Source-only full strict-field RE-ENTRY along the recovered chart
sequence, retaining one and the same actual recovered Sample at
each index. This consumes the stronger near-class room recovery, and
provides exactly the strict physical/link fields of the open chart.
The genuine chart geometry must be selected inside the recovered
central room before choosing the first-exit sequence. -/
module
public import GeneralMultibrot.ActualPrimitiveChartRecoveredRoomFit
public import GeneralMultibrot.ActualPrimitiveNearClassRoomRecovery
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveChartFrontierFiniteSamples
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveMeasuredRecoverySample
open GeneralMultibrot.ActualPrimitiveRecoveredChartStrictReentry
open GeneralMultibrot.ActualPrimitiveChartRecoveredRoomFit
open GeneralMultibrot.ActualPrimitiveLinkedPaths (Linked)
namespace GeneralMultibrot.ActualPrimitiveChartRoomSequenceReentry
set_option maxHeartbeats 3500000

/-- Exact strict chart re-entry from original recovered samples.
The only analytic inputs are the actual moving normalized value
limit and scalar near inequality; the remaining strict geometry
is derived from the same recovered sample and compact chart fit. -/
theorem actual_strict_chart_reentry_eventually
    {d:ℕ}(hd:2≤d){n:ℕ→ℕ}{c σ a Z:ℕ→ℂ}{β₀:ℂ}
    (hβ₀:β₀≠0)
    (hA:∀j,(scalePolynomial d (n j) (σ j)).eval (c j)≠0)
    (hZ:∀j,Z j≠0)(hZret:∀j,Z j=criticalOrbit d (c j) (n j+1))
    (hβ:Tendsto (fun j=>(scalePolynomial d (n j) (σ j)).eval (c j)*Z j) atTop (𝓝 β₀))
    {K Uplus Q T:Set ℂ}{δ b B ρ r C L R:ℝ}{nr:ℕ→ℝ}
    (D:∀j,AdmissibleSource d (n j+1) (c j))
    (hSamples:∀ᶠ j in atTop,∃S:Sample d (n j+1) (c j) (Z j) (a j) K b B ρ r,
      S.source.V⊆ball (0:ℂ) 8∧
      (∀x∈(fun z:ℂ=>Z j*z) ''K,
        ball x (δ*Metric.diam ((fun z:ℂ=>Z j*z) ''K))⊆S.source.E)∧
      Metric.diam S.source.V≤C*Metric.diam ((fun z:ℂ=>Z j*z) ''K))
    (hUp:IsCompact (closure Uplus))(hQc:IsCompact (closure Q))(hTc:IsCompact T)
    (hUfit:MapsTo (fun z:ℂ=>z/β₀) (closure Uplus) (thickening (δ*Metric.diam K) K))
    (hQfit:MapsTo (fun z:ℂ=>z/β₀) (closure Q) (thickening (δ*Metric.diam K) K))
    (hTfit:MapsTo (fun z:ℂ=>z/β₀) T (thickening (δ*Metric.diam K) K))
    (hQo:IsOpen Q)(hPath:IsPathConnected Q)(h0:(0:ℂ)∈Q)(hβQ:β₀∈Q)
    (hCap:‖β₀‖*(C*Metric.diam K)<L/2)
    (hc4:∀ᶠ j in atTop,‖c j‖<4)(hNear:∀ᶠ j in atTop,nr j<R):
    ∀ᶠ j in atTop,
      let A:=(scalePolynomial d (n j) (σ j)).eval (c j)
      A≠0∧‖c j‖<4∧nr j<R∧
      (∀z∈closure Uplus,‖actualReturn d (n j) (σ j) (c j) z‖<L/2)∧
      (∀z∈closure Q,‖z/A‖<8)∧
      (∀i:ℕ,0 < i → i<n j+1→∀z∈T,
        ‖((criticalIter d (c j))^[i]) (z/A)‖<8∧
        A*((criticalIter d (c j))^[i]) (z/A)∉closure Q)∧
      Linked d (n j+1) (c j) ((fun z:ℂ=>A*z)⁻¹'Q) (a j):=by
  let A j:=(scalePolynomial d (n j) (σ j)).eval (c j)
  let Room(j:ℕ)(S:Sample d (n j+1) (c j) (Z j) (a j) K b B ρ r):Prop:=
    S.source.V⊆ball (0:ℂ) 8∧
    (∀x∈(fun z:ℂ=>Z j*z) ''K,
      ball x (δ*Metric.diam ((fun z:ℂ=>Z j*z) ''K))⊆S.source.E)∧
    Metric.diam S.source.V≤C*Metric.diam ((fun z:ℂ=>Z j*z) ''K)
  let D' j:AdmissibleSource d (n j+1) (c j):=
    if h:∃S,Room j S then h.choose.source else D j
  have hRoom:∀ᶠ j in atTop,∀x∈(fun z:ℂ=>Z j*z) ''K,
      ball x (δ*Metric.diam ((fun z:ℂ=>Z j*z) ''K))⊆(D' j).E:=by
    filter_upwards[hSamples] with j hj
    have hj':∃S,Room j S:=hj
    dsimp[D'];rw[dif_pos hj']
    exact hj'.choose_spec.2.1
  have hu:=actual_moving_chart_compact_fits_recovered_room hA hZ hβ₀ hβ hUp hUfit D' hRoom
  have hq:=actual_moving_chart_compact_fits_recovered_room hA hZ hβ₀ hβ hQc hQfit D' hRoom
  have ht:=actual_moving_chart_compact_fits_recovered_room hA hZ hβ₀ hβ hTc hTfit D' hRoom
  have hL:=actual_recovered_chart_cap_eventual hβ hCap
  have hβj:=hβ.eventually_mem (hQo.mem_nhds hβQ)
  filter_upwards[hSamples,hu,hq,ht,hL,hβj,hc4,hNear] with j hj hu hq ht hLj hβj hcj hNearj
  have hj':∃S,Room j S:=hj
  let S:=hj'.choose
  have hS:Room j S:=hj'.choose_spec
  have hEq:D' j=S.source:=by dsimp[D',S];rw[dif_pos hj']
  rw[hEq] at hu hq ht
  exact actual_recovered_strict_chart_fields hd (hA j) hcj (hZret j) S
    hS.1 hS.2.2 hLj hNearj hu hq ht hPath h0 hβj

end GeneralMultibrot.ActualPrimitiveChartRoomSequenceReentry
