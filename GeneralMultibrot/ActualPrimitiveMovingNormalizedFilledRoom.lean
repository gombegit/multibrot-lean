/- The actual normalized moving projector charts preserve a uniform
physical filled-core room near a base point. This uses literal
principal displacement, scale, and marked anchor, jointly convergent
raw reference charts, and only the true upper semicontinuity of
model filled sets. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingFilledImageUpper
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMovingFilledImageUpper
namespace GeneralMultibrot.ActualPrimitiveMovingNormalizedFilledRoom
set_option maxHeartbeats 3000000

theorem actual_moving_normalized_filled_room {E:Type*}[TopologicalSpace E]
    {d:ℕ}(hd:2≤d){y:ℂ}{a:ℕ→ℂ}(ha:Tendsto a atTop (𝓝 y))
    {R:ℕ→ℂ≃ₜℂ}{G H:ℂ≃ₜℂ}
    (hR:∀z:ℂ,Joint (fun j=>⇑(R j)) G z)
    (hExt:∀z∉filledJuliaSet d y,G z=H z)
    {p₀:E}{D:(ℕ×E)→ℂ≃ₜℂ}{u:(ℕ×E)→ℂ}
    (hD:∀ε>0,∀ᶠ i in atTop×ˢ𝓝 p₀,∀z,dist (D i z) z<ε)
    (hAnchor:Tendsto (fun i:ℕ×E=>D i (R i.1 0)) (atTop×ˢ𝓝 p₀) (𝓝 0))
    (hu:Tendsto u (atTop×ˢ𝓝 p₀) (𝓝 1))
    {O:Set ℂ}(hO:IsOpen O)(hKO:H ''filledJuliaSet d y⊆O):
    ∀ᶠ i in atTop×ˢ𝓝 p₀,
      (fun z:ℂ=>u i*(D i (R i.1 z)-D i (R i.1 0))) ''filledJuliaSet d (a i.1)⊆O:=by
  let F:Filter (ℕ×E):=atTop×ˢ𝓝 p₀
  let J:(ℕ×E)→ℂ→ℂ:=fun i z=>u i*(D i (R i.1 z)-D i (R i.1 0))
  have hJ(z:ℂ):Tendsto (fun v:(ℕ×E) × ℂ=>J v.1 v.2) (F×ˢ𝓝 z) (𝓝 (G z)):=by
    have hr:Tendsto (fun v:(ℕ×E) × ℂ=>R v.1.1 v.2) (F×ˢ𝓝 z) (𝓝 (G z)):=
      (hR z).comp ((tendsto_fst.comp tendsto_fst).prodMk tendsto_snd)
    have hDr:Tendsto (fun v:(ℕ×E) × ℂ=>D v.1 (R v.1.1 v.2)) (F×ˢ𝓝 z) (𝓝 (G z)):=by
      rw [Metric.tendsto_nhds] at hr ⊢
      intro ε hε
      filter_upwards[(tendsto_fst.eventually (hD (ε/2) (half_pos hε))),hr (ε/2) (half_pos hε)] with v hv hv'
      exact (dist_triangle (D v.1 (R v.1.1 v.2)) (R v.1.1 v.2) (G z)).trans_lt
        (by linarith [hv (R v.1.1 v.2)])
    simpa [J,one_mul,sub_zero] using (hu.comp tendsto_fst).mul
      (hDr.sub (hAnchor.comp tendsto_fst))
  have hGO:G ''filledJuliaSet d y⊆O:=by rw [actual_equal_filled_image_from_exterior G H hExt];exact hKO
  exact actual_moving_filled_image_upper F hd (ha.comp tendsto_fst) hJ hO hGO

end GeneralMultibrot.ActualPrimitiveMovingNormalizedFilledRoom
