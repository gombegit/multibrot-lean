/- Fixed physical cap chosen strictly below the uniform same-multiplier
alignment cap is contained cofinally in the true moving-model cap.
Only joint exterior-correct raw reference inverses and exact Green
continuity are needed. SOURCE ONLY. -/
module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveBoundaryProjectionReferenceFullTan
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
namespace GeneralMultibrot.ActualPrimitiveCommonPhysicalCapInMovingModels

theorem actual_common_physical_cap_in_moving_models
    {d:ℕ}(hd:2≤d){y:ℂ}{a:ℕ→ℂ}(ha:Tendsto a atTop (𝓝 y))
    {H G:ℂ≃ₜℂ}{R:ℕ→ℂ≃ₜℂ}
    (hR:∀z,Joint (fun j=>⇑((R j).symm)) G.symm z)
    (hGreen:∀z,matedGreen d y G z=matedGreen d y H z)
    {C:Set ℂ}(hC:IsCompact C){E e:ℝ}(hEe:E<e)
    (hCap:∀z∈C,matedGreen d y H z≤E):
    ∀ᶠ j in atTop,∀z∈C,matedGreen d (a j) (R j) z<e:=by
  apply GeneralMultibrot.eventually_forall_on_compact hC
  intro z hz
  have hT:Tendsto (fun v:ℕ × ℂ=>matedGreen d (a v.1) (R v.1) v.2)
      (atTop×ˢ𝓝 z) (𝓝 (matedGreen d y G z)):=
    by
      have hfst : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
      have hsnd : Tendsto (fun u : ℕ × ℂ => (R u.1).symm u.2) (atTop ×ˢ 𝓝 z) (𝓝 (G.symm z)) := hR z
      have hp := (ha.comp hfst).prodMk_nhds hsnd
      have hg := ((continuous_greenPotential d hd).tendsto (y,G.symm z)).comp hp
      exact hg
  exact hT.eventually_mem (Iio_mem_nhds (by rw[hGreen];exact (hCap z hz).trans_lt hEe))
end GeneralMultibrot.ActualPrimitiveCommonPhysicalCapInMovingModels
