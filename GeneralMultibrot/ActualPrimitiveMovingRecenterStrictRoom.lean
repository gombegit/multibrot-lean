module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveBoundaryProjectionReferenceSequence
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveBoundaryProjectionReferenceSequence
namespace GeneralMultibrot.ActualPrimitiveMovingRecenterStrictRoom
set_option autoImplicit false

theorem actual_recenter_narrow_physical_room_strict
    {d:ℕ}(hd:2≤d){a₀:ℂ}{a:ℕ→ℂ}(ha:Tendsto a atTop (𝓝 a₀))
    {H R:ℂ≃ₜℂ}{J:ℕ→ℂ≃ₜℂ}
    (hInv:∀z,Joint (fun j=>⇑((J j).symm)) R.symm z)
    (hFill:R ''filledJuliaSet d a₀=H ''filledJuliaSet d a₀)
    (hExt:∀z∉filledJuliaSet d a₀,R z=H z)
    {W:Set ℂ}(hW:IsCompact (closure W)){t:ℝ}
    (hCap:∀z∈closure W,Real.exp (matedGreen d a₀ H z)<t):
    ∀ᶠ j in atTop,∀z,J j z∈W→Real.exp (greenPotential d (a j) z)<t:=by
  have hSame:=actual_same_filled_exterior_green hd hFill hExt
  have hRoom:∀ᶠ j in atTop,∀w∈closure W,
      Real.exp (greenPotential d (a j) ((J j).symm w))<t:=by
    apply GeneralMultibrot.eventually_forall_on_compact hW
    intro w hw
    have hL:Tendsto (fun q:ℕ × ℂ=>greenPotential d (a q.1) ((J q.1).symm q.2))
        (atTop×ˢ𝓝 w) (𝓝 (matedGreen d a₀ H w)):=by
      rw[←hSame]
      have hfst : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 w) atTop := tendsto_fst
      have hsnd : Tendsto (fun q:ℕ × ℂ=>(J q.1).symm q.2) (atTop ×ˢ 𝓝 w) (𝓝 (R.symm w)) := hInv w
      have hp := (ha.comp hfst).prodMk_nhds hsnd
      have hg := ((continuous_greenPotential d hd).tendsto (a₀,R.symm w)).comp hp
      exact hg
    exact (Real.continuous_exp.continuousAt.tendsto.comp hL).eventually_mem
      (Iio_mem_nhds (hCap w hw))
  filter_upwards[hRoom] with j hj z hz
  have he:=hj (J j z) (subset_closure hz)
  rw[(J j).symm_apply_apply] at he
  exact he
end GeneralMultibrot.ActualPrimitiveMovingRecenterStrictRoom
