/- A small fixed moving-model closed Green sublevel fits in the
original physical operating slice cofinally. This follows from
uniform support bounds and the actual inverse-chart joint limit,
not from assumed interior continuity of Julia sets. SOURCE ONLY. -/
module
public import GeneralMultibrot.CompactFilter
public import GeneralMultibrot.ActualPrimitiveUniformMatedGreenSupport
public import GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
public import GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveMatedFixedCapChoice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveUniformMatedGreenSupport
namespace GeneralMultibrot.ActualPrimitiveMovingReferenceCapRoom
set_option autoImplicit false

theorem actual_moving_reference_cap_room
    {d:ℕ}(hd:2≤d){y₀:ℂ}{y:ℕ→ℂ}(hy:∀j,y j∈multibrotSet d)
    (hyLim:Tendsto y atTop (𝓝 y₀))
    {H G:ℂ≃ₜℂ}{R:ℕ→ℂ≃ₜℂ}
    (hRJ:∀z,Joint (fun j=>⇑(R j)) G z)
    (hRI:∀z,Joint (fun j=>⇑((R j).symm)) G.symm z)
    (hGreen:∀z,matedGreen d y₀ G z=matedGreen d y₀ H z)
    {X:Set ℂ}(hX:IsOpen X){s ξ:ℝ}(hs:s<ξ)(hCap:cap d y₀ H ξ⊆X):
    ∀ᶠ j in atTop,{z:ℂ|matedGreen d (y j) (R j) z≤s}⊆X:=by
  obtain ⟨B,hB,hNorm⟩:=actual_uniform_mated_green_support hd hy hRJ s
  let K:=closedBall (0:ℂ) B∩Xᶜ
  have hK:IsCompact K:=(isCompact_closedBall _ _).inter_right hX.isClosed_compl
  have hUniform:∀ᶠ j in atTop,∀z∈K,s<matedGreen d (y j) (R j) z:=by
    apply GeneralMultibrot.eventually_forall_on_compact hK
    intro z hz
    have hGZ:ξ≤matedGreen d y₀ G z:=by
      rw[hGreen]
      exact le_of_not_gt fun h=>hz.2 (hCap h)
    have hT:Tendsto (fun u:ℕ × ℂ=>matedGreen d (y u.1) (R u.1) u.2)
        (atTop×ˢ𝓝 z) (𝓝 (matedGreen d y₀ G z)):=
      by
        have hfst : Tendsto (@Prod.fst ℕ ℂ) (atTop ×ˢ 𝓝 z) atTop := tendsto_fst
        have hsnd : Tendsto (fun u : ℕ × ℂ => (R u.1).symm u.2) (atTop ×ˢ 𝓝 z) (𝓝 (G.symm z)) := hRI z
        have hp := (hyLim.comp hfst).prodMk_nhds hsnd
        have hg := ((continuous_greenPotential d hd).tendsto (y₀,G.symm z)).comp hp
        exact hg
    exact hT.eventually_mem (Ioi_mem_nhds (hs.trans_le hGZ))
  filter_upwards[hNorm,hUniform] with j hj hjK z hz
  by_contra hzo
  have hzK:z∈K:=⟨mem_closedBall_zero_iff.2 (hj z hz),hzo⟩
  exact (not_lt_of_ge hz) (hjK z hzK)

end GeneralMultibrot.ActualPrimitiveMovingReferenceCapRoom
