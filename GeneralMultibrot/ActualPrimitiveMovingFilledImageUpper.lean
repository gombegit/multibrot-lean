/- Uniform upper containment of actual model filled sets under a
genuine jointly convergent family of exterior-normalized charts.
Only upper semicontinuity is used, never interior continuity of
straightening. The model parameters may move through the boundary. -/
module
public import GeneralMultibrot.ActualJuliaConnectivity
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveMovingFilledImageUpper
set_option maxHeartbeats 2500000

theorem actual_moving_filled_image_upper {ι:Type*}(l:Filter ι)
    {d:ℕ}(hd:2≤d){a:ι→ℂ}{y:ℂ}(ha:Tendsto a l (𝓝 y))
    {J:ι→ℂ→ℂ}{G:ℂ→ℂ}
    (hJ:∀z:ℂ,Tendsto (fun u:ι × ℂ=>J u.1 u.2) (l×ˢ𝓝 z) (𝓝 (G z)))
    {O:Set ℂ}(hO:IsOpen O)(hGO:G ''filledJuliaSet d y⊆O):
    ∀ᶠ i in l,J i ''filledJuliaSet d (a i)⊆O:=by
  let C:=closedBall (0:ℂ) (‖y‖+2)
  have hC:IsCompact C:=isCompact_closedBall _ _
  have haBound:∀ᶠ i in l,filledJuliaSet d (a i)⊆C:=by
    filter_upwards[(continuous_norm.continuousAt.tendsto.comp ha).eventually_mem
      (Iio_mem_nhds (show ‖y‖<‖y‖+1 by linarith))] with i hi
    change ‖a i‖ < ‖y‖+1 at hi
    exact (filledJuliaSet_subset_closedBall hd (a i)).trans
      (closedBall_subset_closedBall (by linarith))
  have hEv:∀ᶠ i in l,∀z∈C,z∈filledJuliaSet d (a i)→J i z∈O:=by
    suffices h : ∀ᶠ u : ι × ℂ in l ×ˢ 𝓝ˢ C,
        u.2 ∈ filledJuliaSet d (a u.1) → J u.1 u.2 ∈ O from
      h.curry.mono (fun _ hi => hi.self_of_nhdsSet)
    apply hC.mem_prod_nhdsSet_of_forall
    intro z hz
    change ∀ᶠ u : ι × ℂ in l ×ˢ 𝓝 z, u.2 ∈ filledJuliaSet d (a u.1) → J u.1 u.2 ∈ O
    by_cases hzK:z∈filledJuliaSet d y
    · exact ((hJ z).eventually_mem (hO.mem_nhds (hGO (mem_image_of_mem G hzK)))).mono
        (fun u hu _=>hu)
    · have hzPos:=greenPotential_pos_of_not_mem_filled hd hzK
      have hPair : Tendsto (fun u : ι × ℂ => (a u.1, u.2)) (l ×ˢ 𝓝 z) (𝓝 (y, z)) :=
        (ha.comp tendsto_fst).prodMk_nhds tendsto_snd
      have hPot:Tendsto (fun u:ι × ℂ=>greenPotential d (a u.1) u.2) (l×ˢ𝓝 z)
          (𝓝 (greenPotential d y z)):=
        by simpa only [Function.comp_def] using ((continuous_greenPotential d hd).tendsto (y, z)).comp hPair
      filter_upwards[hPot.eventually_mem (Ioi_mem_nhds hzPos)] with u hu hFill
      change 0 < greenPotential d (a u.1) u.2 at hu
      rw[greenPotential_zero_of_mem_filled hd hFill] at hu
      exact (lt_irrefl (0:ℝ) hu).elim
  filter_upwards[haBound,hEv] with i hi hi'
  rintro _ ⟨z,hz,rfl⟩
  exact hi' z (hi hz) hz

/-- Global exterior agreement is enough to identify the model filled
image, even if the raw normalized QC limit is not hybrid on the
whole interior. -/
theorem actual_equal_filled_image_from_exterior {d:ℕ}{y:ℂ}(G H:ℂ≃ₜℂ)
    (hExt:∀z∉filledJuliaSet d y,G z=H z):
    G ''filledJuliaSet d y=H ''filledJuliaSet d y:=by
  have he:G ''(filledJuliaSet d y)ᶜ=H ''(filledJuliaSet d y)ᶜ:=image_congr hExt
  rw [G.image_compl,H.image_compl] at he
  exact compl_injective he

end GeneralMultibrot.ActualPrimitiveMovingFilledImageUpper
