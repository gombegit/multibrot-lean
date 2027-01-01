/- Relative sizes of actual marked continua under any two univalent
disk coordinates. The estimate uses the complete two-point Koebe
bounds, thus retains the correct relative diameter at all scales. -/
module
public import GeneralMultibrot.ActualCompactDiskBiLipschitz
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_disk_image_diam_bilip {r:ℝ}(hr:0≤r)(hr1:r<1)
    {f:ℂ→ℂ}(hf:DifferentiableOn ℂ f (ball (0:ℂ) 1))
    (hi:InjOn f (ball (0:ℂ) 1)) {K:Set ℂ}
    (hK:IsCompact K)(hKr:K⊆closedBall (0:ℂ) r):
    let α:=(1-r)^2/(8*(1+r)^3)
    let β:=(1+r)/(1-r)^3
    α*‖deriv f 0‖*Metric.diam K≤Metric.diam (f '' K)∧
      Metric.diam (f '' K)≤β*‖deriv f 0‖*Metric.diam K:=by
  intro α β
  obtain ⟨hα,hβ,H⟩:=actual_compact_disk_bilip hr hr1 hf hi
  have hSub:K⊆ball (0:ℂ) 1:=hKr.trans (closedBall_subset_ball hr1)
  have hF:IsCompact (f '' K):=hK.image_of_continuousOn (hf.continuousOn.mono hSub)
  have hD:0<‖deriv f 0‖:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn
    isOpen_ball hf hi (mem_ball_self one_pos))
  have hA:0<α*‖deriv f 0‖:=mul_pos hα hD
  have hB:0<β*‖deriv f 0‖:=mul_pos hβ hD
  constructor
  · have hBound:Metric.diam K≤Metric.diam (f '' K)/(α*‖deriv f 0‖):=
      Metric.diam_le_of_forall_dist_le (by positivity) (fun x hx y hy=>
        (le_div_iff₀ hA).2 (by
          rw [mul_comm]
          exact (H x (hKr hx) y (hKr hy)).1.trans (Metric.dist_le_diam_of_mem hF.isBounded
            (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))))
    rw [mul_comm]
    exact (le_div_iff₀ hA).1 hBound
  · apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (H x (hKr hx) y (hKr hy)).2.trans
      (mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hK.isBounded hx hy) hB.le)

/-- Uniform relative size transfer between true conformal coordinates
on a common compact disk. Both f and g may have arbitrary nonzero
derivative at the origin; they cancel. -/
theorem actual_disk_relative_diam_transfer {r:ℝ}(hr:0≤r)(hr1:r<1)
    {f g:ℂ→ℂ}(hf:DifferentiableOn ℂ f (ball (0:ℂ) 1))(hfi:InjOn f (ball (0:ℂ) 1))
    (hg:DifferentiableOn ℂ g (ball (0:ℂ) 1))(hgi:InjOn g (ball (0:ℂ) 1))
    {K Y:Set ℂ}(hK:IsCompact K)(hY:IsCompact Y)(hYK:Y⊆K)
    (hKr:K⊆closedBall (0:ℂ) r){δ:ℝ}(hδ:0≤δ)
    (hDiam:δ*Metric.diam (f '' K)≤Metric.diam (f '' Y)):
    let α:=(1-r)^2/(8*(1+r)^3)
    let β:=(1+r)/(1-r)^3
    (α/β)^2*δ*Metric.diam (g '' K)≤Metric.diam (g '' Y):=by
  intro α β
  have hα:0<α:=by dsimp[α];positivity
  have hβ:0<β:=by dsimp[β];positivity
  have hfD:0<‖deriv f 0‖:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf hfi (mem_ball_self one_pos))
  have hgD:0<‖deriv g 0‖:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hg hgi (mem_ball_self one_pos))
  have HfK:=actual_disk_image_diam_bilip hr hr1 hf hfi hK hKr
  have HfY:=actual_disk_image_diam_bilip hr hr1 hf hfi hY (hYK.trans hKr)
  have HgK:=actual_disk_image_diam_bilip hr hr1 hg hgi hK hKr
  have HgY:=actual_disk_image_diam_bilip hr hr1 hg hgi hY (hYK.trans hKr)
  have hF:δ*α*Metric.diam K≤β*Metric.diam Y:=by
    apply (mul_le_mul_iff_right₀ hfD).1
    calc
      _=δ*(α*‖deriv f 0‖*Metric.diam K):=by ring
      _≤δ*Metric.diam (f '' K):=mul_le_mul_of_nonneg_left HfK.1 hδ
      _≤Metric.diam (f '' Y):=hDiam
      _≤β*‖deriv f 0‖*Metric.diam Y:=HfY.2
      _=_:=by ring
  have hG:α^2*δ*Metric.diam (g '' K)≤β^2*Metric.diam (g '' Y):=by
    calc
      _≤α^2*δ*(β*‖deriv g 0‖*Metric.diam K):=
        mul_le_mul_of_nonneg_left HgK.2 (by positivity)
      _=(α*β*‖deriv g 0‖)*(δ*α*Metric.diam K):=by ring
      _≤(α*β*‖deriv g 0‖)*(β*Metric.diam Y):=mul_le_mul_of_nonneg_left hF (by positivity)
      _=β^2*(α*‖deriv g 0‖*Metric.diam Y):=by ring
      _≤_:=mul_le_mul_of_nonneg_left HgY.1 (by positivity)
  apply (mul_le_mul_iff_right₀ (pow_pos hβ 2)).1
  calc
    _=α^2*δ*Metric.diam (g '' K):=by field_simp [hβ.ne'] <;> ring
    _≤β^2*Metric.diam (g '' Y):=hG
    _=_:=by ring

end GeneralMultibrot.ActualNormalizedFilledEnd
