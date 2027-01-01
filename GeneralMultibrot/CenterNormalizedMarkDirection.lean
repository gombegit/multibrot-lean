/- A genuine fixed mark of the actual closed center Fatou chart supplies
the corresponding unit direction in any normalized interior BasinDisc.
Only rotation uniqueness is needed; center local connectivity is already
proved by the actual center chart theorem. -/
module
public import GeneralMultibrot.CenterInternalFixedMarks
public import GeneralMultibrot.ActualBasinBlaschke

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterInternalFixedMarks
open GeneralMultibrot.ActualBasinBlaschke
namespace GeneralMultibrot.CenterNormalizedMarkDirection
set_option maxHeartbeats 1000000

theorem actual_closed_mark_normalized_direction {d:ℕ} (hd:2≤d)
    {U:Set ℂ} (hU:IsOpen U) {a:ℂ} (C:ClosedPhaseChart U a)
    (G:BasinDisc U a) {F:ℂ→ℂ} (hχ:ℂ)
    (hReturn:∀ w∈closedBall (0:ℂ) 1,F (C.H w)=C.H (w^d))
    (hB:∀ w∈ball (0:ℂ) 1,G.φ (F (G.ψ w))=hχ*w^d)
    {z:ℂ} (hz:z∈frontier U) (hfix:F z=z) :
    ∃ η:ℂ,‖η‖=1 ∧ hχ*(-η)^d= -η ∧
      Tendsto (fun x:ℝ=>G.ψ (η*(x:ℂ))) (𝓝[>] (-1)) (𝓝 z) := by
  let D := ball (0:ℂ) 1
  let B := G.φ∘C.H
  have hBh : DifferentiableOn ℂ B D := G.normφ.differentiableOn.comp C.holo C.bijInner.mapsTo
  have hBbij : BijOn B D D := G.normφ.bijOn.comp C.bijInner
  have hB0 : B 0=0 := by change G.φ (C.H 0)=0;rw [C.base,G.normφ.map_base]
  obtain ⟨u,hu⟩ := TauCeti.exists_eqOn_const_mul_of_image_eq_ball_of_apply_eq_zero
    isOpen_ball differentiableOn_id hBh injective_id.injOn hBbij.injOn (by simp) hBbij.image_eq (mem_ball_self one_pos) rfl hB0
  let ξ : ℂ := u
  have hξ : ‖ξ‖=1 := Circle.norm_coe u
  have hξne : ξ≠0 := norm_pos_iff.mp (hξ.symm ▸ one_pos)
  have hφH (w:ℂ) (hw:w∈D) : G.φ (C.H w)=ξ*w := hu hw
  have hψH (w:ℂ) (hw:w∈D) : G.ψ (ξ*w)=C.H w := by
    rw [←hφH w hw]
    exact G.inv.2 (C.bijInner.mapsTo hw)
  have hχξ : hχ*ξ^d=ξ := by
    let v : ℂ := (1/2:ℝ)
    have hv : v∈D := by rw [mem_ball_zero_iff];norm_num [v]
    have hvne : v≠0 := by norm_num [v]
    have hvPow : v^d∈D := mem_ball_zero_iff.mpr (by
      rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hv) (by omega))
    have hξv : ξ*v∈D := by rw [mem_ball_zero_iff,norm_mul,hξ,one_mul];exact mem_ball_zero_iff.mp hv
    have he := hB (ξ*v) hξv
    rw [hψH v hv,hReturn v (ball_subset_closedBall hv),hφH _ hvPow,mul_pow,←mul_assoc] at he
    exact mul_right_cancel₀ (pow_ne_zero d hvne) he.symm
  have hzCl : z∈closure U := frontier_subset_closure hz
  obtain ⟨w,hw,hwz⟩ := C.bijClosed.surjOn hzCl
  have hw1 : ‖w‖=1 := by
    have hle := mem_closedBall_zero_iff.mp hw
    apply le_antisymm hle
    by_contra! hlt
    have hwU := C.bijInner.mapsTo (mem_ball_zero_iff.mpr hlt)
    have hzU := hwz ▸ hwU
    have hn := hz.2
    rw [hU.interior_eq] at hn
    exact hn hzU
  have hwpow : w^d=w := by
    have hwPow : w^d∈closedBall (0:ℂ) 1 := by
      rw [mem_closedBall_zero_iff,norm_pow,hw1,one_pow]
    apply C.bijClosed.injOn hwPow hw
    rw [←hReturn w hw,hwz,hfix]
  let η := -(ξ*w)
  have hη : ‖η‖=1 := by dsimp [η];rw [norm_neg,norm_mul,hξ,hw1,mul_one]
  have hηχ : hχ*(-η)^d= -η := by dsimp [η];rw [neg_neg,mul_pow,←mul_assoc,hχξ,hwpow]
  have hArg (x:ℝ) (hx:x∈Ioo (-1:ℝ) 0) : -w*(x:ℂ)∈D := by
    rw [mem_ball_zero_iff,norm_mul,norm_neg,hw1,one_mul,norm_real,Real.norm_of_nonpos hx.2.le]
    linarith [hx.1]
  have hEq : ∀ᶠ x:ℝ in 𝓝[>] (-1:ℝ),G.ψ (η*(x:ℂ))=C.H (-w*(x:ℂ)) := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (-1:ℝ)<0 by norm_num))] with x hx hx'
    have h := hψH _ (hArg x ⟨hx,hx'⟩)
    simpa [η,mul_assoc,neg_mul,mul_neg] using h
  have hW : Tendsto (fun x:ℝ=> -w*(x:ℂ)) (𝓝[>] (-1:ℝ)) (𝓝 w) := by
    have hc : Continuous (fun x:ℝ=> -w*(x:ℂ)) := by fun_prop
    have h := hc.continuousAt.tendsto (x:=(-1:ℝ))
    simpa using h.mono_left nhdsWithin_le_nhds
  have hW' : Tendsto (fun x:ℝ=> -w*(x:ℂ)) (𝓝[>] (-1:ℝ)) (𝓝[closedBall 0 1] w) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hW,?_⟩
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (-1:ℝ)<0 by norm_num))] with x hx hx'
    exact ball_subset_closedBall (hArg x ⟨hx,hx'⟩)
  have hC := (show Tendsto C.H (𝓝[closedBall 0 1] w) (𝓝 (C.H w)) from C.cont w hw).comp hW'
  rw [hwz] at hC
  exact ⟨η,hη,hηχ,hC.congr' (hEq.mono fun x hx=>hx.symm)⟩

end GeneralMultibrot.CenterNormalizedMarkDirection
