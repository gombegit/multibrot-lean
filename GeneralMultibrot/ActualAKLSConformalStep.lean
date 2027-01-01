/- Uniform pseudohyperbolic steps near the disk circle have vanishing
physical Euclidean length in any bounded conformal disk. Actual Koebe
quarter and growth replace any regularity assumption on its boundary. -/
module
public import GeneralMultibrot.UnboundedCenterPick
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.UnboundedKoebeGrowth

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.UnboundedCenterPick
open GeneralMultibrot.UnboundedKoebeGrowth
namespace GeneralMultibrot.ActualAKLSConformalStep
set_option maxHeartbeats 2600000

/-- Actual conformal disk coordinates shrink any bounded
pseudohyperbolic displacement at marks tending to the unit circle. -/
theorem actual_conformal_disk_bounded_steps_shrink {U:Set ℂ}
    (hU:IsOpen U)(hUb:Bornology.IsBounded U){a:ℂ}(D:DiskCoordinates U a)
    {w:ℕ→ℂ}(hw:∀j,‖w j‖ < 1)(hRad:Tendsto (fun j=>‖w j‖) atTop (𝓝 1))
    {κ:ℝ}(hκ:0≤κ)(hκ₁:κ < 1)
    (hSmall:∀j,‖φ (w j) (w (j+1))‖ ≤ κ):
    Tendsto (fun j=>dist (D.φ (w (j+1))) (D.φ (w j))) atTop (𝓝 0):=by
  let g(j:ℕ):ℂ→ℂ:=D.φ∘φ (-w j)
  let t(j:ℕ):ℂ:=φ (w j) (w (j+1))
  let x(j:ℕ):ℂ:=D.φ (w j)
  let A(j:ℕ):ℝ:=‖deriv (g j) 0‖
  have hn(j:ℕ):‖-w j‖ < 1:=by simpa using hw j
  have hMap(j:ℕ):MapsTo (φ (-w j)) (ball (0:ℂ) 1) (ball (0:ℂ) 1):=
    fun v hv=>mem_ball_zero_iff.2 (φ_lt (hn j) (mem_ball_zero_iff.1 hv))
  have hMd(j:ℕ):DifferentiableOn ℂ (g j) (ball (0:ℂ) 1):=
    D.φd.comp (φ_diff (hn j)) (hMap j)
  have hMi(j:ℕ):InjOn (g j) (ball (0:ℂ) 1):=by
    intro z hz y hy he
    have hh:=D.φb.injOn (hMap j hz) (hMap j hy) he
    have hh' := congrArg (φ (w j)) hh
    simpa only [show φ (w j) (φ (-w j) z)=z from by
        simpa only [neg_neg] using φ_neg (hn j) (mem_ball_zero_iff.1 hz),
      show φ (w j) (φ (-w j) y)=y from by
        simpa only [neg_neg] using φ_neg (hn j) (mem_ball_zero_iff.1 hy)] using hh'
  have hGmap(j:ℕ):MapsTo (g j) (ball (0:ℂ) 1) U:=D.φb.mapsTo.comp (hMap j)
  have hx0(j:ℕ):g j 0=x j:=by simp [g,x,φ]
  have hxU(j:ℕ):x j∈U:=D.φb.mapsTo (mem_ball_zero_iff.2 (hw j))
  have hApos(j:ℕ):0<A j:=norm_pos_iff.2
    (GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball (hMd j) (hMi j) (mem_ball_self one_pos))
  have hAt:Tendsto A atTop (𝓝 0):=by
    apply tendsto_order.2
    refine ⟨fun r hr=>Eventually.of_forall fun j=>hr.trans_le (hApos j).le,?_⟩
    intro ε hε
    by_contra h
    obtain ⟨s,hs,hS⟩:=exists_seq_forall_of_frequently (not_eventually.1 h)
    obtain ⟨p,hp,v,hv,hLim⟩:=hUb.isCompact_closure.tendsto_subseq (x:=fun j=>x (s j))
      (fun j=>subset_closure (hxU (s j)))
    let k:=s∘v
    have hk:Tendsto k atTop atTop:=hs.comp hv.tendsto_atTop
    have hLim':Tendsto (fun j=>x (k j)) atTop (𝓝 p):=hLim
    have hBall(j:ℕ):ball (x (k j)) (ε/4)⊆U:=by
      have hh:=GeneralMultibrot.KoebeQuarter.quarter' (a:=0) (r:=1) one_pos (hMd (k j)) (hMi (k j))
      rw [hx0,one_mul] at hh
      exact (ball_subset_ball (div_le_div_of_nonneg_right (le_of_not_gt (hS (v j))) (by norm_num))).trans
        (hh.trans (image_subset_iff.2 (hGmap (k j))))
    obtain ⟨j,hj⟩:=(hLim'.eventually (ball_mem_nhds p (show 0 < ε/4 by positivity))).exists
    have hpU:p∈U:=hBall j (by simpa [mem_ball,dist_comm] using hj)
    have hΨ:=D.ψd.continuousOn.continuousAt (hU.mem_nhds hpU)
    have hNorm:Tendsto (fun j=>‖w (k j)‖) atTop (𝓝 ‖D.ψ p‖):=by
      have hW:∀j,D.ψ (x (k j))=w (k j):=fun j=>D.right _ (mem_ball_zero_iff.2 (hw _))
      simpa only [Function.comp_def,hW] using (hΨ.tendsto.comp hLim').norm
    have he:=tendsto_nhds_unique hNorm (hRad.comp hk)
    have hContra:=mem_ball_zero_iff.1 (D.ψb.mapsTo hpU)
    rw [he] at hContra
    exact lt_irrefl _ hContra
  have hT(j:ℕ):‖t j‖ < 1:=(hSmall j).trans_lt hκ₁
  have hxSucc(j:ℕ):g j (t j)=x (j+1):=by simp only [g,t,x,Function.comp_apply,φ_neg (hw j) (hw (j+1))]
  refine squeeze_zero (fun _=>dist_nonneg) (g:=fun j=>A j*κ/(1-κ)^2) ?_ ?_
  · intro j
    change dist (x (j+1)) (x j) ≤ A j*κ/(1-κ)^2
    rw [←hx0 j,←hxSucc j,dist_eq_norm]
    have hGrowth:=growth (hMd j) (hMi j) (hT j)
    refine hGrowth.trans ?_
    have hDen:0 < (1-κ)^2:=sq_pos_of_pos (sub_pos.2 hκ₁)
    have hDen':0 < (1-‖t j‖)^2:=sq_pos_of_pos (sub_pos.2 (hT j))
    apply (div_le_div_iff₀ hDen' hDen).2
    have hComp:(1-κ)^2≤(1-‖t j‖)^2:=pow_le_pow_left₀ (by linarith) (by linarith [hSmall j]) 2
    calc
      A j*‖t j‖*(1-κ)^2 ≤ (A j*κ)*(1-κ)^2:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hSmall j) (norm_nonneg _)) (sq_nonneg _)
      _ ≤ (A j*κ)*(1-‖t j‖)^2:=mul_le_mul_of_nonneg_left hComp (mul_nonneg (norm_nonneg _) hκ)
  · simpa using (hAt.mul_const κ).div_const ((1-κ)^2)

end GeneralMultibrot.ActualAKLSConformalStep
