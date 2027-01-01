/- Common finite-rotation mark control, uniformly for all nearby physical
inputs and all cofinal actual model labels. Uses only the marked exterior
point, not equality of raw interior limit maps. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectionRecoverSeed
public import GeneralMultibrot.ActualPrimitiveUniformMatedReturnJetLimit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveUniformMatedReturnJetLimit
namespace GeneralMultibrot.ActualPrimitiveUniformExternalMark
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_mark_ratio_room {m:ℂ}(hm:m≠0){ε:ℝ}(hε:0<ε):
    ∃δ>0,∀x y:ℂ,dist x m<δ→dist y m<δ→‖x/y-1‖<ε:=by
  let δ:=min (‖m‖/4) (ε*‖m‖/8)
  have hmN:0<‖m‖:=norm_pos_iff.2 hm
  have hδ:0<δ:=lt_min (by positivity) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro x y hx hy
  have hyNorm:‖m‖/2<‖y‖:=by
    have hh:=norm_sub_norm_le m y
    have hD:‖m-y‖<‖m‖/4:=by
      rw[norm_sub_rev,←dist_eq_norm]
      exact hy.trans_le (min_le_left _ _)
    linarith
  have hy0:y≠0:=norm_ne_zero_iff.1 (ne_of_gt (lt_trans (by positivity) hyNorm))
  have hxy:‖x-y‖<ε*‖m‖/4:=by
    rw[←dist_eq_norm]
    have hx':dist x m<ε*‖m‖/8:=hx.trans_le (min_le_right _ _)
    have hy':dist m y<ε*‖m‖/8:=by rw[dist_comm];exact hy.trans_le (min_le_right _ _)
    exact (dist_triangle x m y).trans_lt (by linarith)
  rw[show x/y-1=(x-y)/y by field_simp,norm_div]
  apply (div_lt_iff₀ (norm_pos_iff.2 hy0)).2
  have hM:=mul_lt_mul_of_pos_left hyNorm hε
  linarith only [hxy,hM,mul_pos hε hmN]

theorem actual_projection_mark_continuous_at_base
    {d:ℕ}{y:ℂ}{H:ℂ≃ₜℂ}{X:Set ℂ}{q₀:Tan d X}{a' a h b c e:ℝ}{χ:ℂ→ℝ}
    (P:Projection d y H X q₀ a' a h b c e χ)(mark:ℂ):
    Tendsto (fun q=>P.J q mark) (𝓝 q₀) (𝓝 (H mark)):=by
  rw[tendsto_nhds_iff_seq_tendsto]
  intro q hq
  classical
  let q'(n:ℕ):Tan d X:=if q n∈ball q₀ P.ε then q n else q₀
  have hqEq:∀ᶠ n in atTop,q' n=q n:=by
    filter_upwards[hq.eventually_mem (ball_mem_nhds _ P.εpos)] with n hn
    exact if_pos hn
  have hq' :Tendsto q' atTop (𝓝 q₀):=hq.congr' (hqEq.mono fun _ h=>h.symm)
  have hIn:∀n,q' n∈ball q₀ P.ε:=by
    intro n;dsimp[q'];split_ifs with h;exact h;exact mem_ball_self P.εpos
  have hJac:=((P.seq q' hIn hq').2.2.2.1 mark).pt
  exact hJac.congr' (hqEq.mono fun n hn=>congrArg (fun q=>P.J q mark) hn)

theorem actual_moving_normalized_mark_mixed
    {E:Type*}[NormedAddCommGroup E]{q₀:E}
    {H:ℕ→ℂ≃ₜℂ}{H₀:ℂ≃ₜℂ}{D:(ℕ×E)→ℂ≃ₜℂ}{u:(ℕ×E)→ℂ}
    (hD:∀ε>0,∀ᶠ i in atTop×ˢ𝓝 q₀,∀z,dist (D i z) z<ε)
    (hU:Tendsto u (atTop×ˢ𝓝 q₀) (𝓝 1))
    (hH:∀z,Joint (fun j=>⇑(H j)) H₀ z)(hH0:H₀ 0=0)(mark:ℂ):
    Tendsto (fun i:ℕ×E=>u i*(D i (H i.1 mark)-D i (H i.1 0)))
      (atTop×ˢ𝓝 q₀) (𝓝 (H₀ mark)):=by
  have hZ:∀z:ℂ,Tendsto (fun i:ℕ×E=>D i (H i.1 z)) (atTop×ˢ𝓝 q₀) (𝓝 (H₀ z)):=
    fun z=>(actual_near_identity_apply_filter hD ((hH z).pt.comp tendsto_fst)).1
  simpa[hH0] using hU.mul ((hZ mark).sub (hZ 0))
end GeneralMultibrot.ActualPrimitiveUniformExternalMark
