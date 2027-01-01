/- Physical logarithm variation on the actual center base wire.
Source ArmLoop.lean var_arm, var_circle, var_S₀, generalized to
actual phase charts in every unicritical degree. -/
module
public import GeneralMultibrot.UnboundedActualArmMetric
public import GeneralMultibrot.UnboundedLogGrowth

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.UnboundedActualCenterNetLift
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedActualCenterArmLength
open GeneralMultibrot.UnboundedActualArmMetric
open GeneralMultibrot.UnboundedActualBaseWireNet
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedPLYNetLoop (S₀)
open GeneralMultibrot.UnboundedLogGrowth
open GeneralMultibrot.CanonicalWinding (log_unique)
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
namespace GeneralMultibrot.UnboundedActualBaseLogVariation
set_option maxHeartbeats 2500000

lemma exp_S₀ {t:ℝ} (h0:0≤t) (h1:t≤Real.log 2):exp (-(t:ℂ))∈S₀:=by
  right
  refine ⟨Real.exp (-t),⟨?_,by rw [Real.exp_le_one_iff];linarith⟩,by push_cast;rfl⟩
  have h:=Real.exp_le_exp.2 (show -Real.log 2≤-t by linarith)
  rwa [Real.exp_neg,Real.exp_log two_pos,←one_div] at h

lemma half_exp : exp (-(Real.log 2:ℂ))=(1/2:ℂ):=by
  rw [←ofReal_neg,←ofReal_exp,Real.exp_neg,Real.exp_log two_pos]
  push_cast;norm_num

lemma arm_tail_bound {d:ℕ} (hd:2≤d) {A:ℂ→ℂ}
    (hA:DifferentiableOn ℂ A {z:ℂ|0<z.re}) (hm:∀ y∈H,‖A y‖<1)
    {L:ℝ} (hLength:∀ J:ℕ,∫ s in (Real.log 2/(d:ℝ)^J)..Real.log 2,vel A s≤L)
    {t:ℝ} (ht:0<t) (ht':t≤Real.log 2):
    ∫ s in t..Real.log 2,vel A s≤L:=by
  set T:=Real.log 2
  have hT:0<T:=Real.log_pos (by norm_num)
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  obtain ⟨J,hJ⟩:=((tendsto_pow_atTop_atTop_of_one_lt hd1).eventually_ge_atTop (T/t)).exists
  have hD:0<(d:ℝ)^J:=by positivity
  have hle:T/(d:ℝ)^J≤t:=by rw [div_le_iff₀ hD];rw [div_le_iff₀ ht] at hJ;nlinarith
  have h0:0<T/(d:ℝ)^J:=by positivity
  have h2:=intervalIntegral.integral_nonneg (μ:=volume) hle (fun x hx=>vel_nonneg hm (h0.le.trans hx.1))
  have he:=intervalIntegral.integral_add_adjacent_intervals (vel_int hA hm h0 hle) (vel_int hA hm ht ht')
  exact (by have h3:=hLength J;linarith)

/-- Rate of actual logarithm along the radial arm from uniform
embedded-disk radius r at its physical points. -/
theorem var_arm {A Q g:ℂ→ℂ} {Y:Set ℂ} (hQ:Univ Y Q)
    (hA:DifferentiableOn ℂ A {z:ℂ|0<z.re})
    (hAc:ContinuousOn A H) (hm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=g (exp (-y)))
    {r:ℝ} (hr0:0<r) (hr1:r≤1)
    (hInj:∀ b∈S₀,∀ P:ℂ→ℂ,Univ Y P→P 0=g b→InjOn P (ball 0 r))
    {w:ℂ} (hw:w∉Y) {ℓ:ℂ→ℂ} (hℓ:ContinuousOn ℓ (closedBall 0 1))
    (hℓe:∀ b:ℂ,‖b‖≤1→exp (ℓ b)=g b-w)
    {s:ℝ} (hs:0<s) (hs':s≤Real.log 2):
    ‖ℓ (exp (-(s:ℂ)))-ℓ (1/2)‖≤(2/r)*∫ t in s..Real.log 2,vel A t:=by
  obtain ⟨Φ,hΦ,hΦe⟩:=exists_logP hQ hw
  have hmem:∀ t∈Icc s (Real.log 2),0≤t∧t≤Real.log 2:=fun t ht=>⟨hs.le.trans ht.1,ht.2⟩
  have h1:=along_arm hA hm (Φ:=Φ) (Φ':=fun z=>deriv Q z/(Q z-w)) (c:=2/r) hs hs'
    (fun t ht=>hΦ _ (arm_lt hm (hmem t ht).1)) (fun t ht=>by
      let v:=arm A t
      have hv:‖v‖<1:=arm_lt hm (hmem t ht).1
      have hb:=exp_S₀ (hmem t ht).1 (hmem t ht).2
      have hprv:Q v=g (exp (-(t:ℂ))):=hAe _ (by simpa [H] using (hmem t ht).1)
      have h2:=rate hQ hw hv hr0 hr1 (hInj _ hb _ (univ_mob hQ hv) (by simpa [mob_zero] using hprv))
      have h3:0<‖Q v-w‖:=norm_pos_iff.2 fun h=>hw (sub_eq_zero.1 h ▸ hQ.maps (mem_ball1.mpr hv))
      have h4:=Pick.pos hv
      change ‖deriv Q v/(Q v-w)‖≤(2/r)*(2/(1-‖v‖^2))
      rw [norm_div,div_le_iff₀ h3]
      calc ‖deriv Q v‖=(2/r)*(2/(1-‖v‖^2))*(r*(‖deriv Q v‖*(1-‖v‖^2))/4):=by field_simp;norm_num
        _≤_:=by gcongr)
  have hmH:∀ t∈Icc s (Real.log 2),(t:ℂ)∈H:=fun t ht=>by simpa [H] using (hmem t ht).1
  have hℓc:ContinuousOn (fun t:ℝ=>ℓ (exp (-(t:ℂ)))) (Icc s (Real.log 2)):=
    hℓ.comp (by fun_prop) fun t ht=>mem_closedBall_zero_iff.mpr ((exp_H_ne_zero_le (hmH t ht)).2)
  have hΦc:ContinuousOn (fun t:ℝ=>Φ (arm A t)) (Icc s (Real.log 2)):=
    (fun t ht=>((hΦ _ (arm_lt hm (hmem t ht).1)).continuousAt.comp
      (arm_deriv hA (hs.trans_le ht.1)).continuousAt).continuousWithinAt)
  have h2:=log_unique (S:=Icc s (Real.log 2)) isPreconnected_Icc hℓc hΦc
    (fun t ht=>by rw [hℓe _ (exp_H_ne_zero_le (hmH t ht)).2,hΦe _ (arm_lt hm (hmem t ht).1),arm,hAe _ (hmH t ht)])
    (left_mem_Icc.2 hs') (right_mem_Icc.2 hs')
  rw [half_exp] at h2
  rw [norm_sub_rev,h2];exact h1

/-- Variation through the half-radius disk is universally bounded;
there is no period or center dependence. -/
theorem var_circle {g:ℂ→ℂ} (hg:DifferentiableOn ℂ g (ball 0 1))
    (hgi:InjOn g (ball 0 1)) {w:ℂ} (hgw:∀ z∈ball (0:ℂ) 1,g z≠w)
    {ℓ:ℂ→ℂ} (hℓ:ContinuousOn ℓ (closedBall 0 1))
    (hℓe:∀ b:ℂ,‖b‖≤1→exp (ℓ b)=g b-w) {b:ℂ} (hb:‖b‖=1/2):
    ‖ℓ b-ℓ (1/2)‖≤8:=by
  have hne:∀ z∈ball (0:ℂ) 1,g z-w≠0:=fun z hz=>sub_ne_zero.2 (hgw z hz)
  obtain ⟨Λ,_,h1,h2⟩:=GeneralMultibrot.KoebeQuarter.exists_log (hg.sub_const w) hne
  have hsub:closedBall (0:ℂ) (1/2)⊆ball 0 1:=closedBall_subset_ball (by norm_num)
  have hder:∀ z∈closedBall (0:ℂ) (1/2),‖deriv (fun z=>g z-w) z/(g z-w)‖≤8:=by
    intro z hz
    have hz':=mem_closedBall_zero_iff.mp hz
    have hbs:ball z (1/2)⊆ball 0 1:=fun y hy=>by
      rw [mem_ball,dist_eq_norm] at hy
      rw [mem_ball1]
      have h3:=norm_add_le (y-z) z
      rw [sub_add_cancel] at h3;linarith
    have h3:=GeneralMultibrot.KoebeQuarter.quarter' (a:=z) (r:=1/2) (by norm_num) (hg.mono hbs) (hgi.mono hbs)
    have h4:1/2*‖deriv g z‖/4≤‖g z-w‖:=by
      by_contra! hc
      obtain ⟨y,hy,hyw⟩:=h3 (show w∈ball (g z) _ by rw [mem_ball,dist_comm,dist_eq_norm];exact hc)
      exact hgw y (hbs hy) hyw
    rw [norm_div,deriv_sub_const,div_le_iff₀ (norm_pos_iff.2 (hne z (hsub hz)))];linarith
  have hh:(1/2:ℂ)∈closedBall 0 (1/2):=by rw [mem_closedBall_zero_iff];norm_num
  have hb':b∈closedBall 0 (1/2):=mem_closedBall_zero_iff.2 hb.le
  have h3:=(convex_closedBall (0:ℂ) (1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le (f:=Λ)
    (f':=fun z=>deriv (fun z=>g z-w) z/(g z-w)) (fun z hz=>(h1 z (hsub hz)).hasDerivWithinAt) hder hh hb'
  have h4:=log_unique (S:=ball (0:ℂ) 1) (convex_ball _ _).isPreconnected (L₁:=ℓ)
    (L₂:=fun z=>Λ z+log (g 0-w)) (hℓ.mono ball_subset_closedBall)
    (ContinuousOn.add (fun z hz=>(h1 z hz).continuousAt.continuousWithinAt) continuousOn_const)
    (fun z hz=>by rw [hℓe z (mem_ball1.mp hz).le,exp_add,h2 z hz,exp_log (hne 0 (mem_ball_self one_pos)),
      div_mul_cancel₀ _ (hne 0 (mem_ball_self one_pos))]) (hsub hh) (hsub hb')
  rw [h4,add_sub_add_right_eq_sub]
  refine h3.trans ?_
  have h5:‖b-1/2‖≤1:=(norm_sub_le _ _).trans (by rw [hb];norm_num)
  linarith

/-- The entire physical logarithm variation hLog needed for actual
deep-net no-winding is derived from true radial length and base
injectivity. -/
theorem actual_base_log_variation {d p:ℕ} (hd:2≤d) {a:ℂ} (hc:IsCenter d a p)
    (G:MarkedPhaseFamily d p a) {j:ℕ} (hj:j<p) {Q A:ℂ→ℂ}
    (hQ:Univ (centerMarks d a)ᶜ Q) (hAc:ContinuousOn A H)
    (hm:∀ y∈H,‖A y‖<1) (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y)))
    {L C:ℝ} (hL:0≤L) (hC:1≤C)
    (hLength:∀ J:ℕ,∫ s in (Real.log 2/(d:ℝ)^J)..Real.log 2,vel A s≤L)
    (hInj:∀ b∈S₀,∀ P:ℂ→ℂ,Univ (centerMarks d a)ᶜ P→P 0=G.H j b→InjOn P (ball 0 (1/(4*C)))) :
    ∀ i<p,i≠j→∀ ℓ:ℂ→ℂ,ContinuousOn ℓ (closedBall 0 1)→
      (∀ b:ℂ,‖b‖≤1→exp (ℓ b)=G.H j b-orbitPoint d a 0 i)→
      ∀ x∈S₀,∀ y∈S₀,‖ℓ y-ℓ x‖≤2*(8*C*L+8):=by
  intro i hi hij ℓ hℓ hℓe
  have hA:=base_wire_lift_holo G hj hQ hAc hm hAe
  have hgw:∀ b∈closedBall (0:ℂ) 1,G.H j b≠orbitPoint d a 0 i:=
    actual_phase_chart_avoids_other_marks hd hc G hj hi hij.symm
  have hw:orbitPoint d a 0 i∉(centerMarks d a)ᶜ:=fun h=>h ⟨i,rfl⟩
  have hC0:0<C:=by linarith
  have hR0:0<1/(4*C):=by positivity
  have hR1:1/(4*C)≤1:=by rw [div_le_one (by positivity)];linarith
  have hK:∀ s:ℝ,0<s→s≤Real.log 2→‖ℓ (exp (-(s:ℂ)))-ℓ (1/2)‖≤8*C*L:=by
    intro s hs hs'
    have h:=var_arm hQ hA hAc hm hAe hR0 hR1 hInj hw hℓ hℓe hs hs'
    have hcoef:2/(1/(4*C))=8*C:=by field_simp;ring
    rw [hcoef] at h
    exact h.trans (mul_le_mul_of_nonneg_left (arm_tail_bound hd hA hm hLength hs hs') (by positivity))
  have hK0:‖ℓ (1:ℂ)-ℓ (1/2)‖≤8*C*L:=by
    have hcc:ContinuousOn (fun s:ℝ=>ℓ (exp (-(s:ℂ)))) (Ici 0):=
      hℓ.comp (by fun_prop) fun s hs=>mem_closedBall_zero_iff.mpr (exp_H_ne_zero_le (show (s:ℂ)∈H by simpa)).2
    have hl:Tendsto (fun s:ℝ=>ℓ (exp (-(s:ℂ)))) (𝓝[>]0) (𝓝 (ℓ 1)):=by
      simpa using (hcc 0 (by simp)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    apply le_of_tendsto ((hl.sub_const (ℓ (1/2))).norm)
    filter_upwards [Ioc_mem_nhdsGT (Real.log_pos (by norm_num:1<(2:ℝ)))] with s hs using hK s hs.1 hs.2
  obtain ⟨D,hD⟩:=G.chart j hj.le
  have hg:DifferentiableOn ℂ (G.H j) (ball 0 1):=hD.symm ▸ D.holo
  have hgi:InjOn (G.H j) (ball 0 1):=hD.symm ▸ D.bijInner.injOn
  have hW:∀ b∈S₀,‖ℓ b-ℓ (1/2)‖≤8*C*L+8:=by
    rintro b (hb|⟨t,ht,rfl⟩)
    · have h:=var_circle hg hgi (fun z hz=>hgw z (ball_subset_closedBall hz)) hℓ hℓe hb
      exact h.trans (le_add_of_nonneg_left (show 0≤8*C*L by positivity))
    · have ht0:0<t:=by linarith [ht.1]
      rcases eq_or_lt_of_le ht.2 with h|h
      · simp only [h,ofReal_one];exact hK0.trans (by linarith)
      · have hs:0< -Real.log t:=neg_pos.2 (Real.log_neg ht0 h)
        have hs': -Real.log t≤Real.log 2:=by
          have hlog:=Real.log_le_log (show (0:ℝ)<1/2 by norm_num) ht.1
          rw [one_div,Real.log_inv] at hlog;linarith
        have hE:exp (-((-Real.log t:ℝ):ℂ))=(t:ℂ):=by
          push_cast;rw [neg_neg,←ofReal_exp,Real.exp_log ht0]
        have h1:=hK _ hs hs'
        rw [hE] at h1;exact h1.trans (by linarith)
  intro x hx y hy
  have h1:=norm_sub_le_norm_sub_add_norm_sub (ℓ y) (ℓ (1/2)) (ℓ x)
  rw [norm_sub_rev (ℓ (1/2))] at h1
  linarith [hW x hx,hW y hy]

end GeneralMultibrot.UnboundedActualBaseLogVariation
