/-
GeneralMultibrot private formalization of the hyperbolic area Covering
route (Drach arXiv:2611.17326). Actual isolated puncture curvature,
extending the checked degree-neutral Kurik punctured-plane arguments to
arbitrary open connected hyperbolic plane regions. No modulus law assumed.
Ported source license Apache-2.0 preserved in ported/LICENSE-Kurik-Apache-2.0.
-/
module
public import GeneralMultibrot.UnboundedPuncturedArea
public import GeneralMultibrot.TauCeti.Geometry.Manifold.Connected

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function
open scoped Real
namespace GeneralMultibrot.ActualHyperbolicPunctureCurvature
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts
open GeneralMultibrot.UnboundedPuncturedArea (V punct_le ev_disk chart_deriv_ne slope_tendsto log_tendsto)
open GeneralMultibrot.CanonicalGauss
set_option maxHeartbeats 3000000

variable {E:Set ℂ} {e:ℂ} {q:ℂ→ℂ}

/-- Actual cusp chart for an isolated point of an arbitrary closed
complement, not just for a finite omitted set. -/
theorem generic_cuspChart (hE:IsClosed E) (hEc:IsConnected Eᶜ)
    (hEn:E.Nontrivial) (he:e∈E) (hpu:∀ᶠ z in 𝓝[≠] e,z∈Eᶜ):
    ∃ pe,CuspChart E e pe:=by
  have hYo:IsOpen Eᶜ:=hE.isOpen_compl
  obtain ⟨b,hb,hbe⟩:=hEn.exists_ne e
  obtain ⟨q,pe,C⟩:=exists_cuspF planeUnif hYo hEc (fun h=>h he) hpu ⟨b,hbe,fun h=>h hb⟩
  have hDo : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hr : range (Subtype.val : ↥(ball (0 : ℂ) 1 \ {0}) → ℂ) = ball 0 1 \ {0} := Subtype.range_val
  refine ⟨pe, C.diff, C.zero, C.deriv_ne, fun t ht h0 => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := Hp_log ⟨ht, h0⟩
    rw [← e2, C.eq _ e1]; exact C.maps e1
  refine covOn (hDo.isOpenEmbedding_subtypeVal) (P := pe) (by rw [hr]; exact C.diff.continuousOn.mono sdiff_subset) hYo ?_ ?_ ?_
  · rw [hr]; intro t ht
    obtain ⟨e1, e2⟩ := Hp_log ht
    have h1 := (C.diff.analyticAt (isOpen_ball.mem_nhds ht.1)).hasStrictDerivAt
    have h2 : deriv pe t ≠ 0 := fun h => by
      obtain ⟨V, v1, v2, v3⟩ := C.inj _ e1
      have h3 := ProperExterior.deriv_ne_zero_of_injOn (v1.inter Hp_open) (C.qd.mono inter_subset_right) (v3.mono inter_subset_left) ⟨v2, e1⟩
      have h4 : HasDerivAt (fun s : ℂ => exp (-s)) (exp (-(-log t)) * -1) (-log t) := (hasDerivAt_neg (-log t)).cexp
      have h5 := HasDerivAt.comp (h₂ := pe) (-log t) (by rw [e2]; exact h1.hasDerivAt) h4
      rw [h, zero_mul] at h5
      exact h3 (h5.congr_of_eventuallyEq (by filter_upwards [Hp_open.mem_nhds e1] with s hs using (C.eq s hs).symm)).deriv
    have h3 := h1.hasStrictFDerivAt_equiv h2
    exact ⟨_, (h3.toOpenPartialHomeomorph pe).open_source, h3.mem_toOpenPartialHomeomorph_source, (h3.toOpenPartialHomeomorph pe).injOn⟩
  · rw [hr]; intro y hy
    obtain ⟨s, hs, rfl⟩ := C.surj y hy
    exact ⟨_, Hp_exp hs, C.eq s hs⟩
  · rw [hr]; intro y ρ _ hb y₀ hy₀ a ha h
    obtain ⟨e1, e2⟩ := Hp_log ha
    obtain ⟨G, k1, k2, k3, k4⟩ := C.lift y ρ hb y₀ hy₀ _ e1 (by rw [← C.eq _ e1, e2, h])
    exact ⟨fun v => exp (-G v), k1.neg.cexp, fun v hv => Hp_exp (k2 hv), fun v hv => by rw [C.eq _ (k2 hv), k3 v hv], by beta_reduce; rw [k4, e2]⟩

/-- Actual positivity and Liouville curvature for arbitrary open connected
hyperbolic plane domains. -/
theorem generic_lam_facts (hE:IsClosed E) (hEc:IsConnected Eᶜ)
    (hEn:E.Nontrivial) {z:ℂ} (hz:z∉E):
    0<lam Eᶜ z∧ContDiffAt ℝ 1 (V E) z∧DifferentiableAt ℝ (fun y=>Real.log (lam Eᶜ y)) z∧
    fderiv ℝ (V E) z 1+I*fderiv ℝ (V E) z I=((lam Eᶜ z^2:ℝ):ℂ):=by
  obtain ⟨P,hP⟩:=planeUnif _ hE.isOpen_compl hEc (by simpa using hEn)
  have hP':GeneralMultibrot.CanonicalHyperbolic.Univ Eᶜ P:=⟨hP.diff,hP.maps,hP.deriv_ne,hP.lift⟩
  exact lam_curv hP' hE.isOpen_compl (hP.surj hE.isOpen_compl hEc.isPreconnected z hz)

lemma generic_V_chart (hE : IsClosed E) (hEc:IsConnected Eᶜ) (hEn : E.Nontrivial) (h : CuspChart E e q) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (h0 : t ≠ 0) :
    V E (q t) * deriv q t + deriv (deriv q) t / deriv q t = (-1 - 1 / Real.log ‖t‖ : ℝ) * (1 / t) := by
  have hq := h.analyticAt ht
  have hd := chart_deriv_ne h ht h0
  have hl := (generic_lam_facts hE hEc hEn (h.maps t ht h0)).2.2.1
  have hlog : Real.log ‖t‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) (mem_ball_zero_iff.1 ht)
  have hev : (fun x => Real.log (lam Eᶜ (q x)) + Real.log ‖deriv q x‖) =ᶠ[𝓝 t] fun x => -Real.log ‖x‖ - Real.log (-Real.log ‖x‖) := by
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds (show t ∈ ball (0 : ℂ) 1 \ {0} from ⟨ht, h0⟩)] with x hx
    have hx0 : x ≠ 0 := hx.2
    have h1 := h.lam_mul hE hx.1 hx0
    have h2 : 0 < -Real.log ‖x‖ := neg_pos.2 (Real.log_neg (norm_pos_iff.2 hx0) (mem_ball_zero_iff.1 hx.1))
    rw [← Real.log_mul (generic_lam_facts hE hEc hEn (h.maps x hx.1 hx0)).1.ne' (norm_ne_zero_iff.2 (chart_deriv_ne h hx.1 hx0)), h1, one_div, Real.log_inv,
      Real.log_mul (norm_ne_zero_iff.2 hx0) h2.ne']; ring
  have hk : HasDerivAt (fun s : ℝ => -s - Real.log (-s)) (-1 - 1 / Real.log ‖t‖) (Real.log ‖t‖) := by
    refine ((hasDerivAt_id' _).fun_neg.fun_sub ((hasDerivAt_id' _).fun_neg.log (by linarith))).congr_deriv ?_
    rw [neg_div_neg_eq]
  have h1 := W_congr hev
  rw [W_real (u := fun x => Real.log ‖x‖) (k := fun s : ℝ => -s - Real.log (-s)) (diff_log_norm (f := fun x => x) (hasDerivAt_id' t) h0) hk, W_log_norm (f := fun x => x) (hasDerivAt_id' t) h0,
    W_add (u := fun x => Real.log (lam Eᶜ (q x))) (v := fun x => Real.log ‖deriv q x‖) (hl.comp t (hq.differentiableAt.restrictScalars ℝ)) (diff_log_norm hq.deriv.differentiableAt.hasDerivAt hd), W_comp (u := fun y => Real.log (lam Eᶜ y)) hq.differentiableAt.hasDerivAt hl,
    W_log_norm hq.deriv.differentiableAt.hasDerivAt hd] at h1
  exact h1


theorem generic_tendsto_puncture (hE : IsClosed E) (hEc:IsConnected Eᶜ) (hEn : E.Nontrivial) (he:e∈E) (hpu : ∀ᶠ z in 𝓝[≠] e,z∈Eᶜ) : Tendsto (fun z => (z - e) * V E z) (𝓝[≠] e) (𝓝 (-1)) := by
  obtain ⟨q, h⟩ := generic_cuspChart hE hEc hEn he hpu
  refine Tendsto.mono_left ?_ (punct_le h)
  rw [tendsto_map'_iff]
  have hd0 := h.deriv_ne
  have a1 := slope_tendsto h
  have a2 : Tendsto (deriv q) (𝓝[≠] 0) (𝓝 (deriv q 0)) := ((h.analyticAt h00).deriv.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have a3 : Tendsto (fun t => deriv (deriv q) t) (𝓝[≠] 0) (𝓝 (deriv (deriv q) 0)) := ((h.analyticAt h00).deriv.deriv.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have a4 : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have a5 : Tendsto (fun t : ℂ => ((-1 - 1 / Real.log ‖t‖ : ℝ) : ℂ)) (𝓝[≠] 0) (𝓝 ((-1 - 0 : ℝ) : ℂ)) := by
    refine (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub ?_)
    simp only [one_div]; exact tendsto_inv_atBot_zero.comp log_tendsto
  have key := (a1.div a2 hd0).mul (a5.sub (a4.mul (a3.div a2 hd0)))
  rw [div_self hd0] at key
  have e1 : (1 : ℂ) * (((-1 - 0 : ℝ) : ℂ) - 0 * (deriv (deriv q) 0 / deriv q 0)) = -1 := by push_cast; ring
  rw [e1] at key
  refine key.congr' ?_
  filter_upwards [ev_disk] with t ht
  have h1 := generic_V_chart hE hEc hEn h ht.1 ht.2
  have h2 := chart_deriv_ne h ht.1 ht.2
  have h3 := ht.2
  simp only [Function.comp_apply, Pi.div_apply]
  have h4 : V E (q t) = ((-1 - 1 / Real.log ‖t‖ : ℝ) * (1 / t) - deriv (deriv q) t / deriv q t) / deriv q t := by rw [eq_div_iff h2]; linear_combination h1
  rw [h4]
  generalize ((-1 - 1 / Real.log ‖t‖ : ℝ) : ℂ) = c
  field_simp


end GeneralMultibrot.ActualHyperbolicPunctureCurvature
