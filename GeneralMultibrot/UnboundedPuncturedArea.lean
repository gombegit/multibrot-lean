/-
Private GeneralMultibrot research development.
Port of degree-neutral Gauss-Bonnet source MLC/GaussC,D,E.lean,
Kaarel Kurik pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
License retained in ported/LICENSE-Kurik-Apache-2.0.
Actual curvature-1 conventions are fixed by the intrinsic disk
density 2/(1-|z|^2). Actual puncture charts are now proved.
-/
module
public import GeneralMultibrot.UnboundedPunctureCharts
public import GeneralMultibrot.CanonicalGaussStokes
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal
namespace GeneralMultibrot.UnboundedPuncturedArea
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts (PlaneUnif planeUnif cuspChart_from_plane)
open GeneralMultibrot.CanonicalGauss
set_option maxHeartbeats 2000000

/-- Schwarz–Pick for `lam`, for maps between open sets. -/
lemma lam_comp_le {X Y : Set ℂ} (hX : IsOpen X) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h X) (hm : MapsTo h X Y) {z : ℂ}
    (hz : z ∈ X) : lam Y (h z) * ‖deriv h z‖ ≤ lam X z := by
  refine le_csInf (lam_nonempty hX hz) ?_
  rintro _ ⟨f, h1, h2, h3, h4, rfl⟩
  have h5 := lam_mul_le (hh.comp h1 h2) (hm.comp h2) h00
  have h6 : HasDerivAt h (deriv h z) (f 0) := by rw [h3]; exact (hh.differentiableAt (hX.mem_nhds hz)).hasDerivAt
  have h7 := h6.comp 0 (h1.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  rw [h7.deriv, Function.comp_apply, h3, norm_mul] at h5
  rw [le_div_iff₀ (norm_pos_iff.2 h4)]
  simpa [mul_assoc] using h5

section Asymptotics
/-- `W (log λ)` for the complement of `E` -/
noncomputable def V (E : Set ℂ) : ℂ → ℂ := W fun y => Real.log (lam Eᶜ y)

variable {E : Set ℂ} {e : ℂ} {q : ℂ → ℂ}

lemma compl_nontriv (hE : E.Nontrivial) : (Eᶜ)ᶜ.Nontrivial := by rwa [compl_compl]

/-- the facts on `λ` at a point of `ℂ \ E` -/
lemma lam_facts (hU : PlaneUnif) (hE : E.Finite) (hEn : E.Nontrivial) {z : ℂ} (hz : z ∉ E) :
    0 < lam Eᶜ z ∧ ContDiffAt ℝ 1 (V E) z ∧ DifferentiableAt ℝ (fun y => Real.log (lam Eᶜ y)) z ∧ fderiv ℝ (V E) z 1 + I * fderiv ℝ (V E) z I = ((lam Eᶜ z ^ 2 : ℝ) : ℂ) := by
  have hc := (isPathConnected_compl hE).isConnected
  obtain ⟨P, hP⟩ := hU _ hE.isClosed.isOpen_compl hc (compl_nontriv hEn)
  have hP' : GeneralMultibrot.CanonicalHyperbolic.Univ Eᶜ P := ⟨hP.diff,hP.maps,hP.deriv_ne,hP.lift⟩
  exact lam_curv hP' hE.isClosed.isOpen_compl (hP.surj hE.isClosed.isOpen_compl hc.isPreconnected z hz)

/-- punctured neighbourhoods in the coordinate of the chart -/
lemma punct_le (h : CuspChart E e q) : 𝓝[≠] e ≤ map q (𝓝[≠] 0) := by
  intro S hS
  rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter] at hS
  obtain ⟨U, hU, hUS⟩ := hS
  have hs := (h.analyticAt h00).hasStrictDerivAt
  have h1 : q '' U ∈ 𝓝 e := by rw [← h.zero, ← hs.map_nhds_eq h.deriv_ne]; exact image_mem_map hU
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨_, h1, ?_⟩
  rintro _ ⟨⟨t, ht, rfl⟩, hne⟩
  exact hUS ⟨ht, fun h0 => hne (by rw [mem_singleton_iff.1 h0]; exact h.zero)⟩

lemma ev_disk : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ∈ ball (0 : ℂ) 1 ∧ t ≠ 0 := by
  rw [eventually_nhdsWithin_iff]
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with t ht hne using ⟨ht, hne⟩

lemma chart_deriv_ne (h : CuspChart E e q) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (h0 : t ≠ 0) : deriv q t ≠ 0 := h.cov.deriv_ne ⟨ht, h0⟩ (h.maps t ht h0)

/-- `V` in the coordinate of the chart -/
lemma V_chart (hU : PlaneUnif) (hE : E.Finite) (hEn : E.Nontrivial) (h : CuspChart E e q) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (h0 : t ≠ 0) :
    V E (q t) * deriv q t + deriv (deriv q) t / deriv q t = (-1 - 1 / Real.log ‖t‖ : ℝ) * (1 / t) := by
  have hq := h.analyticAt ht
  have hd := chart_deriv_ne h ht h0
  have hl := (lam_facts hU hE hEn (h.maps t ht h0)).2.2.1
  have hlog : Real.log ‖t‖ < 0 := Real.log_neg (norm_pos_iff.2 h0) (mem_ball_zero_iff.1 ht)
  have hev : (fun x => Real.log (lam Eᶜ (q x)) + Real.log ‖deriv q x‖) =ᶠ[𝓝 t] fun x => -Real.log ‖x‖ - Real.log (-Real.log ‖x‖) := by
    filter_upwards [(isOpen_ball.sdiff isClosed_singleton).mem_nhds (show t ∈ ball (0 : ℂ) 1 \ {0} from ⟨ht, h0⟩)] with x hx
    have hx0 : x ≠ 0 := hx.2
    have h1 := h.lam_mul hE.isClosed hx.1 hx0
    have h2 : 0 < -Real.log ‖x‖ := neg_pos.2 (Real.log_neg (norm_pos_iff.2 hx0) (mem_ball_zero_iff.1 hx.1))
    rw [← Real.log_mul (lam_facts hU hE hEn (h.maps x hx.1 hx0)).1.ne' (norm_ne_zero_iff.2 (chart_deriv_ne h hx.1 hx0)), h1, one_div, Real.log_inv,
      Real.log_mul (norm_ne_zero_iff.2 hx0) h2.ne']; ring
  have hk : HasDerivAt (fun s : ℝ => -s - Real.log (-s)) (-1 - 1 / Real.log ‖t‖) (Real.log ‖t‖) := by
    refine ((hasDerivAt_id' _).fun_neg.fun_sub ((hasDerivAt_id' _).fun_neg.log (by linarith))).congr_deriv ?_
    rw [neg_div_neg_eq]
  have h1 := W_congr hev
  rw [W_real (u := fun x => Real.log ‖x‖) (k := fun s : ℝ => -s - Real.log (-s)) (diff_log_norm (f := fun x => x) (hasDerivAt_id' t) h0) hk, W_log_norm (f := fun x => x) (hasDerivAt_id' t) h0,
    W_add (u := fun x => Real.log (lam Eᶜ (q x))) (v := fun x => Real.log ‖deriv q x‖) (hl.comp t (hq.differentiableAt.restrictScalars ℝ)) (diff_log_norm hq.deriv.differentiableAt.hasDerivAt hd), W_comp (u := fun y => Real.log (lam Eᶜ y)) hq.differentiableAt.hasDerivAt hl,
    W_log_norm hq.deriv.differentiableAt.hasDerivAt hd] at h1
  exact h1

lemma slope_tendsto (h : CuspChart E e q) : Tendsto (fun t => (q t - e) / t) (𝓝[≠] 0) (𝓝 (deriv q 0)) := by
  have h1 := hasDerivAt_iff_tendsto_slope.1 h.hasDerivAt
  refine h1.congr fun t => ?_
  rw [slope_def_field, h.zero, sub_zero]

lemma log_tendsto : Tendsto (fun t : ℂ => Real.log ‖t‖) (𝓝[≠] 0) atBot := by
  refine Real.tendsto_log_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · have : Tendsto (fun t : ℂ => ‖t‖) (𝓝 0) (𝓝 ‖(0 : ℂ)‖) := continuous_norm.tendsto 0
    rw [norm_zero] at this; exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht using norm_ne_zero_iff.2 ht

/-- **at a puncture** -/
theorem tendsto_puncture (hU : PlaneUnif) (hE : E.Finite) (hEn : E.Nontrivial) (he : e ∈ E) : Tendsto (fun z => (z - e) * V E z) (𝓝[≠] e) (𝓝 (-1)) := by
  obtain ⟨q, h⟩ := cuspChart_from_plane hU E hE hEn e he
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
  have h1 := V_chart hU hE hEn h ht.1 ht.2
  have h2 := chart_deriv_ne h ht.1 ht.2
  have h3 := ht.2
  simp only [Function.comp_apply, Pi.div_apply]
  have h4 : V E (q t) = ((-1 - 1 / Real.log ‖t‖ : ℝ) * (1 / t) - deriv (deriv q) t / deriv q t) / deriv q t := by rw [eq_div_iff h2]; linear_combination h1
  rw [h4]
  generalize ((-1 - 1 / Real.log ‖t‖ : ℝ) : ℂ) = c
  field_simp

/-- the density in the coordinate `1/(z - e₀)` -/
lemma lam_inv {E' : Set ℂ} (hE : IsClosed E) (hE' : IsClosed E') {e₀ : ℂ} (h0 : e₀ ∈ E) (h0' : (0 : ℂ) ∈ E') (hm : ∀ z, z ≠ e₀ → (z ∈ E ↔ (z - e₀)⁻¹ ∈ E')) {z : ℂ} (hz : z ∉ E) :
    lam Eᶜ z = lam E'ᶜ (z - e₀)⁻¹ * ‖(z - e₀)⁻¹‖ ^ 2 := by
  have hne : ∀ x, x ∉ E → x - e₀ ≠ 0 := fun x hx h => hx (by rw [sub_eq_zero.1 h]; exact h0)
  have hd : ∀ x, x ∉ E → HasDerivAt (fun x => (x - e₀)⁻¹) (-1 / (x - e₀) ^ 2) x := fun x hx => ((hasDerivAt_id' x).sub_const e₀).fun_inv (hne x hx)
  have hd' : ∀ y, y ∉ E' → HasDerivAt (fun y : ℂ => e₀ + y⁻¹) (-(y ^ 2)⁻¹) y := fun y hy => (hasDerivAt_inv (fun h => hy (by rw [h]; exact h0'))).const_add e₀
  have hz' : (z - e₀)⁻¹ ∉ E' := fun h => hz ((hm z fun h => hz (h ▸ h0)).2 h)
  have h1 := lam_comp_le hE.isOpen_compl (Y := E'ᶜ) (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx h => hx ((hm x fun h => hx (h ▸ h0)).2 h)) hz
  have h2 := lam_comp_le hE'.isOpen_compl (Y := Eᶜ) (h := fun y => e₀ + y⁻¹) (fun y hy => (hd' y hy).differentiableAt.differentiableWithinAt) (fun y hy h => by
    have hy0 : y ≠ 0 := fun h => hy (by rw [h]; exact h0')
    have := (hm (e₀ + y⁻¹) (by simpa using hy0)).1 h
    rw [add_sub_cancel_left, inv_inv] at this; exact hy this) hz'
  rw [(hd z hz).deriv] at h1
  rw [(hd' _ hz').deriv] at h2
  beta_reduce at h2
  rw [inv_inv, add_sub_cancel] at h2
  have hp := norm_pos_iff.2 (hne z hz)
  simp only [norm_div, norm_neg, norm_one, norm_inv, norm_pow, inv_pow, inv_inv] at h1 h2 ⊢
  rw [one_div] at h1
  refine le_antisymm ?_ h1
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; exact h2

lemma inv_set (hE : E.Finite) (hEn : E.Nontrivial) {e₀ : ℂ} : ∃ E' : Set ℂ, E'.Finite ∧ E'.Nontrivial ∧ (0 : ℂ) ∈ E' ∧ ∀ z, z ≠ e₀ → (z ∈ E ↔ (z - e₀)⁻¹ ∈ E') := by
  refine ⟨insert 0 ((fun z => (z - e₀)⁻¹) '' (E \ {e₀})), (hE.sdiff.image _).insert 0, ?_, mem_insert _ _, fun z hz => ⟨fun h => Or.inr ⟨z, ⟨h, hz⟩, rfl⟩, ?_⟩⟩
  · obtain ⟨x, hx, hne⟩ := hEn.exists_ne e₀
    exact ⟨0, mem_insert _ _, (x - e₀)⁻¹, Or.inr ⟨x, ⟨hx, hne⟩, rfl⟩, (inv_ne_zero (sub_ne_zero.2 hne)).symm⟩
  · rintro (h | ⟨x, hx, h⟩)
    · exact absurd h (inv_ne_zero (sub_ne_zero.2 hz))
    · rw [← sub_left_inj.1 (inv_injective h)]; exact hx.1

/-- **at infinity** -/
theorem tendsto_infty (hU : PlaneUnif) (hE : E.Finite) (hEn : E.Nontrivial) {e₀ : ℂ} (h0 : e₀ ∈ E) : Tendsto (fun z => (z - e₀) * V E z) (Bornology.cobounded ℂ) (𝓝 (-1)) := by
  obtain ⟨E', hf, hn, h0', hm⟩ := inv_set hE hEn (e₀ := e₀)
  have h1 := tendsto_puncture hU hf hn h0'
  have h2 : Tendsto (fun z : ℂ => (z - e₀)⁻¹) (Bornology.cobounded ℂ) (𝓝[≠] 0) :=
    tendsto_inv₀_cobounded'.comp (tendsto_sub_const_cobounded e₀)
  have h3 := (h1.comp h2).neg.sub_const 2
  rw [show (- -1 - 2 : ℂ) = -1 by norm_num] at h3
  refine h3.congr' ?_
  have hev : ∀ᶠ z in Bornology.cobounded ℂ, z ∉ E :=
    Bornology.isBounded_def.1 hE.isBounded
  filter_upwards [hev] with z hz
  have hne : z - e₀ ≠ 0 := fun h => hz (by rw [sub_eq_zero.1 h]; exact h0)
  have hz' : (z - e₀)⁻¹ ∉ E' := fun h => hz ((hm z (sub_ne_zero.1 hne)).2 h)
  have hd : HasDerivAt (fun x => (x - e₀)⁻¹) (-1 / (z - e₀) ^ 2) z := ((hasDerivAt_id' z).sub_const e₀).fun_inv hne
  have hd2 : HasDerivAt (fun x => x - e₀) 1 z := (hasDerivAt_id' z).sub_const e₀
  have hl := (lam_facts hU hf hn hz').2.2.1
  have hev2 : (fun y => Real.log (lam Eᶜ y)) =ᶠ[𝓝 z] fun y => Real.log (lam E'ᶜ (y - e₀)⁻¹) + -2 * Real.log ‖y - e₀‖ := by
    filter_upwards [hE.isClosed.isOpen_compl.mem_nhds hz] with y hy
    have hy0 : y - e₀ ≠ 0 := fun h => hy (by rw [sub_eq_zero.1 h]; exact h0)
    have hy' : (y - e₀)⁻¹ ∉ E' := fun h => hy ((hm y (sub_ne_zero.1 hy0)).2 h)
    rw [lam_inv hE.isClosed hf.isClosed h0 h0' hm hy, Real.log_mul (lam_facts hU hf hn hy').1.ne' (by have := norm_pos_iff.2 (inv_ne_zero hy0); positivity), Real.log_pow, norm_inv, Real.log_inv]
    push_cast; ring
  have d1 := diff_log_norm hd2 hne
  have d2 : DifferentiableAt ℝ (fun y => Real.log (lam E'ᶜ (y - e₀)⁻¹)) z :=
    DifferentiableAt.comp (g := fun y => Real.log (lam E'ᶜ y)) (f := fun y => (y - e₀)⁻¹) z hl (hd.differentiableAt.restrictScalars ℝ)
  have h4 : V E z = V E' (z - e₀)⁻¹ * (-1 / (z - e₀) ^ 2) + (-2 : ℝ) * (1 / (z - e₀)) := by
    rw [V, W_congr hev2, W_add (u := fun y => Real.log (lam E'ᶜ (y - e₀)⁻¹)) (v := fun y => -2 * Real.log ‖y - e₀‖) d2 (d1.const_mul _), W_comp (u := fun y => Real.log (lam E'ᶜ y)) hd hl,
      W_real (u := fun x => Real.log ‖x - e₀‖) (k := fun s : ℝ => -2 * s) d1 (((hasDerivAt_id' _).const_mul (-2 : ℝ)).congr_deriv (mul_one _)), W_log_norm hd2 hne]; rfl
  rw [h4]
  simp only [Function.comp_apply, sub_zero]
  push_cast
  field_simp
  ring

end Asymptotics
section Cutoffs
/-! ## The radial cutoff -/

/-- `0` for `x ≤ a`, `1` for `x ≥ 2a` -/
noncomputable def psi (a x : ℝ) : ℝ := Real.smoothTransition (x / a - 1)

variable {a : ℝ}

lemma psi_cd (a : ℝ) : ContDiff ℝ 2 (psi a) := Real.smoothTransition.contDiff.comp ((contDiff_id.div_const a).sub contDiff_const)
lemma psi_zero (ha : 0 < a) {x : ℝ} (h : x ≤ a) : psi a x = 0 := Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one ha]; exact h)
lemma psi_one (ha : 0 < a) {x : ℝ} (h : 2 * a ≤ x) : psi a x = 1 := Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ ha]; linarith)
lemma psi_mem (a x : ℝ) : 0 ≤ psi a x ∧ psi a x ≤ 1 := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
lemma psi_hd (a x : ℝ) : HasDerivAt (psi a) (deriv (psi a) x) x := ((psi_cd a).differentiable two_ne_zero x).hasDerivAt
lemma psi_mono (ha : 0 < a) : Monotone (psi a) := fun x y h => Real.smoothTransition.monotone (by gcongr)
lemma dpsi_nonneg (ha : 0 < a) (x : ℝ) : 0 ≤ deriv (psi a) x := (psi_mono ha).deriv_nonneg

lemma dpsi_low (ha : 0 < a) {x : ℝ} (h : x < a) : deriv (psi a) x = 0 := by
  have : psi a =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [Iio_mem_nhds h] with y hy using psi_zero ha (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

lemma dpsi_high (ha : 0 < a) {x : ℝ} (h : 2 * a < x) : deriv (psi a) x = 0 := by
  have : psi a =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [Ioi_mem_nhds h] with y hy using psi_one ha (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

/-- the kernel `ψ'(r)/r` -/
noncomputable def ker (a : ℝ) (z : ℂ) : ℝ := deriv (psi a) ‖z‖ / ‖z‖

lemma ker_nonneg (ha : 0 < a) (z : ℂ) : 0 ≤ ker a z := div_nonneg (dpsi_nonneg ha _) (norm_nonneg _)

lemma ker_int (ha : 0 < a) : Integrable (ker a) ∧ ∫ z, ker a z = 2 * π := by
  have hlim : Tendsto (psi a) atTop (𝓝 1) := tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop (2 * a)] with x hx using (psi_one ha hx).symm)
  have h1 := integrableOn_Ioi_deriv_of_nonneg' (a := 0) (fun x _ => psi_hd a x) (fun x _ => dpsi_nonneg ha x) hlim
  have h2 := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun x _ => psi_hd a x) (fun x _ => dpsi_nonneg ha x) hlim
  rw [psi_zero ha ha.le, sub_zero] at h2
  have e : ∀ y ∈ Ioi (0 : ℝ), y ^ (Module.finrank ℝ ℂ - 1) • (deriv (psi a) y / y) = deriv (psi a) y := fun y hy => by
    have : y ≠ 0 := (show 0 < y from hy).ne'
    simp only [Complex.finrank_real_complex, smul_eq_mul, Nat.add_one_sub_one, pow_one]; field_simp
  constructor
  · exact (integrable_fun_norm_addHaar volume (f := fun y : ℝ => deriv (psi a) y / y)).2 (h1.congr_fun (fun y hy => (e y hy).symm) measurableSet_Ioi)
  · have := integral_fun_norm_addHaar (volume : Measure ℂ) (fun y : ℝ => deriv (psi a) y / y)
    rw [setIntegral_congr_fun measurableSet_Ioi e, h2] at this
    refine this.trans ?_
    rw [Measure.real, Complex.volume_ball, Complex.finrank_real_complex]
    simp

/-- the cutoff at `e` -/
noncomputable def S (a : ℝ) (e z : ℂ) : ℝ := psi a ‖z - e‖

variable {e z : ℂ}

lemma S_cd (ha : 0 < a) (e : ℂ) : ContDiff ℝ 2 (S a e) := contDiff_iff_contDiffAt.2 fun z => by
  by_cases h : z = e
  · have : S a e =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [ball_mem_nhds z ha] with y hy
      rw [h, mem_ball_iff_norm] at hy; exact psi_zero ha hy.le
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact (psi_cd a).contDiffAt.comp z (((contDiffAt_id.sub contDiffAt_const)).norm ℝ (sub_ne_zero.2 h))

/-- `S_x + i S_y` -/
lemma W_S (ha : 0 < a) (e z : ℂ) : conj (W (S a e) z) = ker a (z - e) * (z - e) := by
  by_cases h : z = e
  · have h1 : S a e =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [ball_mem_nhds z ha] with y hy
      rw [h, mem_ball_iff_norm] at hy; exact psi_zero ha hy.le
    rw [W_congr h1, W_const, h, sub_self, mul_zero, map_zero]
  · have h0 : z - e ≠ 0 := sub_ne_zero.2 h
    have hd : HasDerivAt (fun x => x - e) 1 z := (hasDerivAt_id' z).sub_const e
    have h1 : S a e =ᶠ[𝓝 z] fun x => psi a (Real.exp (Real.log ‖x - e‖)) := by
      filter_upwards [hd.continuousAt.eventually_ne h0] with x hx
      rw [Real.exp_log (norm_pos_iff.2 hx)]; rfl
    have h2 : HasDerivAt (fun s => psi a (Real.exp s)) (deriv (psi a) ‖z - e‖ * ‖z - e‖) (Real.log ‖z - e‖) := by
      have h3 := (psi_hd a (Real.exp (Real.log ‖z - e‖))).comp _ (Real.hasDerivAt_exp (Real.log ‖z - e‖))
      rwa [Real.exp_log (norm_pos_iff.2 h0)] at h3
    rw [W_congr h1, W_real (u := fun x => Real.log ‖x - e‖) (k := fun s => psi a (Real.exp s)) (diff_log_norm hd h0) h2, W_log_norm hd h0, ker]
    have h4 : (z - e) * conj (z - e) = (‖z - e‖ : ℂ) ^ 2 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have h5 : conj (z - e) ≠ 0 := (map_ne_zero _).2 h0
    have h6 : (‖z - e‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
    rw [map_mul, Complex.conj_ofReal, map_div₀, map_one]
    push_cast
    field_simp
    linear_combination -((deriv (psi a) ‖z - e‖ : ℝ) : ℂ) * h4

/-! ## The contribution of a circle -/

lemma circle_est (ha : 0 < a) {F : ℂ → ℂ} {ε : ℝ} (hi : Integrable fun z => conj (W (S a e) z) * F z) (h : ∀ z, a ≤ ‖z - e‖ → ‖z - e‖ ≤ 2 * a → ‖(z - e) * F z + 1‖ ≤ ε) :
    ‖(∫ z, conj (W (S a e) z) * F z) + 2 * π‖ ≤ 2 * π * ε := by
  obtain ⟨k1, k2⟩ := ker_int ha
  have k1' : Integrable fun z => ker a (z - e) := k1.comp_sub_right e
  have k2' : ∫ z, ker a (z - e) = 2 * π := by rw [integral_sub_right_eq_self (ker a) e, k2]
  have h1 : (∫ z, conj (W (S a e) z) * F z) + 2 * π = ∫ z, (conj (W (S a e) z) * F z + (ker a (z - e) : ℂ)) := by
    rw [integral_add (f := fun z => conj (W (S a e) z) * F z) (g := fun z => (ker a (z - e) : ℂ)) hi k1'.ofReal, integral_complex_ofReal, k2']; push_cast; rfl
  rw [h1]
  refine (norm_integral_le_of_norm_le (k1'.mul_const ε) (Eventually.of_forall fun z => ?_)).trans (le_of_eq (by rw [integral_mul_const, k2']))
  rw [W_S ha, show (ker a (z - e) : ℂ) * (z - e) * F z + ker a (z - e) = ker a (z - e) * ((z - e) * F z + 1) by ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ker_nonneg ha _)]
  by_cases h2 : ‖z - e‖ < a
  · rw [ker, dpsi_low ha h2]; simp
  by_cases h3 : 2 * a < ‖z - e‖
  · rw [ker, dpsi_high ha h3]; simp
  push Not at h2 h3
  exact mul_le_mul_of_nonneg_left (h z h2 h3) (ker_nonneg ha _)

lemma tsupport_WS (ha : 0 < a) (e : ℂ) : tsupport (fun z => conj (W (S a e) z)) ⊆ {z | a ≤ ‖z - e‖ ∧ ‖z - e‖ ≤ 2 * a} := by
  have hc : Continuous fun z : ℂ => ‖z - e‖ := by fun_prop
  refine closure_minimal (fun z hz => ?_) ((isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const))
  rw [Function.mem_support, W_S ha] at hz
  constructor
  · by_contra! h; exact hz (by rw [ker, dpsi_low ha h]; simp)
  · by_contra! h; exact hz (by rw [ker, dpsi_high ha h]; simp)

end Cutoffs
section Area
variable {E : Finset ℂ} {e₀ : ℂ} {a R : ℝ}

/-- the cutoff: `1` away from small disks about `E` and inside a large disk about `e₀` -/
noncomputable def Ph (E : Finset ℂ) (e₀ : ℂ) (a R : ℝ) (z : ℂ) : ℝ := ∑ e ∈ E, S a e z - S R e₀ z - (E.card - 1)

/-- the requirements on the radii -/
structure Rad (E : Finset ℂ) (e₀ : ℂ) (a R : ℝ) : Prop where
  a0 : 0 < a
  R0 : 0 < R
  sep : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → 4 * a ≤ ‖e - e'‖
  far : ∀ e ∈ E, ‖e - e₀‖ + 2 * a < R

lemma S_one (ha : 0 < a) {e z : ℂ} (h : 2 * a ≤ ‖z - e‖) : S a e z = 1 := psi_one ha h
lemma S_zero (ha : 0 < a) {e z : ℂ} (h : ‖z - e‖ ≤ a) : S a e z = 0 := psi_zero ha h

lemma Rad.near (h : Rad E e₀ a R) {e z : ℂ} (he : e ∈ E) (hz : ‖z - e‖ ≤ 2 * a) : Ph E e₀ a R z = S a e z := by
  classical
  have h1 : ∀ e' ∈ E.erase e, S a e' z = 1 := fun e' he' => S_one h.a0 (by
    have h2 := h.sep e he e' (Finset.mem_of_mem_erase he') (Finset.ne_of_mem_erase he').symm
    have h3 := norm_sub_le_norm_sub_add_norm_sub e z e'
    rw [norm_sub_rev e z] at h3; linarith)
  have h4 : S R e₀ z = 0 := S_zero h.R0 (by
    have := norm_sub_le_norm_sub_add_norm_sub z e e₀
    linarith [h.far e he])
  rw [Ph, ← Finset.add_sum_erase _ _ he, Finset.sum_congr rfl h1, h4, Finset.sum_const, Finset.card_erase_of_mem he, nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.2 ⟨e, he⟩)]
  push_cast; ring

lemma Rad.away (h : Rad E e₀ a R) {z : ℂ} (hz : ∀ e ∈ E, 2 * a ≤ ‖z - e‖) : Ph E e₀ a R z = 1 - S R e₀ z := by
  rw [Ph, Finset.sum_congr rfl fun e he => S_one h.a0 (hz e he), Finset.sum_const, nsmul_eq_mul]; ring

lemma Rad.mem (h : Rad E e₀ a R) (z : ℂ) : 0 ≤ Ph E e₀ a R z ∧ Ph E e₀ a R z ≤ 1 := by
  by_cases hz : ∃ e ∈ E, ‖z - e‖ ≤ 2 * a
  · obtain ⟨e, he, hz⟩ := hz
    rw [h.near he hz]; exact psi_mem _ _
  · push Not at hz
    rw [h.away fun e he => (hz e he).le]
    have := psi_mem R ‖z - e₀‖
    exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩

lemma Rad.cd (h : Rad E e₀ a R) : ContDiff ℝ 1 (Ph E e₀ a R) :=
  ((ContDiff.sum fun e _ => (S_cd h.a0 e).of_le one_le_two).sub ((S_cd h.R0 e₀).of_le one_le_two)).sub contDiff_const

lemma Rad.supp (h : Rad E e₀ a R) : tsupport (Ph E e₀ a R) ⊆ closedBall e₀ (2 * R) ∩ {z | ∀ e ∈ E, a ≤ ‖z - e‖} := by
  have hcl : IsClosed {z : ℂ | ∀ e ∈ E, a ≤ ‖z - e‖} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun e _ => isClosed_le continuous_const (by fun_prop)
  refine closure_minimal (fun z hz => ⟨?_, fun e he => ?_⟩) (isClosed_closedBall.inter hcl)
  · rw [mem_closedBall_iff_norm]; by_contra! h1
    refine hz ?_
    rw [h.away fun e he => ?_, S_one h.R0 h1.le, sub_self]
    have h2 := norm_sub_le_norm_sub_add_norm_sub z e e₀
    have := h.far e he; have := h.R0; linarith
  · by_contra! h1
    exact hz (by rw [h.near he (by have := h.a0; linarith), S_zero h.a0 h1.le])

lemma Rad.supp_sub (h : Rad E e₀ a R) : tsupport (Ph E e₀ a R) ⊆ (E : Set ℂ)ᶜ := fun z hz hzE => by
  have := (h.supp hz).2 z hzE
  rw [sub_self, norm_zero] at this; linarith [h.a0]

lemma Rad.cpt (h : Rad E e₀ a R) : HasCompactSupport (Ph E e₀ a R) :=
  (isCompact_closedBall e₀ (2 * R)).of_isClosed_subset (isClosed_tsupport _) (h.supp.trans inter_subset_left)

lemma W_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℝ} {z : ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) : W (fun x => ∑ i ∈ s, f i x) z = ∑ i ∈ s, W (f i) z := by
  rw [W, fderiv_fun_sum hf]
  simp only [W, Finset.sum_sub_distrib, sum_apply, ← Finset.mul_sum]; push_cast; rfl

lemma W_sub {u v : ℂ → ℝ} {z : ℂ} (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v z) : W (fun x => u x - v x) z = W u z - W v z := by
  rw [W, W, W, fderiv_fun_sub hu hv]; simp only [sub_apply]; push_cast; ring

lemma Rad.W_Ph (h : Rad E e₀ a R) (z : ℂ) : conj (W (Ph E e₀ a R) z) = ∑ e ∈ E, conj (W (S a e) z) - conj (W (S R e₀) z) := by
  have h1 : ∀ e, DifferentiableAt ℝ (S a e) z := fun e => (S_cd h.a0 e).differentiable two_ne_zero z
  have h2 : DifferentiableAt ℝ (S R e₀) z := (S_cd h.R0 e₀).differentiable two_ne_zero z
  have e1 : W (Ph E e₀ a R) z = ∑ e ∈ E, W (S a e) z - W (S R e₀) z := by
    have h3 : DifferentiableAt ℝ (fun x => ∑ e ∈ E, S a e x) z := DifferentiableAt.fun_sum fun e _ => h1 e
    rw [show Ph E e₀ a R = fun x => (∑ e ∈ E, S a e x - S R e₀ x) - (E.card - 1) from rfl, W_sub_const, W_sub h3 h2, W_sum _ fun e _ => h1 e]
  rw [e1, map_sub, map_sum]

/-- `∫ φ λ²` as a sum over the circles -/
lemma Rad.main (hU : PlaneUnif) (hE : (E : Set ℂ).Nontrivial) (h : Rad E e₀ a R) :
    (∀ e ∈ E, Integrable fun z => conj (W (S a e) z) * V E z) ∧ (Integrable fun z => conj (W (S R e₀) z) * V E z) ∧
    ((∫ z, Ph E e₀ a R z * lam (E : Set ℂ)ᶜ z ^ 2 : ℝ) : ℂ) = (∫ z, conj (W (S R e₀) z) * V E z) - ∑ e ∈ E, ∫ z, conj (W (S a e) z) * V E z := by
  have hf := E.finite_toSet
  have hX : IsOpen (E : Set ℂ)ᶜ := hf.isClosed.isOpen_compl
  have hV : ∀ z ∈ (E : Set ℂ)ᶜ, ContDiffAt ℝ 1 (V E) z := fun z hz => (lam_facts hU hf hE hz).2.1
  have hVc : ContinuousOn (V E) (E : Set ℂ)ᶜ := fun z hz => (hV z hz).continuousAt.continuousWithinAt
  have hcs : ∀ {b : ℝ} (hb : 0 < b) (e : ℂ), HasCompactSupport fun z => conj (W (S b e) z) := fun {b} hb e =>
    (isCompact_closedBall e (2 * b)).of_isClosed_subset (isClosed_tsupport _) fun z hz => mem_closedBall_iff_norm.2 (tsupport_WS hb e hz).2
  have hcc : ∀ {b : ℝ} (hb : 0 < b) (e : ℂ), Continuous fun z => conj (W (S b e) z) := fun hb e => Complex.continuous_conj.comp (cont_W ((S_cd hb e).of_le one_le_two))
  have i1 : ∀ e ∈ E, Integrable fun z => conj (W (S a e) z) * V E z := fun e he => int_mul hX (hcc h.a0 e) hVc (hcs h.a0 e) fun z hz hzE => by
    obtain ⟨h1, h2⟩ := tsupport_WS h.a0 e hz
    have h3 : z ≠ e := fun h4 => by rw [h4, sub_self, norm_zero] at h1; linarith [h.a0]
    linarith [h.sep z hzE e he h3, h.a0]
  have i2 : Integrable fun z => conj (W (S R e₀) z) * V E z := int_mul hX (hcc h.R0 e₀) hVc (hcs h.R0 e₀) fun z hz hzE => by
    linarith [(tsupport_WS h.R0 e₀ hz).1, h.far z hzE, h.a0]
  refine ⟨i1, i2, ?_⟩
  have h1 := by_parts hX h.cd h.cpt h.supp_sub hV
  have h2 : ∀ z, (Ph E e₀ a R z : ℂ) * (fderiv ℝ (V E) z 1 + I * fderiv ℝ (V E) z I) = ((Ph E e₀ a R z * lam (E : Set ℂ)ᶜ z ^ 2 : ℝ) : ℂ) := fun z => by
    by_cases hz : z ∈ (E : Set ℂ)ᶜ
    · rw [(lam_facts hU hf hE hz).2.2.2, ofReal_mul]
    · rw [image_eq_zero_of_notMem_tsupport fun h3 => hz (h.supp_sub h3)]; simp
  simp_rw [h2, h.W_Ph, sub_mul, Finset.sum_mul] at h1
  rw [integral_complex_ofReal, integral_sub (integrable_finsetSum _ i1) i2, integral_finsetSum _ i1] at h1
  rw [h1]; ring

lemma circle_tendsto {ι : Type*} {l : Filter ι} {b : ι → ℝ} {e : ℂ} {F : ℂ → ℂ} (hb : ∀ᶠ k in l, 0 < b k ∧ Integrable fun z => conj (W (S (b k) e) z) * F z)
    (h : ∀ ε > 0, ∀ᶠ k in l, ∀ z, b k ≤ ‖z - e‖ → ‖z - e‖ ≤ 2 * b k → ‖(z - e) * F z + 1‖ ≤ ε) : Tendsto (fun k => ∫ z, conj (W (S (b k) e) z) * F z) l (𝓝 (-(2 * π))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp := Real.pi_pos
  filter_upwards [hb, h (ε / (4 * π)) (by positivity)] with k h1 h2
  rw [dist_eq_norm, sub_neg_eq_add]
  refine (circle_est h1.1 h1.2 h2).trans_lt ?_
  have : 2 * π * (ε / (4 * π)) = ε / 2 := by field_simp; norm_num
  linarith

/-- the radii `1/(k+1)` and `k + 1` -/
lemma rad_ev (E : Finset ℂ) (e₀ : ℂ) : ∀ᶠ k : ℕ in atTop, Rad E e₀ (1 / ((k : ℝ) + 1)) ((k : ℝ) + 1) := by
  have t1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t2 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ k : ℕ in atTop, ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → 4 * (1 / ((k : ℝ) + 1)) ≤ ‖e - e'‖ := by
    refine (Finset.eventually_all E).2 fun e _ => (Finset.eventually_all E).2 fun e' _ => ?_
    by_cases h : e = e'
    · exact Eventually.of_forall fun k h' => absurd h h'
    · have := t1.const_mul 4
      rw [mul_zero] at this
      filter_upwards [this.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 h))] with k hk _ using hk.le
  have h2 : ∀ᶠ k : ℕ in atTop, ∀ e ∈ E, ‖e - e₀‖ + 2 < (k : ℝ) + 1 := (Finset.eventually_all E).2 fun e _ => t2.eventually_gt_atTop _
  filter_upwards [h1, h2] with k h1 h2
  have h3 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
  exact ⟨by positivity, by positivity, h1, fun e he => by linarith [h2 e he]⟩

/-- **Gauss-Bonnet**: the plane without `n ≥ 2` points has hyperbolic area `2π(n - 1)` -/
theorem area (hU : PlaneUnif) (E : Finset ℂ) (hE : (E : Set ℂ).Nontrivial) :
    ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) = ENNReal.ofReal (2 * π * (E.card - 1)) := by
  obtain ⟨e₀, h0⟩ := hE.nonempty
  have h0 : e₀ ∈ E := h0
  have hf := E.finite_toSet
  have hX : IsOpen (E : Set ℂ)ᶜ := hf.isClosed.isOpen_compl
  set a : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  set R : ℕ → ℝ := fun k => (k : ℝ) + 1
  have t1 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have t2 : Tendsto R atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hrad : ∀ᶠ k in atTop, Rad E e₀ (a k) (R k) := rad_ev E e₀
  set f : ℂ → ℝ := fun z => lam (E : Set ℂ)ᶜ z ^ 2 with hfd
  have c1 : ∀ e ∈ E, Tendsto (fun k => ∫ z, conj (W (S (a k) e) z) * V E z) atTop (𝓝 (-(2 * π))) := fun e he => by
    refine circle_tendsto (hrad.mono fun k hk => ⟨hk.a0, (hk.main hU hE).1 e he⟩) fun ε hε => ?_
    have h1 := Metric.tendsto_nhds.1 (tendsto_puncture hU hf hE he) ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
    obtain ⟨δ, hδ, h1⟩ := h1
    have h2 := t1.const_mul 2
    rw [mul_zero] at h2
    filter_upwards [hrad, h2.eventually_lt_const hδ] with k hk h2 z h3 h4
    have := h1 (y := z) (by rw [dist_eq_norm]; linarith) fun h5 => by
      rw [mem_singleton_iff.1 h5, sub_self, norm_zero] at h3; linarith [hk.a0]
    rw [dist_eq_norm, sub_neg_eq_add] at this; exact this.le
  have c2 : Tendsto (fun k => ∫ z, conj (W (S (R k) e₀) z) * V E z) atTop (𝓝 (-(2 * π))) := by
    refine circle_tendsto (hrad.mono fun k hk => ⟨hk.R0, (hk.main hU hE).2.1⟩) fun ε hε => ?_
    have h1 := Metric.tendsto_nhds.1 (tendsto_infty hU hf hE h0) ε hε
    rw [← comap_dist_right_atTop e₀, eventually_comap, eventually_atTop] at h1
    obtain ⟨r, h1⟩ := h1
    filter_upwards [t2.eventually_ge_atTop r] with k hk z h3 h4
    have := h1 _ (hk.trans h3) z (dist_eq_norm _ _)
    rw [dist_eq_norm, sub_neg_eq_add] at this; exact this.le
  have lim : Tendsto (fun k => ∫ z, Ph E e₀ (a k) (R k) z * f z) atTop (𝓝 (2 * π * (E.card - 1))) := by
    have h1 := c2.sub (tendsto_finsetSum E c1)
    have h2 : -(2 * (π : ℂ)) - ∑ _e ∈ E, -(2 * (π : ℂ)) = ((2 * π * (E.card - 1) : ℝ) : ℂ) := by rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
    rw [h2] at h1
    have h3 := (Complex.continuous_re.tendsto _).comp h1
    rw [ofReal_re] at h3
    refine h3.congr' (hrad.mono fun k hk => ?_)
    rw [Function.comp_apply, ← (hk.main hU hE).2.2, ofReal_re]
  -- the integrals as `lintegral`
  have hfc : ContinuousOn f (E : Set ℂ)ᶜ := fun z hz => by
    have h1 := (lam_facts hU hf hE hz)
    have h2 : (fun y => Real.exp (Real.log (lam (E : Set ℂ)ᶜ y)) ^ 2) =ᶠ[𝓝 z] f := by
      filter_upwards [hX.mem_nhds hz] with y hy
      rw [Real.exp_log (lam_facts hU hf hE hy).1]
    exact ((h1.2.2.1.continuousAt.rexp.pow 2).congr h2).continuousWithinAt
  have hlint : ∀ᶠ k in atTop, ENNReal.ofReal (∫ z, Ph E e₀ (a k) (R k) z * f z) = ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (Ph E e₀ (a k) (R k) z * f z) := by
    filter_upwards [hrad] with k hk
    have hc : Continuous fun z => Ph E e₀ (a k) (R k) z * f z := by
      refine continuous_iff_continuousAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport (Ph E e₀ (a k) (R k))
      · exact hk.cd.continuous.continuousAt.mul (hfc.continuousAt (hX.mem_nhds (hk.supp_sub hz)))
      · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hz] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    rw [ofReal_integral_eq_lintegral_ofReal (hc.integrable_of_hasCompactSupport hk.cpt.mul_right) (Eventually.of_forall fun z => mul_nonneg (hk.mem z).1 (sq_nonneg _)),
      setLIntegral_eq_of_support_subset fun z hz => hk.supp_sub (subset_tsupport _ fun h1 => hz (by simp [h1]))]
  have lim' : Tendsto (fun k => ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (Ph E e₀ (a k) (R k) z * f z)) atTop (𝓝 (ENNReal.ofReal (2 * π * (E.card - 1)))) :=
    (ENNReal.tendsto_ofReal lim).congr' hlint
  refine le_antisymm ?_ (le_of_tendsto lim' ?_)
  · rw [← lim'.liminf_eq]
    have h1 : ∀ᵐ z ∂(volume.restrict (E : Set ℂ)ᶜ), ENNReal.ofReal (f z) = liminf (fun k => ENNReal.ofReal (Ph E e₀ (a k) (R k) z * f z)) atTop := by
      filter_upwards [ae_restrict_mem hX.measurableSet] with z hz
      refine (Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)).symm
      have h2 : ∀ᶠ k in atTop, ∀ e ∈ E, 2 * a k < ‖z - e‖ := (Finset.eventually_all E).2 fun e he => by
        have h3 := t1.const_mul 2
        rw [mul_zero] at h3
        exact h3.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 fun h4 => hz (h4 ▸ he)))
      filter_upwards [hrad, h2, t2.eventually_ge_atTop ‖z - e₀‖] with k hk h2 h3
      rw [hk.away fun e he => (h2 e he).le, S_zero hk.R0 h3, sub_zero, one_mul]
    rw [lintegral_congr_ae h1]
    have hPc : ∀ k, Continuous (Ph E e₀ (a k) (R k)) := fun k => by
      have : ∀ b e, Continuous (S b e) := fun b e => (psi_cd b).continuous.comp (by fun_prop)
      exact ((continuous_finsetSum _ fun e _ => this _ e).sub (this _ _)).sub continuous_const
    exact lintegral_liminf_le' fun k => ((hPc k).aemeasurable.mul (hfc.aemeasurable hX.measurableSet)).ennreal_ofReal
  · filter_upwards [hrad] with k hk
    refine lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_
    exact mul_le_of_le_one_left (sq_nonneg _) (hk.mem z).2

end Area

/-- Punctured plane has exact curvature -1 area; no dynamics
hypothesis and no postulated uniformization. -/
theorem actual_area (E : Finset ℂ) (hE : (E : Set ℂ).Nontrivial) :
    ∫⁻ z in (E : Set ℂ)ᶜ, ENNReal.ofReal (lam (E : Set ℂ)ᶜ z ^ 2) =
      ENNReal.ofReal (2 * π * (E.card - 1)) := area planeUnif E hE

theorem actual_Uniformization : Uniformization :=
  ⟨GeneralMultibrot.UnboundedPunctureCharts.actual_cuspChart,actual_area⟩

end GeneralMultibrot.UnboundedPuncturedArea
