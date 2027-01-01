/- Joint holomorphic evaluation and actual critical-period
submersion on degree-d normalized analytic Banach slices. Adapted
from pinned Kurik MLC/LgB/LgD/LyC3, retaining every degree-d jet. -/
module
public import GeneralMultibrot.ActualPrimitiveBanachSlice
public import GeneralMultibrot.ActualPrimitiveBanachAnalyticLimit
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveBanachEvaluation
set_option maxHeartbeats 3200000
variable {d:ℕ}{U:Set ℂ}
/-- **evaluation is analytic in both variables** -/
theorem joint (hU : IsOpen U) (k : Tan d U) {a : ℂ} (ha : a ∈ U) : AnalyticAt ℂ (fun p : Tan d U × ℂ => fn p.1 p.2) (k, a) := by
  obtain ⟨ρ, hρ, hρU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds ha)
  let e : Tan d U → ℂ → ℂ := fun h z => fn h z - z ^ d
  have hev : ∀ h : Tan d U, ∀ z (hz : z ∈ closure U), e h z = h.1 ⟨z, hz⟩ := fun h z hz => by simp only [e]; rw [fn_of h hz, add_sub_cancel_right]
  have hed : ∀ h, DifferentiableOn ℂ (e h) U := fun h => (fn_diff h).1.sub (by fun_prop)
  have hcd : ∀ h (j : ℕ), ContDiffAt ℂ j (e h) a := fun h j => ((hed h).analyticAt (hU.mem_nhds ha)).contDiffAt
  have hadd : ∀ (j : ℕ) h h', iteratedDeriv j (e (h + h')) a = iteratedDeriv j (e h) a + iteratedDeriv j (e h') a := fun j h h' => by
    rw [← iteratedDeriv_fun_add (hcd h j) (hcd h' j)]
    refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
    filter_upwards [hU.mem_nhds ha] with z hz
    rw [hev _ z (subset_closure hz), hev _ z (subset_closure hz), hev _ z (subset_closure hz)]; rfl
  have hsmul : ∀ (j : ℕ) (c : ℂ) h, iteratedDeriv j (e (c • h)) a = c • iteratedDeriv j (e h) a := fun j c h => by
    rw [← iteratedDeriv_const_smul_field]
    refine Filter.EventuallyEq.iteratedDeriv_eq j ?_
    filter_upwards [hU.mem_nhds ha] with z hz
    rw [Pi.smul_apply, hev _ z (subset_closure hz), hev _ z (subset_closure hz)]; rfl
  have hbd : ∀ (j : ℕ) h, ‖iteratedDeriv j (e h) a‖ ≤ j.factorial / ρ ^ j * ‖h‖ := fun j h => by
    have hd : DiffContOnCl ℂ (e h) (ball a ρ) := ((hed h).mono (by rw [closure_ball _ hρ.ne']; exact hρU)).diffContOnCl
    refine (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hρ hd fun z hz => ?_).trans_eq (by ring : (j.factorial : ℝ) * ‖h‖ / ρ ^ j = _)
    rw [hev _ z (subset_closure (hρU (sphere_subset_closedBall hz)))]; exact h.1.norm_coe_le_norm _
  let C : ℕ → Tan d U →L[ℂ] ℂ := fun j => LinearMap.mkContinuous { toFun := fun h => iteratedDeriv j (e h) a, map_add' := hadd j, map_smul' := hsmul j } (j.factorial / ρ ^ j) (hbd j)
  have hC : ∀ j h, C j h = iteratedDeriv j (e h) a := fun j h => rfl
  let S : ℕ → Tan d U × ℂ → ℂ := fun N p => ∑ j ∈ Finset.range N, (j.factorial : ℂ)⁻¹ * (p.2 - a) ^ j * C j p.1
  have hSan : ∀ N, AnalyticOnNhd ℂ (S N) (ball (k, a) (ρ / 2)) := fun N p _ => by
    refine Finset.analyticAt_fun_sum _ fun j _ => ?_
    exact (analyticAt_const.mul ((analyticAt_snd.sub analyticAt_const).pow j)).mul (((C j).analyticAt _).comp analyticAt_fst)
  have hb : ∀ p ∈ ball (k, a) (ρ / 2), ‖p.1‖ ≤ ‖k‖ + ρ / 2 ∧ ‖p.2 - a‖ ≤ ρ / 2 := fun p hp => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hp
    exact ⟨by have := norm_le_norm_add_norm_sub' p.1 k; linarith [hp.1], hp.2.le⟩
  have hlim := GeneralMultibrot.ActualPrimitiveBanachAnalyticLimit.analytic_lim (F₀ := fun p : Tan d U × ℂ => e p.1 p.2) hSan (C := (‖k‖ + ρ / 2) * 2) (fun N p hp => ?_) fun p hp => ?_
  · have h1 : (fun p : Tan d U × ℂ => fn p.1 p.2) = fun p => e p.1 p.2 + p.2 ^ d := by funext p; simp only [e]; ring
    rw [h1]
    exact (hlim _ (mem_ball_self (half_pos hρ))).add (analyticAt_snd.pow d)
  · obtain ⟨b1, b2⟩ := hb p hp
    have h3 : ∀ j ∈ Finset.range N, ‖(j.factorial : ℂ)⁻¹ * (p.2 - a) ^ j * C j p.1‖ ≤ (‖k‖ + ρ / 2) * (1 / 2) ^ j := fun j _ => by
      rw [norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, hC]
      have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
      calc (j.factorial : ℝ)⁻¹ * ‖p.2 - a‖ ^ j * ‖iteratedDeriv j (e p.1) a‖ ≤ (j.factorial : ℝ)⁻¹ * (ρ / 2) ^ j * (j.factorial / ρ ^ j * (‖k‖ + ρ / 2)) := by
            gcongr; exact (hbd j p.1).trans (by gcongr)
        _ = _ := by rw [div_pow, div_pow, one_pow]; field_simp
    refine (norm_sum_le_of_le _ h3).trans ?_
    rw [← Finset.mul_sum]
    have := (summable_geometric_two).sum_le_tsum (Finset.range N) fun _ _ => by positivity
    rw [tsum_geometric_two] at this
    gcongr
  · have hz : p.2 ∈ ball a ρ := by
      have := (hb p hp).2; rw [mem_ball, dist_eq_norm]; linarith
    have h4 := (Complex.hasSum_taylorSeries_on_ball (f := e p.1) ((hed p.1).mono (ball_subset_closedBall.trans hρU)) hz).tendsto_sum_nat
    refine h4.congr fun N => Finset.sum_congr rfl fun j _ => ?_
    rw [hC, smul_eq_mul, smul_eq_mul]; ring

/-- **the iterates are analytic in the map** -/
theorem psi_an (hU : IsOpen U) (k : Tan d U) (z : ℂ) : ∀ n : ℕ, (∀ i < n, (fn k)^[i] z ∈ U) → AnalyticAt ℂ (fun h : Tan d U => (fn h)^[n] z) k := fun n => by
  induction n with
  | zero => exact fun _ => analyticAt_const
  | succ n ih =>
    intro hn
    simp only [Function.iterate_succ_apply']
    exact AnalyticAt.comp (g := fun p : Tan d U × ℂ => fn p.1 p.2) (f := fun h : Tan d U => (h, (fn h)^[n] z)) (joint hU k (hn n n.lt_succ_self)) (AnalyticAt.prod analyticAt_id (ih fun i hi => hn i (hi.trans n.lt_succ_self)))

lemma fn_line (h e : Tan d U) (l : ℂ) {w : ℂ} (hw : w ∈ closure U) : fn (h + l • e) w = fn h w + l * (fn e w - w ^ d) := by
  rw [fn_of _ hw, fn_of _ hw, fn_of _ hw]
  change h.1 ⟨w, hw⟩ + l * e.1 ⟨w, hw⟩ + w ^ d = _
  ring

theorem exists_dir (hU : IsOpen U) (hb : Bornology.IsBounded U) {m : Tan d U} {n : ℕ} (hn : 1 ≤ n) (horb : ∀ i, (fn m)^[i] 0 ∈ U) (hper : (fn m)^[n] 0 = 0) (hmin : ∀ i, 0 < i → i < n → (fn m)^[i] 0 ≠ 0) :
    ∃ v, fderiv ℂ (fun h : Tan d U => (fn h)^[n] 0) m v ≠ 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  set c : ℕ → ℂ := fun i => (fn m)^[i] 0 with hc
  -- a function that vanishes on the critical orbit except at its last point
  obtain ⟨F, F1, F2, F3, F4⟩ : ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (fun z => F z - F 0) =O[𝓝 0] (fun z : ℂ => z ^ (d+1)) ∧ (∀ i < p, F (c i) = 0) ∧ F (c p) ≠ 0 := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact ⟨fun _ => 1, by fun_prop, by simpa using Asymptotics.isBigO_zero _ _, fun i hi => absurd hi (Nat.not_lt_zero _), one_ne_zero⟩
    · let q : ℂ → ℂ := fun z => ∏ i ∈ Finset.Ico 1 p, (z - c i)
      have hq : Differentiable ℂ q := by fun_prop
      refine ⟨fun z => z ^ (d+1) * q z, by fun_prop, ?_, fun i hi => ?_, mul_ne_zero (pow_ne_zero (d+1) (hmin p hp p.lt_succ_self)) (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun e => ?_)⟩
      · have h1 : (fun z : ℂ => z ^ (d+1) * q z) =O[𝓝 0] fun z : ℂ => z ^ (d+1) := by
          simpa using (Asymptotics.isBigO_refl (fun t : ℂ => t ^ (d+1)) (𝓝 0)).mul ((hq.continuous.tendsto 0).isBigO_one ℂ)
        exact h1.congr_left fun z => by ring
      · rcases Nat.eq_zero_or_pos i with rfl | h0
        · simp [hc,zero_pow (Nat.succ_ne_zero d)]
        · show c i ^ (d+1) * q (c i) = 0
          rw [show q (c i) = 0 from Finset.prod_eq_zero (Finset.mem_Ico.2 ⟨h0, hi⟩) (sub_self _), mul_zero]
      · -- the points of the orbit are distinct
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
        refine hmin (1 + i) (by omega) (by omega) ?_
        have h3 : (fn m)^[1] (c p) = 0 := by rw [hc]; simp only; rw [← Function.iterate_add_apply, add_comm]; exact hper
        rw [e, hc] at h3
        simpa only [← Function.iterate_add_apply] using h3
  obtain ⟨v, hv⟩ := exists_tan hb F1.diffContOnCl F2
  have hline : ∀ (l : ℂ) z, z ∈ U → fn (m + l • v) z = fn m z + l * F z := fun l z hz => by
    rw [fn_line m v l (subset_closure hz), fn_of v (subset_closure hz), hv, add_sub_cancel_right]
  have hit : ∀ (l : ℂ), ∀ i ≤ p, (fn (m + l • v))^[i] 0 = c i := fun l i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega), hline l _ (horb i), F3 i (by omega), mul_zero, add_zero]
      simp only [hc, Function.iterate_succ_apply']
  have hval : ∀ l : ℂ, (fn (m + l • v))^[p + 1] 0 = l * F (c p) := fun l => by
    rw [Function.iterate_succ_apply', hit l p le_rfl, hline l _ (horb p)]
    have : fn m (c p) = 0 := by rw [← hper, Function.iterate_succ_apply']
    rw [this, zero_add]
  refine ⟨v, fun h0 => F4 ?_⟩
  have d1 : HasDerivAt (fun l : ℂ => m + l • v) v 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add m; simpa using this
  have d2 : HasDerivAt (fun l : ℂ => (fn (m + l • v))^[p + 1] 0) (fderiv ℂ (fun h : Tan d U => (fn h)^[p + 1] 0) m v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℂ) (l := fun h : Tan d U => (fn h)^[p + 1] 0) ?_ d1
    rw [zero_smul, add_zero]
    exact (psi_an hU m 0 (p + 1) fun i _ => horb i).differentiableAt.hasFDerivAt
  have d3 : HasDerivAt (fun l : ℂ => (fn (m + l • v))^[p + 1] 0) (F (c p)) 0 := by
    simp only [hval]; simpa using (hasDerivAt_id (0 : ℂ)).mul_const (F (c p))
  rw [d3.unique d2, h0]


end GeneralMultibrot.ActualPrimitiveBanachEvaluation
