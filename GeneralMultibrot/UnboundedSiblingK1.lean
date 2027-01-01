/- Degree-d adaptation of Kaarel Kurik, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. SiblingPassage section; genuine rotated predecessor. -/
module
public import GeneralMultibrot.UnboundedSibling20_3
public import GeneralMultibrot.UnboundedSiblingFirstRotation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.SibP
open GeneralMultibrot.Passage (Comp PassageHyp Est ell g kap hq cover X tpi_ne C0 cw)
open GeneralMultibrot.SatelliteChains (UU ll JJ)
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays (Bot dp dp_re dp_mul dp_add_int dp_cont)
open GeneralMultibrot.UnboundedNearRoot (f)
variable [Deg : CuspDegree]
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
namespace Rec
variable {R : Rec} {v : ℂ}
lemma F_iter_z (a t : ℕ) : (R.F v)^[a] (R.z v t) = R.z v (R.n * a + t) := by
  rw [F, ← Function.iterate_mul, z, z, ← Function.iterate_add_apply]

end Rec

/-! ## Two orbits in one chart -/

/-- Cauchy's estimate for the displacement -/
lemma D_lip {c : Comp} {m : ℕ} {v : ℂ} (hd : Differentiable ℂ (c.F v)) (he : c.e m v ≠ 0) {K R : ℝ}
    (hK : ∀ x : ℂ, ‖x‖ ≤ R + 1 → ‖c.D m v x‖ ≤ K) {x y : ℂ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖c.D m v y - c.D m v x‖ ≤ K * ‖y - x‖ := by
  have hD : Differentiable ℂ (c.D m v) := fun x => (D_deriv hd he x).differentiableAt
  refine (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le (fun z _ => hD z) (fun z hz => ?_)
    (by simpa using hx) (by simpa using hy)
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := z) (R := 1) (C := K) one_pos hD.diffContOnCl
    fun w hw => hK w (by
      have h1 : ‖w - z‖ = 1 := by simpa [dist_eq_norm] using hw
      have h2 : ‖z‖ ≤ R := by simpa using hz
      have := norm_le_norm_add_norm_sub' w z; linarith)
  simpa using this

/-- As long as the orbit of `Q` stays in a bounded part of the chart, an orbit that starts close to it stays close. -/
lemma track {c : Comp} {m : ℕ} {v : ℂ} (hd : Differentiable ℂ (c.F v)) (he : c.e m v ≠ 0) {K R δ : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x : ℂ, ‖x‖ ≤ R + 2 → ‖c.D m v x‖ ≤ K) {P Q : ℂ} {N : ℕ}
    (hQ : ∀ ν ≤ N, ‖pos c m v ((c.F v)^[ν] Q)‖ ≤ R) (h0 : ‖pos c m v P - pos c m v Q‖ ≤ δ)
    (hδ : Real.exp (K * N) * δ ≤ 1) :
    ∀ ν ≤ N, ‖pos c m v ((c.F v)^[ν] P) - pos c m v ((c.F v)^[ν] Q)‖ ≤ Real.exp (K * ν) * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h0
  intro ν
  induction ν with
  | zero => intro _; simpa using h0
  | succ ν ih =>
    intro hν
    have h1 := ih (by omega)
    have h2 : Real.exp (K * ν) * δ ≤ 1 := by
      refine le_trans ?_ hδ
      gcongr
      exact_mod_cast (by omega : ν ≤ N)
    set x := pos c m v ((c.F v)^[ν] Q) with hx
    set y := pos c m v ((c.F v)^[ν] P) with hy
    have hxR := hQ ν (by omega)
    have hyR : ‖y‖ ≤ R + 1 := by have := norm_le_norm_add_norm_sub' y x; linarith
    have step : ∀ z : ℂ, pos c m v (c.F v z) = pos c m v z + c.D m v (pos c m v z) := by
      intro z
      have : c.D m v (pos c m v z) = (c.F v z - z) / c.e m v := by rw [Comp.D, ch_pos he]
      rw [this, pos, pos]; field_simp; ring
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', step, step, ← hx, ← hy]
    have h3 := D_lip hd he (R := R + 1) (K := K) (fun z hz => hK z (by linarith)) (x := x) (y := y) (by linarith) hyR
    calc ‖y + c.D m v y - (x + c.D m v x)‖ = ‖(y - x) + (c.D m v y - c.D m v x)‖ := by congr 1; ring
      _ ≤ ‖y - x‖ + K * ‖y - x‖ := (norm_add_le _ _).trans (by linarith)
      _ = (1 + K) * ‖y - x‖ := by ring
      _ ≤ Real.exp K * (Real.exp (K * ν) * δ) := by
          have := Real.add_one_le_exp K
          exact mul_le_mul (by linarith) h1 (norm_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring

section
variable {ι : Type*} {S : ι → Rec} {r : ℝ} {L : Filter ι}

/-- (20.6) at the origin of the chart at the turn `J` in the phase `i₀` -/
lemma phase_dF (H : Fam S r) (hk : Tendsto (fun i => (S i).k) L atTop) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π)
    {J i₀ : ι → ℕ} {v : ι → ℂ} (hJ : Tendsto J L atTop) (hi : ∀ᶠ i in L, i₀ i < (S i).n)
    (hvr : ∀ᶠ i in L, ‖v i‖ < r) (hv : ∀ᶠ i in L, ‖(J i : ℂ) * v i‖ ≤ 2 * π - ε) :
    Tendsto (fun i => J i * (deriv ((S i).F (v i)) ((S i).z (v i) (J i * (S i).n + i₀ i)) - 1)
      - kap (J i * v i)) L (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨k₀, J₀, h⟩ := H.h165 ε hε hε' 1 (δ / 2) (half_pos hδ)
  filter_upwards [hk.eventually_ge_atTop k₀, hJ.eventually_ge_atTop J₀, hv, hi, hvr] with i h1 h2 h3 h4 h5
  obtain ⟨h6, h7⟩ := h i h1 _ h2 _ h3 _ h4
  set u := (S i).z (v i) (J i * (S i).n + i₀ i)
  set e := (S i).z (v i) (J i * (S i).n + (i₀ i + (S i).h) % (S i).n) - u
  have hd : Differentiable ℂ ((S i).F (v i)) := Passage.F_diff H.pass i h5
  have hch : ∀ y : ℂ, HasDerivAt (fun y => u + e * y) e y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul e).const_add u
  have hg : ∀ y, HasDerivAt (g (J i * v i)) (kap (J i * v i) * exp (2 * π * I * y)) y := fun y => by
    have h8 := ((((hasDerivAt_id y).const_mul (2 * π * I : ℂ)).cexp.const_mul (kap (J i * v i))).sub_const
      (J i * v i : ℂ)).div_const (2 * π * I)
    refine h8.congr_deriv ?_
    have := tpi_ne
    simp only [id, mul_one]; field_simp
  have hφ : ∀ y : ℂ, HasDerivAt (fun y => J i * (((S i).F (v i) (u + e * y) - (u + e * y)) / e) - g (J i * v i) y)
      (J i * (deriv ((S i).F (v i)) (u + e * y) - 1) - kap (J i * v i) * exp (2 * π * I * y)) y := fun y => by
    refine (((((hd _).hasDerivAt.comp y (hch y)).sub (hch y)).div_const e).const_mul (J i : ℂ)).fun_sub (hg y)
      |>.congr_deriv ?_
    field_simp
  have hφd : Differentiable ℂ (fun y => J i * (((S i).F (v i) (u + e * y) - (u + e * y)) / e) - g (J i * v i) y) :=
    fun y => (hφ y).differentiableAt
  have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1) (C := δ / 2) one_pos
    hφd.diffContOnCl (fun y hy => h7 y (by simpa using hy.le))
  rw [(hφ _).deriv, div_one] at this
  rw [dist_zero_right]
  simp only [mul_zero, add_zero, Complex.exp_zero, mul_one] at this
  linarith

/-- (20.5) along a sequence: `|ζ_0(s) + w(s)| = o(|e_m|)` if `w(s)` has a bounded position in the chart at `m`. -/
lemma opp_small (H : Fam S r) (hL : Lg S L) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) {η : ℝ} (hη : η ≤ 1) {m : ι → ℕ}
    {ρ s : ι → ℝ} {v τ : ι → ℂ} (hm : Tendsto m L atTop) (hOn : ∀ᶠ i in L, On (S i) η (ρ i) (v i) (τ i))
    (hv : ∀ᶠ i in L, ‖(m i : ℂ) * v i‖ ≤ 2 * π - ε) {R : ℝ}
    (hR : ∀ᶠ i in L, ‖pos (S i).comp (m i) (v i) ((S i).w (v i) (s i))‖ ≤ R) {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1)
    (hs0 : ∀ᶠ i in L, 0 ≤ s i) (hs : ∀ᶠ i in L, s i + 1 ≤ (S i).q - 4 - c * m i)
    (hsρ : ∀ᶠ i in L, ρ i ≤ (S i).q - s i) :
    Tendsto (fun i => ‖(S i).ze (v i) 0 (s i) - (S i).rot*(S i).w (v i) (s i)‖ / ‖(S i).comp.e (m i) (v i)‖) L (𝓝 0) := by
  have hk := hL.k_top H
  set j : ι → ℕ := fun i => ⌊c * m i⌋₊ with hj
  have hmr : Tendsto (fun i => ((m i : ℕ) : ℝ)) L atTop := tendsto_natCast_atTop_atTop.comp hm
  have hjt : Tendsto j L atTop := tendsto_nat_floor_atTop.comp (hmr.const_mul_atTop hc)
  have hjle : ∀ i, (j i : ℝ) ≤ c * m i := fun i => Nat.floor_le (by positivity)
  have hjm : ∀ i, (j i : ℝ) ≤ m i := fun i => (hjle i).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (m i)])
  have hjge : ∀ᶠ i in L, c / 2 * m i ≤ j i := by
    filter_upwards [(hmr.const_mul_atTop hc).eventually_ge_atTop 2] with i h
    have := Nat.lt_floor_add_one (c * m i)
    linarith
  have hvj : ∀ᶠ i in L, ‖(j i : ℂ) * v i‖ ≤ 2 * π - ε := hv.mono fun i h => by
    rw [norm_mul, Complex.norm_natCast] at h ⊢
    exact (mul_le_mul_of_nonneg_right (hjm i) (norm_nonneg _)).trans h
  obtain ⟨C, hC, hCb⟩ := pos_bdd (σ₀ := c / 2) (σ₁ := 1) (M := 2 * π - ε) (by positivity) (by linarith)
  have h1 := (seq_change H hk hε hε' hjt hm (r' := c / 2) (by positivity) (by linarith) hjge
    (Eventually.of_forall fun i => by nlinarith [hjm i, Nat.cast_nonneg (α := ℝ) (j i)]) hvj hv).2
  have hbd : ∀ᶠ i in L, ‖pos (S i).comp (m i) (v i) ((S i).comp.u (j i) (v i))‖ ≤ C + 1 := by
    filter_upwards [Metric.tendsto_nhds.1 h1 1 one_pos, hjge, hv, hvj, hm.eventually_gt_atTop 0] with i a1 a2 a3 a4 a5
    have a6 : (0 : ℝ) < m i := by exact_mod_cast a5
    have a7 : ‖posU (j i / m i) (m i * v i)‖ ≤ C := (hCb (j i / m i, m i * v i) (by
      refine ⟨⟨by rw [le_div_iff₀ a6]; exact a2, by rw [div_le_one a6]; exact hjm i⟩, a3, ?_⟩
      simp only [norm_mul, Complex.norm_natCast] at a4 ⊢
      rw [div_mul_eq_mul_div, div_le_iff₀ a6]; nlinarith)).2
    rw [dist_zero_right] at a1
    have := norm_le_norm_add_norm_sub' (((S i).comp.u (j i) (v i) - (S i).comp.u (m i) (v i)) / (S i).comp.e (m i) (v i))
      (posU (j i / m i) (m i * v i))
    rw [pos]; linarith
  have hρ : Tendsto ρ L atTop := tendsto_atTop_mono' L (hOn.mono fun i h => h.lo) (hL.rpow_top (by norm_num))
  have hlim : Tendsto (fun i => 32 * (R + (C + 1)) * (4 * (Deg.d:ℝ) ^ (-(ρ i - 1)))) L (𝓝 0) := by
    have a1 : Tendsto (fun x : ℝ => (Deg.d:ℝ) ^ (-(x - 1))) atTop (𝓝 0) := by
      have a2 := (tendsto_rpow_atBot_of_base_gt_one (Deg.d:ℝ) (by exact_mod_cast (show 1<Deg.d by have:=Deg.hd;omega))).comp
        (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id))
      refine a2.congr fun x => ?_
      simp [Function.comp, sub_eq_add_neg]
    simpa using ((a1.comp hρ).const_mul 4).const_mul (32 * (R + (C + 1)))
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hlim
  filter_upwards [hbd, hR, hs0, hs, hsρ, hOn, On.basic H hL, seq_e H hk hε hε' hm hv, hρ.eventually_ge_atTop 6]
    with i a1 a2 a3 a4 a5 a6 a7 a8 a9
  obtain ⟨b1, -, -, -, -, b6, T⟩ := a7 _ _ _ _ hη a6
  have hn := H.hn i
  have hn' : (1 : ℝ) ≤ (S i).n := by exact_mod_cast hn
  have he : 0 < ‖(S i).comp.e (m i) (v i)‖ := norm_pos_iff.2 a8.2
  have c1 : (S i).G (v i) ((S i).comp.u (j i) (v i)) ≤ (Deg.d:ℝ) ^ (-((S i).n * s i + 1)) := by
    rw [Rec.comp_u, Rec.G_z T]
    refine (mul_le_mul_of_nonneg_left a6.G (by positivity)).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_add (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega))]
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤Deg.d by have:=Deg.hd;omega)) ?_
    have := hjle i
    push_cast
    nlinarith
  have c0 : (S i).G (v i) 0 ≤ (Deg.d:ℝ) ^ (-((S i).n * s i + 1)) := by
    refine le_trans ?_ c1
    rw [Rec.comp_u, Rec.G_z T]
    exact le_mul_of_one_le_left (T.G_nonneg 0) (one_le_pow₀ (by exact_mod_cast (show 1≤Deg.d by have:=Deg.hd;omega)))
  have key := Rec.ze_zero T hn (H.hAB i) (H.hB i) (H.odd i) (H.actualBo i (v i)) (H.actualG i (v i)) (H.q2 i) a3 c0 c1 (by linarith)
  rw [div_le_iff₀ he]
  refine key.trans ?_
  have d1 : ‖(S i).w (v i) (s i) - (S i).comp.u (j i) (v i)‖ ≤ (R + (C + 1)) * ‖(S i).comp.e (m i) (v i)‖ := by
    have e1 : (S i).w (v i) (s i) - (S i).comp.u (j i) (v i)
        = (pos (S i).comp (m i) (v i) ((S i).w (v i) (s i)) - pos (S i).comp (m i) (v i) ((S i).comp.u (j i) (v i)))
          * (S i).comp.e (m i) (v i) := by
      have := a8.2
      rw [pos, pos]; field_simp; ring
    rw [e1, norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add a2 a1)) he.le
  have d2 : (Deg.d:ℝ) ^ (-(((S i).q : ℝ) - 1 - s i)) ≤ (Deg.d:ℝ) ^ (-(ρ i - 1)) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤Deg.d by have:=Deg.hd;omega)) (by linarith)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans a2
  calc _ ≤ 32 * ((R + (C + 1)) * ‖(S i).comp.e (m i) (v i)‖) * (4 * (Deg.d:ℝ) ^ (-(ρ i - 1))) := by gcongr
    _ = _ := by ring

end

end GeneralMultibrot.SibP
