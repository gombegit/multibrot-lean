/- Degree-d adaptation of pinned Kurik Sibling19 §§D–F (Apache-2.0).
Physical ray and collar limit; real conformal transport inherited. -/
module
public import GeneralMultibrot.UnboundedSibling19Limits
public import GeneralMultibrot.UnboundedSiblingNearPoints
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling19
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays (Full dp Par Wk dp_re)
open GeneralMultibrot.UnboundedNearRoot
open GeneralMultibrot.UnboundedNearRoot.Cyc (Disks InjDisks HasGreen sJ Entry)
open GeneralMultibrot.Visits (rad uu ee)
open GeneralMultibrot.ActualSiblingFam (k_le_n)
open GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.UnboundedSiblingAnglesGeneral
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

lemma chart_congr {Z : Cyc C Λ} {i j : ℤ} (h : (Z.n : ℤ) ∣ j - i) : Z.chart j = Z.chart i := by
  funext s z
  rw [Cyc.chart, Cyc.chart, Cyc.w_congr h, Cyc.δ_congr h]

/-- the middle at level `σ`, in the chart of the edge, in the limit -/
noncomputable def mid (σ : ℝ) : ℂ := X₀ (π + σ * I)

/-- the point of depth `nx - 1` on the external ray of angle `ϑ₀` -/
noncomputable def Sb.w1 {X : Full C Λ} {D : Disks X.sat} (W : Sb X D) (v : ℂ) (x : ℝ) : ℂ := X.B v (dp W.th0 (X.n * x - 1))

lemma im_mid (σ : ℝ) : ((π : ℂ) + σ * I).im = σ ∧ ((π : ℂ) + σ * I).re = π := by simp

namespace Lim
variable {ι : Type*} {F : Filter ι} {𝓒 : Set (Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} {X : ι → Full C Λ} {hX : ∀ ν, (X ν).sat ∈ 𝓒}
    {W : ∀ ν, Sb (X ν) (D _ (hX ν))} {J : ι → ℝ} {d : ι → ℕ} {M : ι → ℝ} {σ : ℝ} (H : Lim F X hX W J d M σ)
include H

/-- points near the middle of an edge, in its chart, are points of the collar with parameters near the middle -/
lemma near_mid (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ᶠ ν in F, ∀ (i : ℤ) (z : ℂ),
    ‖(X ν).Y.chart i (sJ (J ν)) z - mid σ‖ ≤ η → ∃ ω, (X ν).Y.par i (sJ (J ν)) ω = z ∧ ‖ω - (π + σ * I)‖ ≤ ε := by
  have hσ := H.σ_pos
  have hpi := Real.pi_pos
  obtain ⟨e, he, h1⟩ := Cyc.par_near (C := C) (Λ := Λ) hC hS (a := σ / 2) (b := 2 * σ) (ε := ε) (by positivity) hε
  have h2 := H.ev_real (P := fun Z J => ∀ i : ℤ, _) (Cyc.real_cutoff (h1.and
    (Cyc.par_close (C := C) (Λ := Λ) hC hS (a := σ / 2) (b := 2 * σ) (ε := e / 2) (by positivity) (by positivity) 1)))
  refine ⟨e / 2, by positivity, ?_⟩
  filter_upwards [h2] with ν h2 i z hz
  obtain ⟨h3, h4, -⟩ := h2 i
  obtain ⟨e1, e2⟩ := im_mid σ
  have h5 := h4 (π + σ * I) (by rw [e2, abs_of_pos hpi]; push_cast; linarith) (by rw [e1]; constructor <;> linarith)
  exact h3 (π + σ * I) (by rw [e2]; constructor <;> linarith) (by rw [e1]; constructor <;> linarith) z (by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (mid σ) _).trans ?_
    rw [norm_sub_rev (mid σ)]; rw [mid] at hz ⊢; linarith)

/-- points of the collar with parameters near the middle are near the middle in the chart -/
lemma mid_near (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ᶠ ν in F, ∀ (i : ℤ) (ω : ℂ),
    ‖ω - (π + σ * I)‖ ≤ η → ‖(X ν).Y.chart i (sJ (J ν)) ((X ν).Y.par i (sJ (J ν)) ω) - mid σ‖ ≤ ε := by
  have hσ := H.σ_pos
  have hpi := Real.pi_pos
  have h2 := H.ev_real (P := fun Z J => ∀ i : ℤ, _) (Cyc.real_cutoff
    (Cyc.par_close (C := C) (Λ := Λ) hC hS (a := σ / 2) (b := 2 * σ) (ε := ε / 2) (by positivity) (by positivity) 1))
  have h3 : ContinuousAt X₀ (π + σ * I) := (hasDerivAt_X₀ (by simpa using hσ)).continuousAt
  obtain ⟨η, hη, h4⟩ := Metric.continuousAt_iff.1 h3 (ε / 2) (by positivity)
  refine ⟨min (η / 2) (min (π / 2) (σ / 2)), by positivity, ?_⟩
  filter_upwards [h2] with ν h2 i ω hω
  simp only [le_min_iff] at hω
  obtain ⟨e1, e2⟩ := im_mid σ
  have h5 := abs_le.1 ((abs_re_le_norm _).trans hω.2.1)
  have h6 := abs_le.1 ((abs_im_le_norm _).trans hω.2.2)
  rw [sub_re, e2] at h5
  rw [sub_im, e1] at h6
  have h7 := (h2 i).1 ω (by rw [abs_le]; push_cast; constructor <;> linarith) ⟨by linarith, by linarith⟩
  have h8 := h4 (x := ω) (by rw [dist_eq_norm]; linarith)
  rw [dist_eq_norm] at h8
  refine (norm_sub_le_norm_sub_add_norm_sub _ (X₀ ω) _).trans ?_
  rw [mid]; linarith

/-- **the ray of angle `ϑ₀`**: by Propositions 17.9(a) and 17.12 the point of depth `nx - 1`, `x/J → σ`, tends to the middle of the edge
`(w_{1-h}, w_1)` -/
lemma ray_pos (hC : 0 < C) (hS : Schottky) (hE : Entry 𝓒) {x : ι → ℝ} (hx : Tendsto (fun ν => x ν / J ν) F (𝓝 σ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ν in F, ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).w1 ((-1 / J ν : ℝ) : ℂ) (x ν)) - mid σ‖ ≤ ε := by
  have hσ := H.σ_pos
  obtain ⟨η, hη, h1⟩ := H.mid_near hC hS (half_pos hε)
  obtain ⟨k₁, K₁, -, h12⟩ := Full.prop_17_12 (ActualRealVisitLimit.actual_real_visit_law hC hS) hC hS hE
  have h9 := H.ev_sat (D := D) (P := fun X _ J => ∀ t ∈ Icc (σ / 2) (2 * σ), ∀ j : ℤ, _) (Cyc.prop_17_9 hC hS hE (a := σ / 2) (b := 2 * σ)
    (ε := η / 2) (by positivity) (by positivity))
  set t : ι → ℝ := fun ν => x ν / J ν - 1 / ((X ν).n * J ν) with ht
  have htl : Tendsto t F (𝓝 σ) := by
    have h2 : Tendsto (fun ν => 1 / ((X ν).n * J ν)) F (𝓝 0) := by
      simp only [one_div]; exact (H.n_top.atTop_mul_atTop₀ H.J_top).inv_tendsto_atTop
    simpa only [sub_zero] using hx.sub h2
  filter_upwards [h1, h9, htl.eventually (Icc_mem_nhds (by linarith : σ / 2 < σ) (by linarith : σ < 2 * σ)),
    Metric.tendsto_nhds.1 htl (η / 2) (by positivity), H.ev_small, H.k_top.eventually_ge_atTop k₁] with ν a1 a2 a3 a4 a5 a6
  obtain ⟨Φ, a, β₁, P, Wa⟩ := (W ν).wake
  obtain ⟨-, -, -, ⟨m, hm⟩, h3⟩ := h12 (X ν) (hX ν) a6 Φ _ _ a P Wa
  obtain ⟨hJ0, hv1, hv2, hv3⟩ := Sb.small a5.1
  obtain ⟨-, ⟨ω, h4, h5⟩, -⟩ := a2 (t ν) a3 ((X ν).ix true + 1)
  have hn : (0 : ℝ) < (X ν).n := by exact_mod_cast (X ν).Y.n_pos
  have e1 : (X ν).sat.p (J ν) (t ν) ((X ν).ix true + 1) = (W ν).w1 ((-1 / J ν : ℝ) : ℂ) (x ν) := by
    rw [Cyc.Sat.p, ← hv3]
    refine ((X ν).pt_eq _ _ _ hv1 hv2).trans ?_
    refine ((X ν).bot _ hv1).congr ?_ (by rw [(W ν).G_zero hv1 hv2]; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)) _) ⟨m, hm⟩
    change ((X ν).n : ℝ) * t ν * J ν = _
    simp only [ht]; field_simp
  rw [h3] at h5
  rw [← e1, h5]
  refine (a1 _ ω ?_).trans (by linarith)
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((π : ℂ) + t ν * I) _).trans ?_
  have : ‖((π : ℂ) + t ν * I) - (π + σ * I)‖ ≤ η / 2 := by
    rw [show ((π : ℂ) + t ν * I) - (π + σ * I) = ((t ν - σ : ℝ) : ℂ) * I by push_cast; ring, norm_mul, norm_I, mul_one, norm_real]
    rw [Real.dist_eq] at a4; exact a4.le
  linarith

/-- **the point at `s = -4`**, [Jas26b, proof of Lemma 19.2], with Koebe's theorem in place of the hyperbolic density of `ℂ \ {0, 1}` -/
lemma start (hC : 0 < C) (hS : Schottky) (hE : Entry 𝓒) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ν in F, ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) (-4) (Real.exp (-1 / J ν))) - mid σ‖ ≤ ε := by
  have hpi := Real.pi_pos
  have hd2:(2:ℝ)≤Deg.d:=by exact_mod_cast Deg.hd
  have hd0:0<(Deg.d:ℝ):=by linarith
  have hd0le:1≤(Deg.d:ℝ):=by linarith
  have hd1:1<(Deg.d:ℝ):=by linarith
  have hx : Tendsto (fun ν => ((d ν : ℝ) - 4) / J ν) F (𝓝 σ) := by
    have h1 : Tendsto (fun ν => 4 / J ν) F (𝓝 0) := H.J_top.const_div_atTop 4
    simpa [sub_div] using H.dJ.sub h1
  set A := ‖mid σ‖ + 1 with hA
  have hA0 : 0 < A := by positivity
  have hsm : Tendsto (fun ν => 32 * A * (π * (Deg.d : ℝ) ^ (-(3 * (X ν).n : ℝ)))) F (𝓝 0) := by
    have h1 : Tendsto (fun ν => (Deg.d : ℝ) ^ (-(3 * (X ν).n : ℝ))) F (𝓝 0) :=
      (tendsto_rpow_atBot_of_base_gt_one Deg.d hd1).comp (tendsto_neg_atTop_atBot.comp (H.n_top.const_mul_atTop (by norm_num)))
    simpa using (h1.const_mul π).const_mul (32 * A)
  filter_upwards [H.ray_pos hC hS hE hx (lt_min (half_pos hε) one_pos), H.ev_small, hsm.eventually_lt_const (half_pos hε),
    H.d_top.eventually_ge_atTop 5, H.n_top.eventually_ge_atTop 2] with ν a1 a2 a3 a4 a5
  obtain ⟨hJ0, hv1, hv2, hv3⟩ := Sb.small a2.1
  have T := (X ν).bot _ hv1
  have hG0 := (W ν).G_zero hv1 hv2
  set v : ℂ := ((-1 / J ν : ℝ) : ℂ)
  set n : ℝ := ((X ν).n : ℝ) with hn
  set ω := dp (W ν).th0 (n * ((d ν : ℝ) - 4) - 1) with hω
  have hd4 : (4 : ℕ) ≤ d ν := by exact_mod_cast (by linarith : (4 : ℝ) ≤ d ν)
  have hωre : ω.re = (Deg.d:ℝ) ^ (-(n * ((d ν : ℝ) - 4) - 1)) := ParamRays.dp_re _ _
  have hω0 : 0 < ω.re := by rw [hωre]; positivity
  have hzeq : (W ν).yz (d ν) (-4) = dp ((W ν).ga (d ν)) (n * ((d ν : ℝ) - 4) - 1) := by rw [Sb.yz]; congr 1
  have hgb := gam_bounds (n := (X ν).n) Deg.hd (X ν).Y.n_pos (W ν).AB (W ν).width (W ν).q2 (show 1 ≤ d ν by omega) (H.dq ν)
  have hgb0 : 0 ≤ (W ν).ga (d ν) - (W ν).th0 := hgb.1.le
  have hdif : ‖(W ν).yz (d ν) (-4) - ω‖ ≤ 2 * π * (Deg.d:ℝ) ^ (-(n * ((d ν : ℝ) - 1))) := by
    rw [hzeq, hω, dp, dp, show ((((Deg.d : ℝ) ^ (-(n * ((d ν : ℝ) - 4) - 1)) : ℝ) : ℂ) + 2 * π * I * ((W ν).ga (d ν) : ℝ))
      - ((((Deg.d : ℝ) ^ (-(n * ((d ν : ℝ) - 4) - 1)) : ℝ) : ℂ) + 2 * π * I * ((W ν).th0 : ℝ))
      = ((2 * π * ((W ν).ga (d ν) - (W ν).th0) : ℝ) : ℂ) * I by push_cast; ring, norm_mul, norm_I, mul_one, norm_real,
      Real.norm_of_nonneg (mul_nonneg (by positivity) hgb0)]
    refine mul_le_mul_of_nonneg_left (hgb.2.1.le.trans ?_) (by positivity)
    rw [Real.rpow_neg hd0.le, ← Real.rpow_natCast, one_div, hn]
    refine le_of_eq ?_
    congr 2; push_cast [Nat.cast_sub (show 1 ≤ d ν by omega)]; ring
  have hrat : ‖(W ν).yz (d ν) (-4) - ω‖ / ω.re ≤ π * (Deg.d:ℝ) ^ (-(3 * n)) := by
    rw [div_le_iff₀ hω0]
    refine hdif.trans ?_
    rw [hωre, mul_assoc π, ← Real.rpow_add hd0, show -(3 * n) + -(n * ((d ν : ℝ) - 4) - 1) = -(n * ((d ν : ℝ) - 1)) + 1 by ring,
      Real.rpow_add hd0, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hd2 (show 0≤π*(Deg.d:ℝ)^(-(n*((d ν:ℝ)-1))) by positivity)]
  set Pt := (X ν).Y.w (1 - (X ν).Y.h) (sJ (J ν)) with hPt
  have hcs : (X ν).Y.c (sJ (J ν)) = (X ν).Y.ψ (exp v) := by
    rw [(X ν).Y.c_eq _ a2.2, (Cyc.one_add_exp_sJ hJ0).1, hv3]
  have hGP : (X ν).G v Pt = 0 := by
    have h1 := Cyc.w_bdd (Z := (X ν).Y.toCyc) a2.2 (1 - (X ν).Y.h)
    rw [hcs] at h1
    exact (((X ν).bot _ hv1).lim Pt).eq_zero h1
  have h8 : (Deg.d : ℝ) ^ (-(3 * n)) ≤ 1 / 16 := by
    calc (Deg.d : ℝ) ^ (-(3 * n)) ≤ (2:ℝ)^(-(3*n)) :=Real.rpow_le_rpow_of_nonpos (by norm_num) hd2 (by linarith)
      _ ≤ 2^(-(4:ℝ)):=Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = _:=by rw [Real.rpow_neg two_pos.le];norm_num
  have hkb := SibP.RayDist.koebe_pt T (ω := ω) (ζ := (W ν).yz (d ν) (-4)) (P := Pt) hω0 (by
      rw [hωre]
      calc (Deg.d : ℝ) ^ (-(n * ((d ν : ℝ) - 4) - 1)) ≤ (Deg.d:ℝ)^0:=Real.rpow_le_rpow_of_exponent_le hd0le (by nlinarith)
        _ ≤ 2:=by rw [Real.rpow_zero];norm_num) (by rw [hG0]; positivity) (by rw [hGP]; positivity) (by
      rw [div_le_iff₀ hω0] at hrat
      refine hrat.trans ?_
      have : π * (Deg.d:ℝ) ^ (-(3 * n)) ≤ 1 / 4 := by nlinarith [Real.pi_lt_four]
      nlinarith)
  -- in the chart
  have hδ : (X ν).Y.δ (1 - (X ν).Y.h) (sJ (J ν)) ≠ 0 := Cyc.δ_ne a2.2 _
  have hw1 : (X ν).B v ω = (W ν).w1 v ((d ν : ℝ) - 4) := rfl
  have hch : ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) (-4) (Real.exp (-1 / J ν)))
      - (X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).w1 v ((d ν : ℝ) - 4))‖ ≤ ε / 2 := by
    rw [(W ν).y_eq a2.1, Cyc.chart, Cyc.chart, ← sub_div, sub_sub_sub_cancel_right, norm_div, div_le_iff₀ (norm_pos_iff.2 hδ), ← hw1]
    refine hkb.trans ?_
    have h9 : ‖(X ν).B v ω - Pt‖ ≤ A * ‖(X ν).Y.δ (1 - (X ν).Y.h) (sJ (J ν))‖ := by
      have h10 : ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).w1 v ((d ν : ℝ) - 4))‖ ≤ A := by
        have := norm_le_norm_add_norm_sub' ((X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).w1 v ((d ν : ℝ) - 4))) (mid σ)
        have := a1.trans (min_le_right _ _)
        linarith
      rwa [Cyc.chart, norm_div, div_le_iff₀ (norm_pos_iff.2 hδ)] at h10
    calc 32 * ‖(X ν).B v ω - Pt‖ * (‖(W ν).yz (d ν) (-4) - ω‖ / ω.re)
        ≤ 32 * (A * ‖(X ν).Y.δ (1 - (X ν).Y.h) (sJ (J ν))‖) * (π * (Deg.d:ℝ) ^ (-(3 * n))) := by gcongr
      _ = 32 * A * (π * (Deg.d:ℝ) ^ (-(3 * n))) * ‖(X ν).Y.δ (1 - (X ν).Y.h) (sJ (J ν))‖ := by ring
      _ ≤ _ := by gcongr
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).w1 v ((d ν : ℝ) - 4))) _).trans ?_
  have := a1.trans (min_le_left _ _)
  linarith

end Lim
namespace Lim
variable {ι : Type*} {F : Filter ι} {𝓒 : Set (Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} {X : ι → Full C Λ} {hX : ∀ ν, (X ν).sat ∈ 𝓒}
    {W : ∀ ν, Sb (X ν) (D _ (hX ν))} {J : ι → ℝ} {d : ι → ℕ} {M : ι → ℝ} {σ : ℝ} (H : Lim F X hX W J d M σ)
include H

lemma good {a c b : ℝ} (hC : 0 < C) (hS : Schottky) (ha : 0 < a) (hac : a < c) (hcb : c ≤ b) :
    ∀ᶠ ν in F, Cyc.Good (X ν).Y.toCyc (sJ (J ν)) a c b :=
  H.ev_real (P := fun Z J => Cyc.Good Z (sJ J) a c b) (Cyc.good_real hC hS ha hac hcb)

omit H in
lemma same_edge (Z : Cyc C Λ) : Z.Same 1 (1 - Z.h) := ⟨-1, by rw [show (1 : ℤ) - Z.h - (1 + -1 * Z.h) = 0 by ring]; exact dvd_zero _⟩

/-- **Lemma 19.2, the level**: for every `η` the points `y_d(s)`, `-4 ≤ s ≤ M`, lie in `Δ̄_{e^{σ-η}}` and not in `Δ̄_{e^{σ+η}}` -/
lemma level [F.NeBot] (hC : 0 < C) (hS : Schottky) (hSeed : CenterSeed D) (hI : InjDisks 𝓒 D)
    (hE : Entry 𝓒) {η : ℝ} (hη : 0 < η) (hησ : 4 * η ≤ σ) : ∀ᶠ ν in F, ∀ s ∈ Icc (-4) (M ν),
      (W ν).y (d ν) s (Real.exp (-1 / J ν)) ∈ (X ν).Y.inside 1 (sJ (J ν)) (σ - η) ∧
      (W ν).y (d ν) s (Real.exp (-1 / J ν)) ∉ (X ν).Y.inside 1 (sJ (J ν)) (σ + η) := by
  have hσ := H.σ_pos
  obtain ⟨e, he, h1⟩ := H.near_mid hC hS (half_pos hη)
  filter_upwards [h1, H.start hC hS hE he, H.no_level hC hS hSeed hI (lam := σ - η) (δ := η / 20) (by positivity) (by linarith) (by linarith),
    H.upper hC hS hη, H.ev_small, H.good hC hS (a := σ / 4) (c := σ / 2) (b := 2 * σ) (by linarith) (by linarith) (by linarith)]
    with ν a1 a2 a3 a4 a5 G s hs
  refine ⟨?_, a4 s hs.2⟩
  obtain ⟨ω, h2, h3⟩ := a1 _ _ a2
  have h4 := abs_le.1 ((abs_im_le_norm _).trans h3)
  rw [sub_im, (im_mid σ).1] at h4
  have h5 : (W ν).y (d ν) (-4) (Real.exp (-1 / J ν)) ∈ (X ν).Y.inside 1 (sJ (J ν)) (σ - η) := by
    rw [← Cyc.inside_same (same_edge (X ν).Y.toCyc), ← h2]
    exact G.up_in _ ⟨by linarith, by linarith⟩ (by linarith) ⟨by linarith, by linarith⟩
  refine Cyc.Collars.conn_inside (S := (fun s : ℝ => (W ν).y (d ν) s (Real.exp (-1 / J ν))) '' Icc (-4) (M ν))
    (isPreconnected_Icc.image _ ((W ν).y_cont a5.1 (d ν)).continuousOn) ?_ ⟨-4, ⟨le_rfl, hs.1.trans hs.2⟩, rfl⟩ h5 ⟨s, hs, rfl⟩
  rw [Set.disjoint_left]
  rintro _ ⟨s', hs', rfl⟩ ⟨ω', h6, h7⟩
  exact a3 s' hs'.1 ω' (by rw [h6]; constructor <;> linarith) h7

/-- each `y_d(s)` is near the middle of some edge at `α_1` -/
lemma some_edge [F.NeBot] (hC : 0 < C) (hS : Schottky) (hSeed : CenterSeed D) (hI : InjDisks 𝓒 D)
    (hE : Entry 𝓒) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ν in F, ∀ s ∈ Icc (-4) (M ν), ∃ i : ℤ,
      ‖(X ν).Y.chart i (sJ (J ν)) ((W ν).y (d ν) s (Real.exp (-1 / J ν))) - mid σ‖ ≤ ε := by
  have hσ := H.σ_pos
  obtain ⟨e, he, h1⟩ := H.mid_near hC hS hε
  set η := min (e / 2) (σ / 4) with hη
  have hη0 : 0 < η := by positivity
  have e1 : η ≤ e / 2 := min_le_left _ _
  have e2 : η ≤ σ / 4 := min_le_right _ _
  filter_upwards [h1, H.level hC hS hSeed hI hE hη0 (by linarith), H.ev_real (Cyc.lemma_17_3 (C := C) (Λ := Λ) hC hS (a := σ / 2)
    (b := 2 * σ) (ε := e / 2) (by positivity) (by positivity)), H.good hC hS (a := σ / 4) (c := σ / 2) (b := 2 * σ) (by linarith) (by linarith)
    (by linarith)] with ν a1 a2 a3 G s hs
  obtain ⟨b1, b2⟩ := a2 s hs
  obtain ⟨lam, hl, ω, hω, h2⟩ := G.between 1 (l₁ := σ - η) (l₂ := σ + η) ⟨by linarith, by linarith⟩ (by linarith) (by linarith) b1 b2
  obtain ⟨m, ω₁, rfl, hre, him⟩ := Cyc.re_red ω
  rw [Cyc.par_shift] at h2
  have hlam : ω₁.im = lam := by rw [him, hω]
  have hmov : Cyc.Mov (X ν).Y.toCyc ((W ν).y (d ν) s) := by
    have := ((W ν).movseq (d ν) s).mov 0
    simp only [mul_zero, pow_zero, one_mul] at this; exact this
  have h3 := (a3 _ hmov _ ω₁.re hre ω₁.im ⟨by linarith [hl.1], by linarith [hl.2]⟩ (by rw [re_add_im]; exact h2)).1.1
  refine ⟨1 + m * (X ν).Y.h, ?_⟩
  rw [h2]
  refine a1 _ ω₁ ((norm_le_abs_re_add_abs_im _).trans ?_)
  rw [sub_re, sub_im, (im_mid σ).1, (im_mid σ).2]
  have : |ω₁.im - σ| ≤ e / 2 := by rw [abs_le]; constructor <;> linarith [hl.1, hl.2]
  linarith

/-- **Lemma 19.2, the position**: the edge is `(w_{1-h}, w_1)` for all `s`, by continuity -/
lemma edge [F.NeBot] (hC : 0 < C) (hS : Schottky) (hSeed : CenterSeed D) (hI : InjDisks 𝓒 D)
    (hE : Entry 𝓒) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ ν in F, ∀ s ∈ Icc (-4) (M ν),
      ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) s (Real.exp (-1 / J ν))) - mid σ‖ ≤ ε := by
  have hσ := H.σ_pos
  set e := min ε (1 / 64) with he
  have he0 : 0 < e := by positivity
  have e1 : e ≤ ε := min_le_left _ _
  have e2 : e ≤ 1 / 64 := min_le_right _ _
  obtain ⟨r, hr, h1⟩ := H.mid_near hC hS (show (0 : ℝ) < 1 / 64 by norm_num)
  filter_upwards [h1, H.some_edge hC hS hSeed hI hE he0, H.start hC hS hE he0, H.ev_small,
    H.ev_real (Cyc.prop_17_9_c (C := C) (Λ := Λ) hC hS (a := σ) (b := σ) hσ)] with ν a1 a2 a3 a4 a5 s hs
  set g : ℝ → ℝ := fun s => ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) s (Real.exp (-1 / J ν))) - mid σ‖ with hg
  have hgc : Continuous g := by
    have := (W ν).y_cont a4.1 (d ν)
    simp only [hg, Cyc.chart]
    fun_prop
  have key : ∀ s ∈ Icc (-4) (M ν), g s ≤ e ∨ 1 / 16 ≤ g s := fun s hs => by
    obtain ⟨i, hi⟩ := a2 s hs
    by_cases hd : ((X ν).Y.n : ℤ) ∣ (1 - (X ν).Y.h) - i
    · left; simp only [hg]; rwa [chart_congr hd]
    right
    by_contra! hlt
    have c1 := a1 i (π + σ * I) (by simpa using hr.le)
    have c2 := a1 (1 - (X ν).Y.h) (π + σ * I) (by simpa using hr.le)
    have b1 : ‖(X ν).Y.chart i (sJ (J ν)) ((W ν).y (d ν) s (Real.exp (-1 / J ν)))
        - (X ν).Y.chart i (sJ (J ν)) ((X ν).Y.par i (sJ (J ν)) (π + σ * I))‖ ≤ 1 / 8 := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (mid σ) _).trans ?_
      rw [norm_sub_rev (mid σ)]; linarith
    have b2 : ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) s (Real.exp (-1 / J ν)))
        - (X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((X ν).Y.par (1 - (X ν).Y.h) (sJ (J ν)) (π + σ * I))‖ ≤ 1 / 8 := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (mid σ) _).trans ?_
      rw [norm_sub_rev (mid σ)]; simp only [hg] at hlt; linarith
    exact (Set.disjoint_left.1 (a5 σ ⟨le_rfl, le_rfl⟩ σ ⟨le_rfl, le_rfl⟩ i _ hd) b1) b2
  rcases key s hs with h | h
  · exact h.trans e1
  exfalso
  have h0 : g (-4) ≤ 1 / 32 := a3.trans (by linarith)
  obtain ⟨s', hs', h2⟩ := intermediate_value_Icc hs.1 hgc.continuousOn (show (1 / 32 : ℝ) ∈ Icc (g (-4)) (g s) from ⟨h0, by linarith⟩)
  rcases key s' ⟨hs'.1, hs'.2.trans hs.2⟩ with h3 | h3 <;> linarith

/-- **[Jas26b, Lemma 19.2]**, in the limit setting `Lim`: `y_d(s)` has level `σ + o(1)`, and in the chart of the edge `(w_{1-h}, w_1)` it is
within `o(1)` of the point of depth `nd - 1` on the external ray of angle `ϑ₀`; both uniformly for `-4 ≤ s ≤ M`, `M = o(d)`. -/
theorem lemma_19_2 [F.NeBot] (hC : 0 < C) (hS : Schottky) (hSeed : CenterSeed D) (hI : InjDisks 𝓒 D)
    (hE : Entry 𝓒) {ε : ℝ} (hε : 0 < ε) (hεσ : 4 * ε ≤ σ) : ∀ᶠ ν in F, ∀ s ∈ Icc (-4) (M ν),
      ((W ν).y (d ν) s (Real.exp (-1 / J ν)) ∈ (X ν).Y.inside 1 (sJ (J ν)) (σ - ε) ∧
        (W ν).y (d ν) s (Real.exp (-1 / J ν)) ∉ (X ν).Y.inside 1 (sJ (J ν)) (σ + ε)) ∧
      ‖(X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) s (Real.exp (-1 / J ν)))
        - (X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).w1 ((-1 / J ν : ℝ) : ℂ) (d ν))‖ ≤ ε := by
  filter_upwards [H.level hC hS hSeed hI hE hε hεσ, H.edge hC hS hSeed hI hE (half_pos hε), H.ray_pos hC hS hE H.dJ (half_pos hε)]
    with ν a1 a2 a3 s hs
  refine ⟨a1 s hs, (norm_sub_le_norm_sub_add_norm_sub _ (mid σ) _).trans ?_⟩
  rw [norm_sub_rev (mid σ)]
  linarith [a2 s hs]

end Lim

end GeneralMultibrot.ActualSibling19
