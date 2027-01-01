/- General-degree adaptation of Kurik Sibling19 §§G–H, Apache-2.0; pinned source 1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.UnboundedSibling19Edge
public import GeneralMultibrot.UnboundedSiblingNearPoints
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling19
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.ParamRays (Full dp Par Wk dp_re Pw rhs sg)
open GeneralMultibrot.UnboundedNearRoot
open GeneralMultibrot.UnboundedNearRoot.Cyc (Disks InjDisks HasGreen sJ Entry)
open GeneralMultibrot.Visits (rad br uu ee nx)
open GeneralMultibrot.ActualSiblingFam (k_le_n)
open GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.UnboundedSiblingAnglesGeneral
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 3000000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false


/-- the limit in (19.5) -/
noncomputable def lim5 (a : ℂ) : ℂ := -(1 / 2) + a / (2 * π * I)

/-- the left side of (19.5) as a function of `a = dv` -/
noncomputable def Sb.g5 {X : Full C Λ} {D : Disks X.sat} (W : Sb X D) (d : ℕ) (s : ℝ) (a : ℂ) : ℂ :=
  (X.B (a / d) (W.yz d s) - uu X.Y d 1 (a / d)) / ee X.Y d 1 (a / d)

/-- **the left side of (19.5) is defined, holomorphic and omits `0` and `1`** on `|a| ≤ 1` -/
lemma omits (hC : 0 < C) (hS : Schottky) : ∃ k₀ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ (X : Full C Λ) (D : Disks X.sat) (W : Sb X D), k₀ ≤ X.k → ∀ d : ℕ, J₀ ≤ d →
    ∀ s : ℝ, s ≤ d - 1 → ∀ a : ℂ, ‖a‖ ≤ 1 → ‖a / d‖ < rad Λ ∧ X.G (a / d) 0 < (Deg.d : ℝ) ^ (-(X.n * (d + s) - 1)) ∧
      X.G (a / d) 0 < (Deg.d : ℝ) ^ (-(X.n * (3 * d) : ℝ)) ∧
      ee X.Y d 1 (a / d) ≠ 0 ∧ DifferentiableAt ℂ (W.g5 d s) a ∧ W.g5 d s a ≠ 0 ∧ W.g5 d s a ≠ 1 := by
  have hpi := Real.pi_gt_three
  have hd2:(2:ℝ)≤Deg.d:=by exact_mod_cast Deg.hd
  have hd0:0<(Deg.d:ℝ):=by linarith
  have hd0le:1≤(Deg.d:ℝ):=by linarith
  obtain ⟨k₁, J₁, h1, H1⟩ := ParamRays.Full.green_lt (C := C) (Λ := Λ) (ActualRealVisitLimit.actual_real_visit_law hC hS) hC hS (R₀ := 1) (M := 3) one_pos (by norm_num) (by linarith)
  obtain ⟨k₂, J₂, h2, H2⟩ := Visits.prop_16_5_a (C := C) (Λ := Λ) (ActualRealVisitLimit.actual_real_visit_law hC hS) hC hS (ε := 1) one_pos (by linarith) 1 one_pos
  refine ⟨max k₁ k₂, max J₁ J₂, h1.trans (le_max_left _ _), fun X D W hk d hd s hs a ha => ?_⟩
  simp only [max_le_iff] at hk hd
  have hd1 : 1 ≤ d := h1.trans hd.1
  have hdr : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hJv : (d : ℂ) * (a / d) = a := mul_div_cancel₀ _ hdc
  have hn2 : 2 ≤ X.n := X.Y.two_le.trans (k_le_n X.Y.toCyc)
  have hn : (2 : ℝ) ≤ X.n := by exact_mod_cast hn2
  obtain ⟨hv, hG⟩ := H1 X hk.1 d hd.1 (a / d) (by rwa [hJv])
  have hG3 := hG (3 * d) le_rfl
  obtain ⟨-, he, -⟩ := H2 X.Y hk.2 d hd.2 (a / d) (by rw [hJv]; linarith) 1 (by change 1 < X.n; omega)
  have hG1 : X.G (a / d) 0 < (Deg.d : ℝ) ^ (-(X.n * (d + s) - 1)) :=
    hG3.trans_le (Real.rpow_le_rpow_of_exponent_le hd0le (by nlinarith))
  have hre : (W.yz d s).re = (Deg.d : ℝ) ^ (-(X.n * (d + s) - 1)) := ParamRays.dp_re _ _
  have T := X.bot _ hv
  have hgy : X.G (a / d) (X.B (a / d) (W.yz d s)) = (Deg.d : ℝ) ^ (-(X.n * (d + s) - 1)) := by rw [T.green _ (by rwa [hre]), hre]
  have hne : ∀ i, i ≤ X.n → X.B (a / d) (W.yz d s) ≠ uu X.Y d i (a / d) := fun i hi h => by
    have h3 := T.G_iter 0 (d * X.n + i)
    change X.G (a / d) (uu X.Y d i (a / d)) = _ at h3
    rw [← h, hgy] at h3
    have h4 : (Deg.d : ℝ) ^ (d * X.n + i) * X.G (a / d) 0 < (Deg.d : ℝ) ^ (-(X.n * (d + s) - 1)) := by
      calc (Deg.d : ℝ) ^ (d * X.n + i) * X.G (a / d) 0 < (Deg.d : ℝ) ^ (d * X.n + i) * (Deg.d : ℝ) ^ (-(X.n * (3 * d) : ℝ)) := by gcongr
        _ = (Deg.d : ℝ) ^ ((d * X.n + i : ℝ) + -(X.n * (3 * d) : ℝ)) := by
          rw [Real.rpow_add hd0, ← Real.rpow_natCast]; push_cast; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hd0le (by
          have : (i : ℝ) ≤ X.n := by exact_mod_cast hi
          nlinarith)
    linarith
  have hB : DifferentiableAt ℂ (fun a : ℂ => X.B (a / d) (W.yz d s)) a := by
    have h5 : AnalyticAt ℂ (fun v => X.B v (W.yz d s)) (a / d) :=
      X.B_analyticAt hv (by rwa [hre])
    exact DifferentiableAt.comp (g := fun v => X.B v (W.yz d s)) (f := fun a : ℂ => a / d) a h5.differentiableAt (by fun_prop)
  have hu : ∀ i, DifferentiableAt ℂ (fun a : ℂ => uu X.Y d i (a / d)) a := fun i =>
    DifferentiableAt.comp (g := uu X.Y d i) (f := fun a : ℂ => a / d) a (Visits.uu_an X.Y d i hv).differentiableAt (by fun_prop)
  refine ⟨hv, hG1, hG3, he, (hB.sub (hu 1)).div ((hu _).sub (hu 1)) he, div_ne_zero (sub_ne_zero.2 (hne 1 (by omega))) he, fun h => ?_⟩
  rw [Sb.g5, div_eq_one_iff_eq he, ee, sub_left_inj] at h
  exact hne _ (Nat.mod_lt _ X.Y.n_pos).le h

namespace Lim
variable {ι : Type*} {F : Filter ι} {𝓒 : Set (Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} {X : ι → Full C Λ} {hX : ∀ ν, (X ν).sat ∈ 𝓒}
    {W : ∀ ν, Sb (X ν) (D _ (hX ν))} {J : ι → ℝ} {d : ι → ℕ} {M : ι → ℝ} {σ : ℝ} (H : Lim F X hX W J d M σ)
include H

/-- **(19.5) on the negative axis** -/
lemma line5 [F.NeBot] (hC : 0 < C) (hS : Schottky)  (hSeed : CenterSeed D) (hI : InjDisks 𝓒 D)
    (hE : Entry 𝓒) (hσ1 : σ < 1) (hJd : ∀ ν, J ν = d ν / σ) (hM : ∀ ν, -4 ≤ M ν) :
    Tendsto (fun ν => (W ν).g5 (d ν) (M ν) ((-σ : ℝ) : ℂ)) F (𝓝 (lim5 ((-σ : ℝ) : ℂ))) := by
  have hpi := Real.pi_gt_three
  have hσ := H.σ_pos
  set ξ : ℂ := Real.log σ + π * I with hξ
  have hd := tendsto_natCast_atTop_iff.1 H.d_top
  -- the visits
  have key : ∀ δ > 0, ∀ᶠ ν in F, ‖ee (X ν).Y (d ν) 1 ((-1 / J ν : ℝ) : ℂ) / (X ν).Y.δ 1 (sJ (J ν)) - 1‖ ≤ δ ∧
      ‖(uu (X ν).Y (d ν) 1 ((-1 / J ν : ℝ) : ℂ) - (X ν).Y.w 1 (sJ (J ν))) / (X ν).Y.δ 1 (sJ (J ν)) - Passage.X ξ‖ ≤ δ := fun δ hδ => by
    obtain ⟨k₀, J₀, h⟩ := Passage.e_div_d0 (Visits.passageHyp (C := C) (Λ := Λ) (ActualRealVisitLimit.actual_real_visit_law hC hS) hC hS) (Visits.ann_compact σ σ)
      (Visits.ann_cover hσ (by linarith)) one_pos le_rfl hδ
    filter_upwards [H.k_top.eventually_ge_atTop k₀, hd.eventually_ge_atTop (max J₀ 1), H.ev_small] with ν h1 h2 h3
    simp only [max_le_iff] at h2
    obtain ⟨hJ0, hv1, hv2, hv3⟩ := Sb.small h3.1
    have hn2 : 2 ≤ (X ν).Y.n := (X ν).Y.two_le.trans (k_le_n (X ν).Y.toCyc)
    have hd0 : (0 : ℝ) < d ν := by exact_mod_cast h2.2
    set s : ℂ := ((Real.log σ - Real.log (d ν) : ℝ) : ℂ) + π * I with hs
    have e0 : Real.exp (Real.log σ - Real.log (d ν)) = 1 / J ν := by
      rw [Real.exp_sub, Real.exp_log hσ, Real.exp_log hd0, hJd ν, one_div_div]
    have e1 : exp s = ((-1 / J ν : ℝ) : ℂ) := by
      rw [hs, exp_add, exp_pi_mul_I, ← ofReal_exp, e0]; push_cast; ring
    have e2 : br s = sJ (J ν) := by
      rw [hs, Visits.br_real (by
        rw [← Real.exp_lt_exp, Real.exp_log (by positivity), e0]
        have : 1 / J ν < rad Λ := by
          have := h3.1; rw [div_lt_iff₀ Visits.rad_pos] at this; rw [div_lt_iff₀ hJ0]; linarith
        have := this.trans_le (min_le_left _ _); linarith), e0, sJ, neg_div]
    have e3 : s + Real.log (d ν) = ξ := by rw [hs, hξ]; push_cast; ring
    have e4 : ξ ∈ Visits.ann σ σ := by
      refine ⟨?_, ?_⟩ <;> simp [hξ]
      linarith
    have h5 := h ⟨(X ν).Y, 1, by omega⟩ h1 (d ν) h2.1 s (by rw [e3]; exact e4) (d ν) (by linarith) le_rfl
    rw [Visits.comp_e, Visits.comp_u, e1, e3, Visits.comp_d0, e2] at h5
    refine ⟨by have h7 := h5.1; simp only [Nat.cast_one] at h7; exact h7, ?_⟩
    have h6 : (Visits.comp ⟨(X ν).Y, 1, by omega⟩).w0 s = (X ν).Y.w 1 (sJ (J ν)) := by
      show (X ν).Y.w ((1 : ℕ) : ℤ) (br s) = _
      rw [e2]; norm_num
    rw [h6] at h5
    simpa using h5.2
  have tE : Tendsto (fun ν => ee (X ν).Y (d ν) 1 ((-1 / J ν : ℝ) : ℂ) / (X ν).Y.δ 1 (sJ (J ν))) F (𝓝 1) :=
    Metric.tendsto_nhds.2 fun ε hε => (key (ε / 2) (half_pos hε)).mono fun ν h => by rw [dist_eq_norm]; linarith [h.1]
  have tV : Tendsto (fun ν => (uu (X ν).Y (d ν) 1 ((-1 / J ν : ℝ) : ℂ) - (X ν).Y.w 1 (sJ (J ν))) / (X ν).Y.δ 1 (sJ (J ν))) F
      (𝓝 (Passage.X ξ)) :=
    Metric.tendsto_nhds.2 fun ε hε => (key (ε / 2) (half_pos hε)).mono fun ν h => by rw [dist_eq_norm]; linarith [h.2]
  have tY : Tendsto (fun ν => (X ν).Y.chart (1 - (X ν).Y.h) (sJ (J ν)) ((W ν).y (d ν) (M ν) (Real.exp (-1 / J ν)))) F (𝓝 (mid σ)) :=
    Metric.tendsto_nhds.2 fun ε hε => (H.edge hC hS hSeed hI hE (half_pos hε)).mono fun ν h => by
      rw [dist_eq_norm]; linarith [h (M ν) ⟨hM ν, le_rfl⟩]
  have tR : Tendsto (fun ν => (X ν).Y.δ 1 (sJ (J ν)) / (X ν).Y.δ (1 - (X ν).Y.h) (sJ (J ν))) F (𝓝 1) := by
    have h2 : Tendsto (fun ν => (sJ (J ν)).re) F atBot := by
      refine tendsto_atBot.2 fun r => ?_
      have h4 : ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ Z : Cyc C Λ, N ≤ Z.k → ∀ J, J₀ ≤ J → (sJ J).re ≤ r := by
        obtain ⟨N, J₀, h1, h⟩ := Cyc.real_cutoff (Cyc.lim_s (C := C) (Λ := Λ) r)
        exact ⟨N, J₀, h1, fun Z hk J hJ => (h Z hk J hJ 0).le⟩
      exact H.ev_real (P := fun _ J => (sJ J).re ≤ r) h4
    have h5 := (Cyc.ratio_tendsto (C := C) (Λ := Λ) hC hS).comp (Visits.tendsto_lim (Z := fun ν => (X ν).Y.toCyc)
      (s := fun ν => sJ (J ν)) (fun ν => 1 - ((X ν).Y.h : ℤ)) H.k_top h2)
    refine h5.congr fun ν => ?_
    simp only [Function.comp_apply, sub_add_cancel]
  have hfin := (((tY.sub_const 1).div tR one_ne_zero).sub tV).div tE one_ne_zero
  have hval : ((mid σ - 1) / 1 - Passage.X ξ) / 1 = lim5 ((-σ : ℝ) : ℂ) := by
    have h1 := ParamRays.Pw_line true (σ := 1) (x := Real.log σ) one_pos (by rw [Real.exp_log hσ]; linarith)
    have h2 := ParamRays.Pw_sub_X true 1 ξ
    rw [one_mul, Real.exp_log hσ] at h1
    rw [show exp ξ = ((-σ : ℝ) : ℂ) by rw [hξ, exp_add, exp_pi_mul_I, ← ofReal_exp, Real.exp_log hσ]; push_cast; ring] at h2
    have h3 : ‖((-σ : ℝ) : ℂ)‖ < 2 * π := by rw [norm_real, norm_neg, Real.norm_of_nonneg hσ.le]; linarith
    have h4 : rhs true 1 ((-σ : ℝ) : ℂ) = lim5 ((-σ : ℝ) : ℂ) := by
      rw [rhs, Real.log_one, ParamRays.ell_neg h3, lim5, sg]
      have := I_ne_zero
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      rw [ofReal_one, neg_one_mul, ite_eq_left rfl]; push_cast; field_simp; ring
    rw [← h4, ← h2, hξ, h1, mid, sg, ite_eq_left rfl]; ring
  rw [hval] at hfin
  refine hfin.congr' ?_
  filter_upwards [H.ev_small, hd.eventually_ge_atTop 1] with ν a1 a2
  obtain ⟨hJ0, hv1, hv2, hv3⟩ := Sb.small a1.1
  have hδ1 := Cyc.δ_ne (Z := (X ν).Y.toCyc) a1.2 1
  have hδh := Cyc.δ_ne (Z := (X ν).Y.toCyc) a1.2 (1 - (X ν).Y.h)
  have hdc : (d ν : ℝ) ≠ 0 := by have : 0 < d ν := a2; positivity
  have e1 : ((-σ : ℝ) : ℂ) / (d ν : ℂ) = ((-1 / J ν : ℝ) : ℂ) := by rw [hJd ν, ← ofReal_natCast, ← ofReal_div]; congr 1; field_simp
  have e2 : (X ν).Y.w 1 (sJ (J ν)) = (X ν).Y.w (1 - (X ν).Y.h) (sJ (J ν)) + (X ν).Y.δ (1 - (X ν).Y.h) (sJ (J ν)) := by
    rw [Cyc.δ, sub_add_cancel]; ring
  simp only [Pi.div_apply]
  rw [Sb.g5, e1, ← (W ν).y_eq a1.1, Cyc.chart, e2]
  by_cases he : ee (X ν).Y (d ν) 1 ((-1 / J ν : ℝ) : ℂ) = 0
  · rw [he, zero_div, div_zero, div_zero]
  field_simp; ring

end Lim
lemma lim5_diff : Differentiable ℂ lim5 := by unfold lim5; fun_prop

/-- **Lemma 19.3 along sequences** -/
lemma lim_19_3 {𝓒 : Set (Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (hC : 0 < C) (hS : Schottky) 
    (hSeed : CenterSeed D) (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) (U : Ultrafilter ℕ) {X : ℕ → Full C Λ}
    {hX : ∀ ν, (X ν).sat ∈ 𝓒} {W : ∀ ν, Sb (X ν) (D _ (hX ν))} {d : ℕ → ℕ} {s : ℕ → ℝ} (hk : Tendsto (fun ν => (X ν).k) U atTop)
    (hdU : Tendsto (fun ν => (d ν : ℝ) / (X ν).U) U atTop) (hs : Tendsto (fun ν => s ν / d ν) U (𝓝 0)) (hs4 : ∀ ν, -4 ≤ s ν)
    (hdq : ∀ ν, d ν ≤ (W ν).q) {a : ℕ → ℂ} {a₀ : ℂ} (ha₀ : ‖a₀‖ < 1) (ha : Tendsto a U (𝓝 a₀)) :
    Tendsto (fun ν => (W ν).g5 (d ν) (s ν) (a ν)) U (𝓝 (lim5 a₀)) := by
  have hdr : Tendsto (fun ν => (d ν : ℝ)) U atTop :=
    tendsto_atTop_mono (fun ν => div_le_self (Nat.cast_nonneg _) (X ν).one_le) hdU
  have hd := tendsto_natCast_atTop_iff.1 hdr
  have hline : ∀ σ : ℝ, 0 < σ → σ < 1 → Tendsto (fun ν => (W ν).g5 (d ν) (s ν) ((-σ : ℝ) : ℂ)) U (𝓝 (lim5 ((-σ : ℝ) : ℂ))) := fun σ h0 h1 => by
    have H : Lim (U : Filter ℕ) X hX W (fun ν => (d ν : ℝ) / σ) d s σ := {
      σ_pos := h0
      k_top := hk
      J_top := hdr.atTop_div_const h0
      dU := hdU
      dJ := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hdr.eventually_gt_atTop 0] with ν h2
        field_simp
      Md := hs
      dq := hdq }
    exact H.line5 hC hS hSeed hI hE h1 (fun _ => rfl) hs4
  obtain ⟨k₀, J₀, hJ₀, hom⟩ := omits (C := C) (Λ := Λ) hC hS
  have hgood : ∀ᶠ ν in U, ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ ((W ν).g5 (d ν) (s ν)) z ∧ (W ν).g5 (d ν) (s ν) z ≠ 0 ∧
      (W ν).g5 (d ν) (s ν) z ≠ 1 := by
    filter_upwards [hk.eventually_ge_atTop k₀, hd.eventually_ge_atTop J₀, hs.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
      hdr.eventually_ge_atTop 2] with ν h1 h2 h3 h4 z hz
    rw [div_lt_iff₀ (by linarith)] at h3
    obtain ⟨-, -, -, -, h5⟩ := hom (X ν) _ (W ν) h1 (d ν) h2 (s ν) (by linarith) z (by rw [mem_ball_zero_iff] at hz; exact hz.le)
    exact h5
  set c : ℂ := ((-(1 / 2) : ℝ) : ℂ) with hc
  have hcn : ‖c‖ = 1 / 2 := by rw [hc, norm_real]; norm_num
  have hcm : c ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hcn]; norm_num
  have hb : ∀ z ∈ ball (0 : ℂ) 1, ∃ r > 0, ball z r ⊆ ball 0 1 ∧ ∃ S : ℝ, ∀ᶠ ν in U, ∀ y ∈ ball z r, ‖(W ν).g5 (d ν) (s ν) y‖ ≤ S := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    set m := max ‖z‖ (1 / 2) with hm
    have hm1 : m < 1 := max_lt hz (by norm_num)
    set r := (1 - m) / 3 with hr
    have hr0 : 0 < r := by simp only [hr]; linarith
    have hzm : ‖z‖ ≤ m := le_max_left _ _
    have hyc : ∀ y ∈ ball z r, ‖y‖ < m + r := fun y hy => by
      rw [mem_ball_iff_norm] at hy
      have := norm_add_le (y - z) z
      rw [sub_add_cancel] at this; linarith
    have hmr : m + 3 * r = 1 := by simp only [hr]; ring
    obtain ⟨S, hS'⟩ := Cyc.along' hS (‖lim5 c‖ + 1) r 2 hr0
    refine ⟨r, hr0, fun y hy => by rw [mem_ball_zero_iff]; linarith [hyc y hy], S, ?_⟩
    filter_upwards [hgood, Visits.ev_le (hline (1 / 2) (by norm_num) (by norm_num))] with ν h2 h3 y hy
    refine hS' _ c y ((norm_sub_le _ _).trans (by rw [hcn]; linarith [hyc y hy])) (fun x hx => ?_) h3
    have h4 : ball x r ⊆ ball 0 1 := fun t ht => by
      have h5 : x ∈ closedBall (0 : ℂ) (m + r) := (convex_closedBall _ _).segment_subset
        (by rw [mem_closedBall_zero_iff, hcn]; linarith [le_max_right ‖z‖ (1 / 2)]) (by rw [mem_closedBall_zero_iff]; exact (hyc y hy).le) hx
      rw [mem_closedBall_zero_iff] at h5
      rw [mem_ball_iff_norm] at ht
      rw [mem_ball_zero_iff]
      have := norm_add_le (t - x) x
      rw [sub_add_cancel] at this; linarith
    exact ⟨fun t ht => (h2 t (h4 ht)).1.differentiableWithinAt, fun t ht => (h2 t (h4 ht)).2⟩
  obtain ⟨G, hGd, hG1, hG2, -⟩ := Visits.holo_limit' U (hgood.mono fun ν h z hz => (h z hz).1.differentiableWithinAt) hb
  have heq : EqOn G lim5 (ball 0 1) := by
    refine (hGd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq (lim5_diff.differentiableOn.analyticOnNhd isOpen_ball)
      (convex_ball 0 1).isPreconnected hcm ?_
    have h1 : Tendsto (fun x : ℝ => ((-x : ℝ) : ℂ)) (𝓝[≠] (1 / 2)) (𝓝[≠] c) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((by fun_prop : Continuous fun x : ℝ => ((-x : ℝ) : ℂ)).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx h
        exact hx (neg_injective (ofReal_injective h))
    refine h1.frequently (Eventually.frequently ?_)
    have h2 : ∀ᶠ x : ℝ in 𝓝[≠] (1 / 2), x ∈ Ioo (0 : ℝ) 1 := nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [h2] with x hx
    refine tendsto_nhds_unique (hG1 _ ?_) (hline x hx.1 hx.2)
    rw [mem_ball_zero_iff, norm_real, norm_neg, Real.norm_of_nonneg hx.1.le]; exact hx.2
  have hm0 : a₀ ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff]
  have := hG2 a a₀ hm0 ha
  rwa [heq hm0] at this

/-- **[Jas26b, Lemma 19.3]** with `ε = 1` (the paper: `ε ≤ π/7`), on `|a| ≤ r < 1`, `a = dv`. "Records `p → ∞`, `U = o(d)`, `s = o(d)`" are the
cutoffs `N ≤ k`, `K·U ≤ d`, `s ≤ κ d`, which depend on `r` and `δ` only. The point `y_d(s)` is defined: `G_c(0) < 2^{1-n(d+s)}`. -/
theorem lemma_19_3 {𝓒 : Set (Cyc.Sat C Λ)} {D : ∀ X ∈ 𝓒, Disks X} (hC : 0 < C) (hS : Schottky) 
    (hSeed : CenterSeed D) (hI : InjDisks 𝓒 D) (hE : Entry 𝓒) {r δ : ℝ} (hr : r < 1) (hδ : 0 < δ) :
    ∃ (N : ℕ) (K κ : ℝ), 1 ≤ K ∧ 0 < κ ∧ ∀ (X : Full C Λ) (hX : X.sat ∈ 𝓒) (W : Sb X (D _ hX)), N ≤ X.k → ∀ d : ℕ, K * X.U ≤ d → d ≤ W.q →
      ∀ s : ℝ, -4 ≤ s → s ≤ κ * d → ∀ v : ℂ, ‖(d : ℂ) * v‖ ≤ r → ‖v‖ < rad Λ ∧ X.G v 0 < (Deg.d : ℝ) ^ (-(X.n * (d + s) - 1)) ∧ ee X.Y d 1 v ≠ 0 ∧
        ‖(X.B v (W.yz d s) - uu X.Y d 1 v) / ee X.Y d 1 v - (-(1 / 2) + d * v / (2 * π * I))‖ ≤ δ := by
  obtain ⟨k₀, J₀, hJ₀, hom⟩ := omits (C := C) (Λ := Λ) hC hS
  by_contra hcon
  push Not at hcon
  have hpos : ∀ ν : ℕ, (0 : ℝ) < 1 / (ν + 2) := fun ν => by positivity
  choose X hX W hk d hd hdq s hs hs' v hv hbad using fun ν : ℕ => hcon (max ν k₀) (max (ν : ℝ) (max J₀ 4)) (1 / (ν + 2))
    (by have : (1 : ℝ) ≤ J₀ := by exact_mod_cast hJ₀
        exact this.trans ((le_max_left _ _).trans (le_max_right _ _))) (hpos ν)
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hUt : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hdge : ∀ ν : ℕ, max (ν : ℝ) (max J₀ 4) ≤ (d ν : ℝ) / (X ν).U := fun ν => by
    rw [le_div_iff₀ (by linarith [(X ν).one_le])]; exact hd ν
  have hdge' : ∀ ν : ℕ, max (ν : ℝ) (max J₀ 4) ≤ (d ν : ℝ) := fun ν => (hdge ν).trans (div_le_self (Nat.cast_nonneg _) (X ν).one_le)
  have hd4 : ∀ ν, (4 : ℝ) ≤ d ν := fun ν => ((le_max_right _ _).trans (le_max_right _ _)).trans (hdge' ν)
  have hdJ : ∀ ν, J₀ ≤ d ν := fun ν => by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans (hdge' ν)
  have hk' : Tendsto (fun ν => (X ν).k) U atTop := (tendsto_atTop_mono (fun ν => (le_max_left _ _).trans (hk ν)) tendsto_id).mono_left hUt
  have hdU : Tendsto (fun ν => (d ν : ℝ) / (X ν).U) U atTop :=
    (tendsto_atTop_mono (fun ν => (le_max_left _ _).trans (hdge ν)) tendsto_natCast_atTop_atTop).mono_left hUt
  have hsd : Tendsto (fun ν => s ν / d ν) U (𝓝 0) := by
    have h1 : Tendsto (fun ν => -4 / (d ν : ℝ)) U (𝓝 0) := Tendsto.const_div_atTop
      ((tendsto_atTop_mono (fun ν => (le_max_left _ _).trans (hdge' ν)) tendsto_natCast_atTop_atTop).mono_left hUt) _
    have h2 : Tendsto (fun ν : ℕ => 1 / ((ν : ℝ) + 2)) U (𝓝 0) :=
      (Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) _).mono_left hUt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun ν => ?_) fun ν => ?_
    · exact div_le_div_of_nonneg_right (hs ν) (Nat.cast_nonneg _)
    · exact (div_le_iff₀ (by linarith [hd4 ν])).2 (hs' ν)
  obtain ⟨a₀, ha₀, ha⟩ := Visits.exists_ulim U (x := fun ν => (d ν : ℂ) * v ν) (Eventually.of_forall hv)
  have hfin := lim_19_3 hC hS hSeed hI hE U (hX := hX) (W := W) hk' hdU hsd hs hdq (ha₀.trans_lt hr) ha
  have hl : Tendsto (fun ν => lim5 ((d ν : ℂ) * v ν)) U (𝓝 (lim5 a₀)) := (lim5_diff.continuous.tendsto _).comp ha
  have h0 := (hfin.sub hl).norm
  rw [sub_self, norm_zero] at h0
  obtain ⟨ν, h1⟩ := (h0.eventually_lt_const hδ).exists
  have hdc : (d ν : ℂ) ≠ 0 := by
    have : (d ν : ℝ) ≠ 0 := by linarith [hd4 ν]
    exact_mod_cast this
  have hdv : (d ν : ℂ) * v ν / d ν = v ν := by field_simp
  have hsν : s ν ≤ (d ν : ℝ) - 1 := by
    have h2 : 1 / ((ν : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)])
    have h3 : 1 / ((ν : ℝ) + 2) * d ν ≤ 1 / 2 * d ν := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    linarith [hs' ν, hd4 ν]
  obtain ⟨b1, b2, -, b3, -⟩ := hom (X ν) _ (W ν) ((le_max_right _ _).trans (hk ν)) (d ν) (hdJ ν) (s ν) hsν _ ((hv ν).trans hr.le)
  rw [hdv] at b1 b2 b3
  have h4 := hbad ν b1 b2 b3
  rw [Sb.g5, hdv, lim5] at h1
  linarith


end GeneralMultibrot.ActualSibling19
