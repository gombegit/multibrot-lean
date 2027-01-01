/- Degree-d adaptation of Kaarel Kurik, Apache-2.0. Pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296; ParamRays.lean normalized depth limits with actual log-ray chart. -/
module
public import GeneralMultibrot.ParamRayModel

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace GeneralMultibrot.ParamRays
variable [Deg : CuspDegree]

open GeneralMultibrot.UnboundedNearRoot (Cyc X₀)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Vert Rays Entry HasGreen sJ)
open GeneralMultibrot.Visits (rad br uu)
open GeneralMultibrot.Passage (cover ell X hq PassageHyp)

namespace Full
variable {C Λ : ℝ}

lemma u_eq (X : Full C Λ) (j : ℕ) (v : ℂ) : X.u j v = (criticalIter Deg.d (X.Y.ψ (exp v)))^[j * X.n] 0 := by
  have := Visits.comp_u ⟨X.Y, 0, X.Y.n_pos⟩ j v
  rw [u, cp, this, uu]; rfl

lemma ix_edge (X : Full C Λ) (b : Bool) : X.sat.edge + X.ix b = if b then -(X.Y.h : ℤ) else 0 := by
  cases b
  · simp [ix]
  · simp only [ix, ite_true]; ring

lemma phyp (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) : PassageHyp (fun Z : Visits.Sat C Λ => cp Z) (rad Λ) := Visits.passageHyp_zero (hReal := hReal) hC hS

lemma u_an (X : Full C Λ) (j : ℕ) {v : ℂ} (hv : ‖v‖ < rad Λ) : AnalyticAt ℂ (X.u j) v := by
  have := Visits.uu_an X.Y j 0 hv
  refine this.congr (Eventually.of_forall fun v => ?_)
  rw [u_eq, uu]; rfl

lemma e_an (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) (X : Full C Λ) (j : ℕ) {v : ℂ} (hv : ‖v‖ < rad Λ) : AnalyticAt ℂ (X.e j) v :=
  Passage.e_an (phyp (hReal := hReal) hC hS) X.Y j v (by simpa using hv)

/-- the condition for the points of depth `ns` to exist -/
lemma w_an (X : Full C Λ) (b : Bool) {v : ℂ} {s : ℝ} (hv : ‖v‖ < rad Λ) (h : X.G v 0 < (Deg.d:ℝ)^ (-(X.n * s))) :
    AnalyticAt ℂ (fun v => X.w b v s) v :=
  X.B_analyticAt hv (by rw [dp_re];exact h)

lemma w_ne (X : Full C Λ) (b : Bool) {s₀ : ℂ} {s : ℝ} (hv : ‖exp s₀‖ < rad Λ) (h : X.G (exp s₀) 0 < (Deg.d:ℝ)^ (-(X.n * s))) (i : ℤ) :
    X.w b (exp s₀) s ≠ X.Y.w i (br s₀) := by
  refine (X.bot _ hv).ne_of_bdd (by rwa [dp_re]) ?_
  have := GeneralMultibrot.UnboundedNearRoot.Cyc.w_bdd (Z := X.Y.toCyc) (Visits.br_lt hv) i
  rwa [Visits.c_br _ hv] at this

/-- the directed coordinate at `w_0` of `w^±(s)`, on the covering: `v = e^ξ / J` -/
noncomputable def gW (X : Full C Λ) (b : Bool) (s : ℝ) (J : ℕ) (ξ : ℂ) : ℂ :=
  X.Y.chart 0 (br (ξ - Real.log J)) (X.w b (exp (ξ - Real.log J)) s)

lemma gW_spec (X : Full C Λ) (b : Bool) {s : ℝ} {J : ℕ} {ξ : ℂ} (hv : ‖exp (ξ - Real.log J)‖ < rad Λ)
    (h : X.G (exp (ξ - Real.log J)) 0 < (Deg.d:ℝ)^ (-(X.n * s))) :
    DifferentiableAt ℂ (X.gW b s J) ξ ∧ X.gW b s J ξ ≠ 0 ∧ X.gW b s J ξ ≠ 1 := by
  have hs := Visits.br_lt hv
  have hδ := Cyc.δ_ne (Z := X.Y.toCyc) hs 0
  have hd1 : DifferentiableAt ℂ (fun ξ : ℂ => ξ - Real.log J) ξ := by fun_prop
  have hb1 : DifferentiableAt ℂ br (ξ - Real.log J) :=
    Visits.br_diff ((hv.trans_le (min_le_left _ _)).trans Visits.one_lt_two_pi)
  have hb : DifferentiableAt ℂ (fun ξ : ℂ => br (ξ - Real.log J)) ξ := DifferentiableAt.comp (g := br) ξ hb1 hd1
  have hw : DifferentiableAt ℂ (fun ξ : ℂ => X.w b (exp (ξ - Real.log J)) s) ξ :=
    DifferentiableAt.comp (g := fun v => X.w b v s) (f := fun ξ : ℂ => exp (ξ - Real.log J)) ξ (X.w_an b hv h).differentiableAt hd1.cexp
  have h1 : DifferentiableAt ℂ (fun ξ : ℂ => X.Y.w 0 (br (ξ - Real.log J))) ξ :=
    DifferentiableAt.comp (g := X.Y.w 0) (f := fun ξ : ℂ => br (ξ - Real.log J)) ξ (X.Y.w_diff 0 _ hs) hb
  have h2 : DifferentiableAt ℂ (fun ξ : ℂ => X.Y.δ 0 (br (ξ - Real.log J))) ξ :=
    DifferentiableAt.comp (g := X.Y.δ 0) (f := fun ξ : ℂ => br (ξ - Real.log J)) ξ (Cyc.δ_diff (Z := X.Y.toCyc) hs 0) hb
  refine ⟨(hw.sub h1).div h2 hδ, div_ne_zero (sub_ne_zero.2 (X.w_ne b hv h 0)) hδ, fun h7 => ?_⟩
  rw [gW, GeneralMultibrot.UnboundedNearRoot.Cyc.chart, div_eq_one_iff_eq hδ] at h7
  simp only [Cyc.δ, sub_left_inj] at h7
  exact X.w_ne b hv h _ h7

lemma tendsto_J {U : Filter ℕ} {X : ℕ → Full C Λ} {J : ℕ → ℕ} (hJ : Tendsto (fun ν => (J ν : ℝ) / (X ν).U) U atTop) :
    Tendsto J U atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  refine tendsto_atTop_mono (fun ν => ?_) hJ
  exact div_le_self (Nat.cast_nonneg _) (X ν).one_le

/-- **The negative axis.** By Proposition 17.9(a), (d), in the chart at `w_0`. -/
lemma line_lim (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) {U : Filter ℕ} {X : ℕ → Full C Λ}
    {J : ℕ → ℕ} {σ : ℕ → ℝ} {σ₀ x : ℝ} (hX : ∀ ν, (X ν).sat ∈ 𝓒) (hk : Tendsto (fun ν => (X ν).k) U atTop)
    (hJ : Tendsto (fun ν => (J ν : ℝ) / (X ν).U) U atTop) (hσ : Tendsto σ U (𝓝 σ₀)) (hσ₀ : 0 < σ₀)
    (h : σ₀ * Real.exp x < 2 * π) (b : Bool) :
    Tendsto (fun ν => (X ν).gW b (σ ν * J ν) (J ν) (x + π * I)) U (𝓝 (Pw b σ₀ (x + π * I))) := by
  have hpi := Real.pi_pos
  have hJ' := tendsto_J hJ
  have hJr : Tendsto (fun ν => (J ν : ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hJ'
  set t₀ := σ₀ * Real.exp x with ht₀
  have ht0 : 0 < t₀ := by positivity
  set t : ℕ → ℝ := fun ν => σ ν * Real.exp x with ht
  have htl : Tendsto t U (𝓝 t₀) := hσ.mul_const _
  have hsb : Tendsto (fun ν => (br ((x : ℂ) + π * I - Real.log (J ν))).re) U atBot := by
    have h1 : ∀ r : ℝ, ∀ᶠ ν in U, (br ((x : ℂ) + π * I - Real.log (J ν))).re ≤ r := fun r => by
      have h2 : Tendsto (fun ν => Real.log (J ν)) U atTop := Real.tendsto_log_atTop.comp hJr
      filter_upwards [h2.eventually_ge_atTop x, h2.eventually_ge_atTop (x + Real.log 2 - r)] with ν h3 h4
      have h5 : ((x : ℂ) + π * I - Real.log (J ν)).re = x - Real.log (J ν) := by
        rw [sub_re, add_re, ofReal_re, ofReal_re]; simp
      have h6 := Visits.br_re (s := (x : ℂ) + π * I - Real.log (J ν)) (by
        rw [norm_exp, h5, Real.exp_le_one_iff]; linarith)
      rw [h5] at h6; linarith
    exact tendsto_atBot.2 h1
  -- the point in the chart of its edge
  have key : Tendsto (fun ν => (X ν).Y.chart ((X ν).sat.edge + (X ν).ix b) (br ((x : ℂ) + π * I - Real.log (J ν)))
      ((X ν).w b (exp ((x : ℂ) + π * I - Real.log (J ν))) (σ ν * J ν))) U (𝓝 (X₀ (π + t₀ * I))) := by
    have h0 : Tendsto (fun ν => X₀ (π + t ν * I)) U (𝓝 (X₀ (π + t₀ * I))) := by
      have h1 : ContinuousAt X₀ (π + t₀ * I) := (GeneralMultibrot.UnboundedNearRoot.hasDerivAt_X₀ (by simpa using ht0)).continuousAt
      refine h1.tendsto.comp (tendsto_const_nhds.add (Tendsto.mul_const _ ?_))
      exact (continuous_ofReal.tendsto _).comp htl
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨N, K, H⟩ := GeneralMultibrot.UnboundedNearRoot.Cyc.prop_17_9 hC hS hE (a := t₀ / 2) (b := 2 * t₀) (ε := ε / 4) (by positivity) (by positivity)
    obtain ⟨N₂, J₂, hJ₂, H2⟩ := GeneralMultibrot.UnboundedNearRoot.Cyc.real_cutoff (GeneralMultibrot.UnboundedNearRoot.Cyc.par_close (C := C) (Λ := Λ) hC hS (a := t₀ / 2) (b := 2 * t₀)
      (ε := ε / 4) (by positivity) (by positivity) 1)
    filter_upwards [hk.eventually_ge_atTop N, hk.eventually_ge_atTop N₂, hJ.eventually_ge_atTop (K * Real.exp x),
      hJr.eventually_ge_atTop (J₂ * Real.exp x), hJr.eventually_gt_atTop 0, htl.eventually (Icc_mem_nhds (by linarith : t₀ / 2 < t₀)
      (by linarith : t₀ < 2 * t₀)), Metric.tendsto_nhds.1 h0 (ε / 4) (by positivity),
      hJr.eventually_gt_atTop (Real.exp x / rad Λ), (Real.tendsto_log_atTop.comp hJr).eventually_ge_atTop x]
      with ν a1 a2 a3 a4 a5 a6 a7 a8 a9
    have hx := Real.exp_pos x
    set J' := (J ν : ℝ) / Real.exp x with hJ'd
    have hJ'0 : 0 < J' := by positivity
    have b1 : K * (X ν).sat.U ≤ J' := by
      rw [le_div_iff₀ (by linarith [(X ν).one_le])] at a3
      rw [hJ'd, le_div_iff₀ hx]; show K * (X ν).U * _ ≤ _; linarith
    have b2 : J₂ ≤ J' := by rwa [hJ'd, le_div_iff₀ hx]
    have e1 : (x : ℂ) + π * I - Real.log (J ν) = ((x - Real.log (J ν) : ℝ) : ℂ) + π * I := by push_cast; ring
    have e2 : Real.exp (x - Real.log (J ν)) = 1 / J' := by rw [Real.exp_sub, Real.exp_log a5, hJ'd, one_div_div]
    have e3 : exp ((x : ℂ) + π * I - Real.log (J ν)) = ((-1 / J' : ℝ) : ℂ) := by
      rw [e1, exp_add, exp_pi_mul_I, ← ofReal_exp, e2]; push_cast; ring
    have e4 : br ((x : ℂ) + π * I - Real.log (J ν)) = sJ J' := by
      rw [e1, Visits.br_real (by
        have : 0 < Real.log (2 * π) := Real.log_pos Visits.one_lt_two_pi
        simp only [Function.comp_apply] at a9; linarith), e2, sJ, neg_div]
    have hvr : ‖exp ((x : ℂ) + π * I - Real.log (J ν))‖ < rad Λ := by
      rw [e3, norm_real, Real.norm_eq_abs, neg_div, abs_neg, abs_of_pos (by positivity), hJ'd, one_div_div, div_lt_iff₀ a5]
      rwa [div_lt_iff₀ Visits.rad_pos, mul_comm] at a8
    have e5 : (X ν).sat.p J' (t ν) ((X ν).ix b) = (X ν).w b (exp ((x : ℂ) + π * I - Real.log (J ν))) (σ ν * J ν) := by
      have h1 := (X ν).pt_eq ((X ν).ix b) ((X ν).n * (σ ν * J ν)) _ hvr (by
        rw [e3, ofReal_re, neg_div]; have : 0 < 1 / J' := by positivity
        linarith)
      rw [w]
      unfold Full.B
      rw [← h1, GeneralMultibrot.UnboundedNearRoot.Cyc.Sat.p, e3, ← ofReal_exp]
      congr 1
      show ((X ν).n : ℝ) * t ν * J' = _
      rw [ht, hJ'd]; field_simp
    obtain ⟨-, -, c1⟩ := H _ (hX ν) a1 J' b1 (t ν) a6 ((X ν).ix b)
    have c2 := (H2 (X ν).Y.toCyc a2 J' b2 ((X ν).sat.edge + (X ν).ix b)).1 (π + t ν * I) (by
      simp only [add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]; rw [abs_of_pos (by linarith)]; push_cast; linarith)
      (by simpa using a6)
    rw [e5] at c1
    rw [e4]
    rw [dist_eq_norm] at a7 ⊢
    change ‖(X ν).Y.chart _ _ _ - (X ν).Y.chart _ _ ((X ν).Y.par _ _ _)‖ ≤ _ at c1
    simp only at c2
    calc _ = ‖((X ν).Y.chart ((X ν).sat.edge + (X ν).ix b) (sJ J') ((X ν).w b (exp ((x : ℂ) + π * I - Real.log (J ν))) (σ ν * J ν))
          - (X ν).Y.chart ((X ν).sat.edge + (X ν).ix b) (sJ J') ((X ν).Y.par ((X ν).sat.edge + (X ν).ix b) (sJ J') (π + t ν * I)))
          + ((X ν).Y.chart ((X ν).sat.edge + (X ν).ix b) (sJ J') ((X ν).Y.par ((X ν).sat.edge + (X ν).ix b) (sJ J') (π + t ν * I))
            - X₀ (π + t ν * I)) + (X₀ (π + t ν * I) - X₀ (π + t₀ * I))‖ := by congr 1; ring
      _ ≤ _ := norm_add₃_le
      _ < ε := by linarith
  rw [Pw_line b hσ₀ h, ← ht₀]
  cases b with
  | false =>
    simp only [ix_edge, sg, Bool.false_eq_true, ite_false, sub_self, add_zero] at key ⊢
    exact key
  | true =>
    simp only [ix_edge, sg, ite_true] at key ⊢
    have hr0 := Visits.tendsto_lim (𝓕 := U) (Z := fun ν => (X ν).Y.toCyc)
      (s := fun ν => br ((x : ℂ) + π * I - Real.log (J ν))) (fun ν => -((X ν).Y.h : ℤ)) hk hsb
    have hr1 := (Cyc.ratio_tendsto (C := C) (Λ := Λ) hC hS).comp hr0
    have hr : Tendsto (fun ν => (X ν).Y.δ (-(X ν).Y.h + (X ν).Y.h) (br ((x : ℂ) + π * I - Real.log (J ν))) /
        (X ν).Y.δ (-(X ν).Y.h) (br ((x : ℂ) + π * I - Real.log (J ν)))) U (𝓝 1) := hr1
    have h1 := (key.sub_const 1).div hr one_ne_zero
    have e0 : X₀ (π + t₀ * I) + (-(1 / 2) - 1 / 2) = (X₀ (π + t₀ * I) - 1) / 1 := by ring
    rw [e0]
    refine h1.congr' ?_
    filter_upwards [hsb.eventually_lt_atBot Λ] with ν hs
    have d1 := Cyc.δ_ne (Z := (X ν).Y.toCyc) hs (-(X ν).Y.h)
    have d2 := Cyc.δ_ne (Z := (X ν).Y.toCyc) hs 0
    have d3 : (X ν).Y.w 0 (br ((x : ℂ) + π * I - Real.log (J ν))) = (X ν).Y.w (-(X ν).Y.h) (br ((x : ℂ) + π * I - Real.log (J ν)))
        + (X ν).Y.δ (-(X ν).Y.h) (br ((x : ℂ) + π * I - Real.log (J ν))) := by
      rw [Cyc.δ, neg_add_cancel]; ring
    simp only [Pi.div_apply]
    rw [gW, GeneralMultibrot.UnboundedNearRoot.Cyc.chart, GeneralMultibrot.UnboundedNearRoot.Cyc.chart, d3, neg_add_cancel]
    field_simp
    ring

end Full
end GeneralMultibrot.ParamRays

open Set Filter Topology Metric Complex
open scoped Real

namespace GeneralMultibrot.ParamRays
variable [Deg : CuspDegree]

open GeneralMultibrot.UnboundedNearRoot (Cyc X₀)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Vert Rays Entry HasGreen sJ)
open GeneralMultibrot.Visits (rad br uu ann)
open GeneralMultibrot.Passage (cover ell X hq PassageHyp)

namespace Full
variable {C Λ : ℝ}

/-- the points of depth `ns`, `s ≤ M J`, exist for `|Jv| ≤ R₀`, if `R₀ M < 2π`: by Lemma 16.4 -/
lemma green_lt (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {R₀ M : ℝ} (hR : 0 < R₀) (hM : 1 ≤ M) (h : R₀ * M < 2 * π) :
    ∃ k₀ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ X : Full C Λ, k₀ ≤ X.k → ∀ J : ℕ, J₀ ≤ J → ∀ v : ℂ, ‖J * v‖ ≤ R₀ →
      ‖v‖ < rad Λ ∧ ∀ s : ℝ, s ≤ M * J → X.G v 0 < (Deg.d:ℝ)^ (-(X.n * s)) := by
  have hpi := Real.pi_pos
  set δ := (2 * π / R₀ - M) / 3 with hδ
  have hδ0 : 0 < δ := by
    have : M < 2 * π / R₀ := by rw [lt_div_iff₀ hR]; linarith
    simp only [hδ]; linarith
  have hMδ : (M + 3 * δ) * R₀ = 2 * π := by simp only [hδ]; field_simp; ring
  obtain ⟨k₀, J₀, Cε, H⟩ := Visits.lemma_16_4 (hReal := hReal) (C := C) (Λ := Λ) hC hS (ε := δ * R₀) (by positivity) (by
    have : 0 < M * R₀ := by positivity
    nlinarith [mul_pos hδ0 hR])
  obtain ⟨J₁, hJ₁, h1⟩ := Visits.small_v (Visits.rad_pos (Λ := Λ))
  obtain ⟨J₂, hJ₂⟩ := exists_nat_gt (max (1 / δ) (Real.logb (Deg.d:ℝ) (|Cε| + 1) / δ))
  refine ⟨k₀, max J₀ (max J₁ J₂), hJ₁.trans ((le_max_left _ _).trans (le_max_right _ _)), fun X hk J hJ v hv => ?_⟩
  simp only [max_le_iff] at hJ
  have hR2 : R₀ ≤ 2 * π := by nlinarith
  have hvr := h1 J hJ.2.1 v (hv.trans hR2)
  refine ⟨hvr, fun s hs => ?_⟩
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ₁.trans hJ.2.1
  have c0 : (J₂ : ℝ) ≤ J := by exact_mod_cast hJ.2.2
  have c1 := (le_max_left _ _).trans_lt (hJ₂.trans_le c0)
  have c2 := (le_max_right _ _).trans_lt (hJ₂.trans_le c0)
  rw [div_lt_iff₀ hδ0] at c1 c2
  set N := ⌈J * (M + δ)⌉₊ with hN
  have hN1 : J * (M + δ) ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < J * (M + δ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNJ : J₀ ≤ N := by
    have : (J : ℝ) ≤ N := by nlinarith
    exact hJ.1.trans (by exact_mod_cast this)
  have h2 := (H X.Y hk N hNJ v (by
    rw [norm_mul, norm_natCast] at hv ⊢
    have h3 : (N : ℝ) * ‖v‖ ≤ (J * (M + 2 * δ)) * ‖v‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _); nlinarith
    have h4 : (J * (M + 2 * δ)) * ‖v‖ ≤ (M + 2 * δ) * R₀ := by
      rw [show (J * (M + 2 * δ)) * ‖v‖ = (M + 2 * δ) * (J * ‖v‖) by ring]
      exact mul_le_mul_of_nonneg_left hv (by positivity)
    linarith)).2 _ ((X.bot v hvr).lim 0)
  refine h2.trans_lt ?_
  have hn : (1 : ℝ) ≤ X.n := by exact_mod_cast X.Y.n_pos
  have h5 : Cε < (Deg.d:ℝ)^ ((N * X.n : ℝ) - X.n * s) := by
    have h6 : Real.logb (Deg.d:ℝ) (|Cε| + 1) < (N * X.n : ℝ) - X.n * s := by
      have h7 : J * δ ≤ N - s := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ X.n - 1) (by nlinarith : (0 : ℝ) ≤ N - s)]
    rw [Real.logb_lt_iff_lt_rpow (by exact_mod_cast (show 1<Deg.d by have:=Deg.hd;omega)) (by positivity)] at h6
    linarith [le_abs_self Cε]
  have h8 : (0 : ℝ) < (Deg.d:ℝ)^(-(N * X.n : ℝ)) := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)) _
  calc _ < (Deg.d:ℝ)^ ((N * X.n : ℝ) - X.n * s) * (Deg.d:ℝ)^(-(N * X.n : ℝ)) := mul_lt_mul_of_pos_right h5 h8
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega))]; congr 1; ring

lemma Pw_diff (b : Bool) {σ : ℝ} {ξ : ℂ} (hσ : 0 < σ) (h : σ * ‖exp ξ‖ < 2 * π) : DifferentiableAt ℂ (Pw b σ) ξ := by
  have e2 : DifferentiableAt ℂ ell (-σ * exp ξ) :=
    Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds (by simpa only [mem_ball_zero_iff, norm_neg_mul hσ] using h))
  have e3 : DifferentiableAt ℂ (fun ξ => ell (-σ * exp ξ)) ξ :=
    DifferentiableAt.comp (g := ell) (f := fun ξ : ℂ => -(σ : ℂ) * exp ξ) ξ e2 (by fun_prop)
  unfold Pw
  exact (((e3.const_add _).add (by fun_prop)).const_mul _).const_sub _

/-- **Complex `a`**: the directed coordinates of `w^±(s)` converge on the covering, along an ultrafilter. Schottky's theorem and the
identity theorem on one large disk centered on the line `Im ξ = π` replace Montel's theorem on the slit disk. -/
lemma cover_lim (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) (U : Ultrafilter ℕ) {X : ℕ → Full C Λ}
    {J : ℕ → ℕ} {σ : ℕ → ℝ} {σ₀ : ℝ} (hX : ∀ ν, (X ν).sat ∈ 𝓒) (hk : Tendsto (fun ν => (X ν).k) U atTop)
    (hJ : Tendsto (fun ν => (J ν : ℝ) / (X ν).U) U atTop) (hσ : Tendsto σ U (𝓝 σ₀)) (hσ₀ : 0 < σ₀) (b : Bool)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hRσ : R₀ * max 1 σ₀ < 2 * π) {ξ : ℕ → ℂ} {ξ₀ : ℂ} (hξ : Tendsto ξ U (𝓝 ξ₀)) (hξ₀ : ξ₀.re < Real.log R₀) :
    Tendsto (fun ν => (X ν).gW b (σ ν * J ν) (J ν) (ξ ν)) U (𝓝 (Pw b σ₀ ξ₀)) := by
  have hpi := Real.pi_pos
  have hJ' := tendsto_J hJ
  -- the disk
  set η := Real.log R₀ - ξ₀.re with hη
  have hη0 : 0 < η := by simp only [hη]; linarith
  set ρ := ((ξ₀.im - π) ^ 2 + η ^ 2) / η with hρ
  have hρ0 : 0 < ρ := by positivity
  set c : ℂ := ((Real.log R₀ - ρ : ℝ) : ℂ) + π * I with hc
  have hcre : c.re = Real.log R₀ - ρ := by rw [hc, add_re, ofReal_re]; simp
  have hcim : c.im = π := by rw [hc, add_im, ofReal_im]; simp
  have hmem : ξ₀ ∈ ball c ρ := by
    rw [mem_ball_iff_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hρ0.le ?_
    rw [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, hcre, hcim]
    have h1 : ρ * η = (ξ₀.im - π) ^ 2 + η ^ 2 := by simp only [hρ]; field_simp
    have h2 : ξ₀.re - (Real.log R₀ - ρ) = ρ - η := by simp only [hη]; ring
    rw [h2]
    have h3 := sq_nonneg (ξ₀.im - π)
    nlinarith [mul_pos hη0 hη0]
  have hre : ∀ z ∈ ball c ρ, z.re < Real.log R₀ := fun z hz => by
    rw [mem_ball_iff_norm] at hz
    have := (Complex.re_le_norm (z - c)).trans_lt hz
    rw [sub_re, hcre] at this; linarith
  have hexp : ∀ z ∈ ball c ρ, ‖exp z‖ < R₀ := fun z hz => by
    rw [norm_exp, ← Real.exp_log hR₀]; exact Real.exp_lt_exp.2 (hre z hz)
  -- a bound `M` for `σ`
  obtain ⟨M, hM1, hM2⟩ : ∃ M, max 1 σ₀ < M ∧ R₀ * M < 2 * π := by
    have h1 : max 1 σ₀ < 2 * π / R₀ := by rw [lt_div_iff₀ hR₀]; linarith
    obtain ⟨M, h2, h3⟩ := exists_between h1
    exact ⟨M, h2, by rw [lt_div_iff₀ hR₀] at h3; linarith⟩
  have hσM := hσ.eventually_lt_const ((le_max_right _ _).trans_lt hM1)
  obtain ⟨k₀, J₀, hJ₀, hG⟩ := green_lt (hReal := hReal) (C := C) (Λ := Λ) hC hS hR₀ ((le_max_left _ _).trans hM1.le) hM2
  have hgood : ∀ᶠ ν in U, ∀ z ∈ ball c ρ, DifferentiableAt ℂ ((X ν).gW b (σ ν * J ν) (J ν)) z ∧
      (X ν).gW b (σ ν * J ν) (J ν) z ≠ 0 ∧ (X ν).gW b (σ ν * J ν) (J ν) z ≠ 1 := by
    filter_upwards [hk.eventually_ge_atTop k₀, hJ'.eventually_ge_atTop J₀, hσM] with ν h1 h2 h3 z hz
    have hJ1 : 0 < J ν := hJ₀.trans h2
    have hJ0 : (J ν : ℂ) ≠ 0 := by exact_mod_cast hJ1.ne'
    obtain ⟨h4, h5⟩ := hG (X ν) h1 (J ν) h2 (exp (z - Real.log (J ν))) (by
      rw [Visits.exp_sub_log hJ1, mul_div_cancel₀ _ hJ0]; exact (hexp z hz).le)
    exact (X ν).gW_spec b h4 (h5 _ (mul_le_mul_of_nonneg_right h3.le (Nat.cast_nonneg _)))
  have hline : ∀ x : ℝ, x < Real.log R₀ → Tendsto (fun ν => (X ν).gW b (σ ν * J ν) (J ν) (x + π * I)) U (𝓝 (Pw b σ₀ (x + π * I))) :=
    fun x hx => line_lim (hReal := hReal) hC hS hE hX hk hJ hσ hσ₀ (by
      have h1 : Real.exp x < R₀ := (Real.lt_log_iff_exp_lt hR₀).1 hx
      have h2 : σ₀ * Real.exp x < σ₀ * R₀ := by gcongr
      nlinarith [le_max_right 1 σ₀]) b
  -- local bounds
  have hb : ∀ z ∈ ball c ρ, ∃ r > 0, ball z r ⊆ ball c ρ ∧ ∃ S : ℝ, ∀ᶠ ν in U, ∀ y ∈ ball z r,
      ‖(X ν).gW b (σ ν * J ν) (J ν) y‖ ≤ S := by
    intro z hz
    rw [mem_ball_iff_norm] at hz
    set r := (ρ - ‖z - c‖) / 3 with hr
    have hr0 : 0 < r := by simp only [hr]; linarith
    have hz3 : ‖z - c‖ + 3 * r = ρ := by simp only [hr]; ring
    have hyc : ∀ y ∈ ball z r, ‖y - c‖ < ‖z - c‖ + r := fun y hy => by
      rw [mem_ball_iff_norm] at hy
      have := norm_add_le (y - z) (z - c)
      rw [sub_add_sub_cancel] at this; linarith
    obtain ⟨S, hS'⟩ := GeneralMultibrot.UnboundedNearRoot.Cyc.along' hS (‖Pw b σ₀ c‖ + 1) r ρ hr0
    refine ⟨r, hr0, fun y hy => by rw [mem_ball_iff_norm]; linarith [hyc y hy], S, ?_⟩
    have h1 := hline (Real.log R₀ - ρ) (by linarith)
    filter_upwards [hgood, Visits.ev_le h1] with ν h2 h3 y hy
    refine hS' _ c y (by linarith [hyc y hy]) (fun x hx => ?_) h3
    have h4 : ball x r ⊆ ball c ρ := fun t ht => by
      have h5 : x ∈ closedBall c (‖z - c‖ + r) := (convex_closedBall _ _).segment_subset
        (mem_closedBall_self (by positivity)) (by rw [mem_closedBall_iff_norm]; exact (hyc y hy).le) hx
      rw [mem_closedBall_iff_norm] at h5
      rw [mem_ball_iff_norm] at ht ⊢
      have := norm_add_le (t - x) (x - c)
      rw [sub_add_sub_cancel] at this; linarith
    exact ⟨fun t ht => (h2 t (h4 ht)).1.differentiableWithinAt, fun t ht => (h2 t (h4 ht)).2⟩
  obtain ⟨G, hGd, hG1, hG2, -⟩ := Visits.holo_limit' U (hgood.mono fun ν h z hz => (h z hz).1.differentiableWithinAt) hb
  -- the identity theorem
  have heq : EqOn G (Pw b σ₀) (ball c ρ) := by
    have hPd : DifferentiableOn ℂ (Pw b σ₀) (ball c ρ) := fun z hz => (Pw_diff b hσ₀ (by
      have h2 : σ₀ * ‖exp z‖ < σ₀ * R₀ := by have := hexp z hz; gcongr
      nlinarith [le_max_right 1 σ₀])).differentiableWithinAt
    have hc' : c ∈ ball c ρ := mem_ball_self hρ0
    refine (hGd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq (hPd.analyticOnNhd isOpen_ball)
      (convex_ball c ρ).isPreconnected hc' ?_
    have h1 : Tendsto (fun x : ℝ => (x : ℂ) + π * I) (𝓝[≠] (Real.log R₀ - ρ)) (𝓝[≠] c) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + π * I).tendsto _).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx h
        refine hx ?_
        have h2 := congrArg re h
        rw [hcre, add_re, ofReal_re] at h2
        simpa using h2
    refine h1.frequently (Eventually.frequently ?_)
    have h2 : ∀ᶠ x : ℝ in 𝓝[≠] (Real.log R₀ - ρ), (x : ℂ) + π * I ∈ ball c ρ :=
      (h1.mono_right nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds hc')
    filter_upwards [h2] with x hx
    refine tendsto_nhds_unique (hG1 _ hx) (hline x ?_)
    have := hre _ hx
    rw [add_re, ofReal_re] at this; simpa using this
  have := hG2 ξ ξ₀ hmem hξ
  rwa [heq hmem] at this

end Full
end GeneralMultibrot.ParamRays

open Set Filter Topology Metric Complex
open scoped Real

namespace GeneralMultibrot.ParamRays
variable [Deg : CuspDegree]

open GeneralMultibrot.UnboundedNearRoot (Cyc X₀)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Vert Rays Entry HasGreen sJ)
open GeneralMultibrot.Visits (rad br uu ann)
open GeneralMultibrot.Passage (cover ell hq PassageHyp)

namespace Full
variable {C Λ : ℝ}

/-- `rhs` along sequences -/
lemma rhs_lim {U : Filter ℕ} (b : Bool) {σ : ℕ → ℝ} {a : ℕ → ℂ} {σ₀ : ℝ} {a₀ : ℂ} (hσ : Tendsto σ U (𝓝 σ₀)) (ha : Tendsto a U (𝓝 a₀))
    (h : (σ₀, a₀) ∈ Dm) : Tendsto (fun ν => rhs b (σ ν) (a ν)) U (𝓝 (rhs b σ₀ a₀)) := by
  have h1 : Tendsto (fun t : ℝ × ℂ => rhs b t.1 t.2) (𝓝 (σ₀, a₀)) (𝓝 (rhs b σ₀ a₀)) := (rhs_cont b).continuousAt (isOpen_Dm.mem_nhds h)
  exact Tendsto.comp (g := fun t : ℝ × ℂ => rhs b t.1 t.2) (f := fun ν => (σ ν, a ν)) h1 (hσ.prodMk_nhds ha)

/-- (17.2) on a circle `|a| = R₁` -/
lemma circle_lim (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) (U : Ultrafilter ℕ) {X : ℕ → Full C Λ}
    {J : ℕ → ℕ} {σ : ℕ → ℝ} {σ₀ : ℝ} (hX : ∀ ν, (X ν).sat ∈ 𝓒) (hk : Tendsto (fun ν => (X ν).k) U atTop)
    (hJ : Tendsto (fun ν => (J ν : ℝ) / (X ν).U) U atTop) (hσ : Tendsto σ U (𝓝 σ₀)) (hσ₀ : 0 < σ₀) (b : Bool)
    {R₁ : ℝ} (hR₁ : 0 < R₁) (hRσ : R₁ * max 1 σ₀ < 2 * π) {a : ℕ → ℂ} (ha : ∀ ν, ‖a ν‖ = R₁) :
    Tendsto (fun ν => (X ν).lhs b (J ν) (σ ν * J ν) (a ν / J ν) - rhs b (σ ν) (a ν)) U (𝓝 0) := by
  have hpi := Real.pi_pos
  have hJ' := tendsto_J hJ
  have hR2 : R₁ < 2 * π := by nlinarith [le_max_left 1 σ₀]
  obtain ⟨R₀, h1, h2⟩ : ∃ R₀, R₁ < R₀ ∧ R₀ * max 1 σ₀ < 2 * π := by
    have hm : 0 < max 1 σ₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h1 : R₁ < 2 * π / max 1 σ₀ := by rwa [lt_div_iff₀ hm]
    obtain ⟨R₀, h2, h3⟩ := exists_between h1
    exact ⟨R₀, h2, by rwa [lt_div_iff₀ hm] at h3⟩
  set ξ : ℕ → ℂ := fun ν => Complex.log (a ν) with hξ
  have ha0 : ∀ ν, a ν ≠ 0 := fun ν h => by have := ha ν; rw [h, norm_zero] at this; linarith
  have hξm : ∀ ν, ξ ν ∈ ann R₁ R₁ := fun ν => Visits.log_mem_ann hR₁ (ha ν).ge (ha ν).le
  have hξe : ∀ ν, exp (ξ ν) = a ν := fun ν => exp_log (ha0 ν)
  obtain ⟨ξ₀, hξ₀, hξl⟩ := Visits.exists_ulim_mem U (Visits.ann_compact R₁ R₁) (Eventually.of_forall hξm)
  have hre : ξ₀.re = Real.log R₁ := le_antisymm hξ₀.1.2 hξ₀.1.1
  have hW := cover_lim (hReal := hReal) hC hS hE U hX hk hJ hσ hσ₀ b (hR₁.trans h1) h2 hξl (by rw [hre]; exact Real.log_lt_log hR₁ h1)
  have hcov := Visits.ann_cover (a₀ := R₁) hR₁ hR2
  -- `u_J` and `e_J`
  have hu : Tendsto (fun ν => (X ν).e (J ν) (a ν / J ν) / (X ν).Y.δ 0 (br (ξ ν - Real.log (J ν)))) U (𝓝 1) ∧
      Tendsto (fun ν => ((X ν).u (J ν) (a ν / J ν) - (X ν).Y.w 0 (br (ξ ν - Real.log (J ν)))) / (X ν).Y.δ 0 (br (ξ ν - Real.log (J ν)))
        - Passage.X (ξ ν)) U (𝓝 0) := by
    have key : ∀ ε > 0, ∀ᶠ ν in U, ‖(X ν).e (J ν) (a ν / J ν) / (X ν).Y.δ 0 (br (ξ ν - Real.log (J ν))) - 1‖ < ε ∧
        ‖((X ν).u (J ν) (a ν / J ν) - (X ν).Y.w 0 (br (ξ ν - Real.log (J ν)))) / (X ν).Y.δ 0 (br (ξ ν - Real.log (J ν)))
          - Passage.X (ξ ν)‖ < ε := fun ε hε => by
      obtain ⟨k₀, J₀, H⟩ := Passage.e_div_d0 (phyp (hReal := hReal) (C := C) (Λ := Λ) hC hS) (Visits.ann_compact R₁ R₁) hcov one_pos le_rfl (half_pos hε)
      filter_upwards [hk.eventually_ge_atTop k₀, hJ'.eventually_ge_atTop (max J₀ 1)] with ν h3 h4
      have h5 := H (X ν).Y h3 (J ν) ((le_max_left _ _).trans h4) (ξ ν - Real.log (J ν)) (by rw [sub_add_cancel]; exact hξm ν) (J ν)
        (by rw [one_mul]) le_rfl
      rw [sub_add_cancel, Visits.exp_sub_log (by omega), hξe] at h5
      exact ⟨h5.1.trans_lt (by linarith), h5.2.trans_lt (by linarith)⟩
    exact ⟨Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun ν h => by rw [dist_eq_norm]; exact h.1,
      Metric.tendsto_nhds.2 fun ε hε => (key ε hε).mono fun ν h => by rw [dist_eq_norm, sub_zero]; exact h.2⟩
  have hXl : Tendsto (fun ν => Passage.X (ξ ν)) U (𝓝 (Passage.X ξ₀)) := (Visits.X_deriv (hcov hξ₀)).continuousAt.tendsto.comp hξl
  have h3 := (hW.sub ((hu.2.add hXl))).div hu.1 one_ne_zero
  rw [zero_add, Pw_sub_X, div_one] at h3
  have hal : Tendsto a U (𝓝 (exp ξ₀)) := by
    have := (continuous_exp.tendsto ξ₀).comp hξl
    exact this.congr fun ν => hξe ν
  have hD : (σ₀, exp ξ₀) ∈ Dm := ⟨hσ₀, by
    show ‖exp ξ₀‖ * _ < _
    rwa [norm_exp, hre, Real.exp_log hR₁]⟩
  have h4 := h3.sub (rhs_lim b hσ hal hD)
  rw [sub_self] at h4
  refine h4.congr' ?_
  filter_upwards [hJ'.eventually_ge_atTop 1, (Visits.br_atBot hJ' (Eventually.of_forall fun ν => hcov (hξm ν))).eventually_lt_atBot Λ]
    with ν h5 h6
  have hδ := Cyc.δ_ne (Z := (X ν).Y.toCyc) h6 0
  congr 1
  simp only [Pi.div_apply]
  rw [sub_add_cancel, gW, GeneralMultibrot.UnboundedNearRoot.Cyc.chart, Visits.exp_sub_log h5, hξe, ← sub_div, sub_sub_sub_cancel_right, div_div_div_cancel_right₀ hδ]
  rfl

/-- `(w^±(s) - u_J)/e_J` is holomorphic in `v` -/
lemma lhs_an (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) (X : Full C Λ) (b : Bool) {J : ℕ} {s : ℝ} {v : ℂ} (hv : ‖v‖ < rad Λ)
    (h : X.G v 0 < (Deg.d:ℝ)^ (-(X.n * s))) (he : X.e J v ≠ 0) : AnalyticAt ℂ (X.lhs b J s) v :=
  ((X.w_an b hv h).sub (X.u_an J hv)).div (X.e_an (hReal := hReal) hC hS J hv) he

/-- **Proposition 17.10**, first part. The cutoffs `k₀`, `K₀` depend on the class `𝓒`, on `K` and on `δ` only: not on the component. -/
theorem prop_17_10' (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hKD : K ⊆ Dm) {δ : ℝ} (hδ : 0 < δ) : ∃ (k₀ : ℕ) (K₀ : ℝ), ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ J : ℕ, K₀ * X.U ≤ J →
      ∀ (b : Bool) (s : ℝ) (v : ℂ), (s / J, J * v) ∈ K → ‖v‖ < rad Λ ∧ X.G v 0 < (Deg.d:ℝ)^ (-(X.n * s)) ∧ X.e J v ≠ 0 ∧
        ‖X.lhs b J s v - rhs b (s / J) (J * v)‖ ≤ δ := by
  have hpi := Real.pi_pos
  by_contra hcon
  push Not at hcon
  choose X hX hk J hJ b s v hK' hbad using fun ν : ℕ => hcon ν ν
  set U : Ultrafilter ℕ := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hk' : Tendsto (fun ν => (X ν).k) U atTop := (tendsto_atTop_mono hk tendsto_id).mono_left hU
  have hJU : Tendsto (fun ν => (J ν : ℝ) / (X ν).U) U atTop := by
    refine Tendsto.mono_left (tendsto_atTop_mono (fun ν => ?_) tendsto_natCast_atTop_atTop) hU
    rw [le_div_iff₀ (by linarith [(X ν).one_le])]; exact hJ ν
  have hJ' := tendsto_J hJU
  obtain ⟨⟨σ₀, a₀⟩, hσa, hl⟩ := Visits.exists_ulim_mem U hK (Eventually.of_forall hK')
  have hl1 : Tendsto (fun ν => s ν / J ν) U (𝓝 σ₀) := (continuous_fst.tendsto _).comp hl
  have hl2 : Tendsto (fun ν => (J ν : ℂ) * v ν) U (𝓝 a₀) := (continuous_snd.tendsto _).comp hl
  obtain ⟨hσ₀, ha₀⟩ := hKD hσa
  change ‖a₀‖ * max 1 σ₀ < 2 * π at ha₀
  change 0 < σ₀ at hσ₀
  have hm : 0 < max 1 σ₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨R₁, h1, h2⟩ : ∃ R₁, ‖a₀‖ < R₁ ∧ R₁ * max 1 σ₀ < 2 * π := by
    have h1 : ‖a₀‖ < 2 * π / max 1 σ₀ := by rwa [lt_div_iff₀ hm]
    obtain ⟨R₀, h2, h3⟩ := exists_between h1
    exact ⟨R₀, h2, by rwa [lt_div_iff₀ hm] at h3⟩
  have hR₁ : 0 < R₁ := (norm_nonneg _).trans_lt h1
  obtain ⟨M, hM1, hM2⟩ : ∃ M, max 1 σ₀ < M ∧ R₁ * M < 2 * π := by
    have h1 : max 1 σ₀ < 2 * π / R₁ := by rw [lt_div_iff₀ hR₁]; linarith
    obtain ⟨M, h2, h3⟩ := exists_between h1
    exact ⟨M, h2, by rw [lt_div_iff₀ hR₁] at h3; linarith⟩
  have hM0 : 1 ≤ M := (le_max_left _ _).trans hM1.le
  have hR2 : R₁ < 2 * π := by nlinarith
  obtain ⟨k₀, J₀, hJ₀, hG⟩ := green_lt (hReal := hReal) (C := C) (Λ := Λ) hC hS hR₁ hM0 hM2
  obtain ⟨k₁, J₁, he⟩ := (phyp (hReal := hReal) (C := C) (Λ := Λ) hC hS).lemma_16_4 (2 * π - R₁) (by linarith) (by linarith)
  -- the signs
  have hbs : ∃ b₀, ∀ᶠ ν in U, b ν = b₀ := by
    by_cases h : ∀ᶠ ν in U, b ν = true
    · exact ⟨true, h⟩
    · rw [← Ultrafilter.eventually_not] at h
      exact ⟨false, h.mono fun ν h => by simpa using h⟩
  obtain ⟨b₀, hb₀⟩ := hbs
  -- the bound on the circle
  have hcirc : ∀ᶠ ν in U, ∀ a : ℂ, ‖a‖ = R₁ → ‖(X ν).lhs b₀ (J ν) (s ν / J ν * J ν) (a / J ν) - rhs b₀ (s ν / J ν) a‖ ≤ δ := by
    by_contra hns
    rw [← Ultrafilter.eventually_not] at hns
    push Not at hns
    have h4 : ∀ ν, ∃ a : ℂ, ‖a‖ = R₁ ∧ ((∃ a : ℂ, ‖a‖ = R₁ ∧
        δ < ‖(X ν).lhs b₀ (J ν) (s ν / J ν * J ν) (a / J ν) - rhs b₀ (s ν / J ν) a‖) →
        δ < ‖(X ν).lhs b₀ (J ν) (s ν / J ν * J ν) (a / J ν) - rhs b₀ (s ν / J ν) a‖) := fun ν => by
      by_cases h : ∃ a : ℂ, ‖a‖ = R₁ ∧ δ < ‖(X ν).lhs b₀ (J ν) (s ν / J ν * J ν) (a / J ν) - rhs b₀ (s ν / J ν) a‖
      · obtain ⟨a, ha, h'⟩ := h; exact ⟨a, ha, fun _ => h'⟩
      · exact ⟨R₁, by rw [norm_real, Real.norm_of_nonneg hR₁.le], fun h' => absurd h' h⟩
    choose a ha ha' using h4
    have h5 := (circle_lim (hReal := hReal) hC hS hE U hX hk' hJU hl1 hσ₀ b₀ hR₁ h2 ha).norm
    rw [norm_zero] at h5
    obtain ⟨ν, h6, h7⟩ := ((h5.eventually_lt_const hδ).and hns).exists
    exact absurd h6 (not_lt.2 (ha' ν h7).le)
  have hσM := hl1.eventually_lt_const ((le_max_right _ _).trans_lt hM1)
  obtain ⟨ν, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := (hcirc.and (hσM.and (hb₀.and ((hk'.eventually_ge_atTop k₀).and
    ((hk'.eventually_ge_atTop k₁).and ((hJ'.eventually_ge_atTop J₀).and ((hJ'.eventually_ge_atTop J₁).and
      ((hl2.norm.eventually_lt_const h1).and (hl1.eventually_const_lt hσ₀))))))))).exists
  have hJ1 : 0 < J ν := hJ₀.trans h8
  have hJ0 : (0 : ℝ) < J ν := by exact_mod_cast hJ1
  have hJc : (J ν : ℂ) ≠ 0 := by exact_mod_cast hJ1.ne'
  have hs : s ν / J ν * J ν = s ν := by field_simp
  have hsM : s ν ≤ M * J ν := by rw [div_lt_iff₀ hJ0] at h4; exact h4.le
  have all : ∀ v' : ℂ, ‖(J ν : ℂ) * v'‖ ≤ R₁ → ‖v'‖ < rad Λ ∧ (X ν).G v' 0 < (Deg.d:ℝ)^ (-((X ν).n * s ν)) ∧ (X ν).e (J ν) v' ≠ 0 :=
    fun v' hv' => by
      obtain ⟨g1, g2⟩ := hG (X ν) h6 (J ν) h8 v' hv'
      exact ⟨g1, g2 _ hsM, he (X ν).Y h7 (J ν) h9 v' (by linarith)⟩
  obtain ⟨g1, g2, g3⟩ := all (v ν) h10.le
  refine absurd ?_ (not_le.2 (hbad ν g1 g2 g3))
  rw [h5]
  rw [hs] at h3
  have hmx := Visits.maxp (G := fun a => (X ν).lhs b₀ (J ν) (s ν) (a / J ν) - rhs b₀ (s ν / J ν) a) (δ := δ) hR₁ (fun a ha => ?_)
    (fun a ha => h3 a ha) (v := (J ν : ℂ) * v ν) h10.le
  · simpa only [mul_div_cancel_left₀ _ hJc] using hmx
  · obtain ⟨g1, g2, g3⟩ := all (a / J ν) (by rwa [mul_div_cancel₀ _ hJc])
    refine DifferentiableAt.sub (DifferentiableAt.comp (g := (X ν).lhs b₀ (J ν) (s ν)) (f := fun a : ℂ => a / J ν) a
      ((X ν).lhs_an (hReal := hReal) hC hS b₀ g1 g2 g3).differentiableAt (by fun_prop)) (rhs_diff b₀ (Dm_iff.2 ⟨h11, by linarith, ?_⟩))
    calc s ν / J ν * ‖a‖ ≤ M * R₁ := by gcongr
      _ < _ := by linarith

/-- **Proposition 17.10**, with the derivatives in `a = Jv`. The class of components is `𝓒`; "`k → ∞`, `J/U → ∞`, uniformly on `K`" is
the pair of cutoffs `k ≥ k₀`, `J ≥ K₀ U`, chosen before the component. Stronger than the paper in one respect: the derivatives converge
uniformly on every compact subset of the domain, and not only in the interior of `K`. -/
theorem prop_17_10 (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hKD : K ⊆ Dm) {δ : ℝ} (hδ : 0 < δ) : ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ J : ℕ, K₀ * X.U ≤ J →
      ∀ (b : Bool) (s : ℝ) (v : ℂ), (s / J, J * v) ∈ K → ‖v‖ < rad Λ ∧ X.G v 0 < (Deg.d:ℝ)^ (-(X.n * s)) ∧ X.e J v ≠ 0 ∧
        ‖X.lhs b J s v - rhs b (s / J) (J * v)‖ ≤ δ ∧
        DifferentiableAt ℂ (fun a : ℂ => X.lhs b J s (a / J)) (J * v) ∧
        ‖deriv (fun a : ℂ => X.lhs b J s (a / J)) (J * v) - deriv (rhs b (s / J)) (J * v)‖ ≤ δ := by
  obtain ⟨r, hr, hrD⟩ := hK.exists_cthickening_subset_open isOpen_Dm hKD
  have hK2 : IsCompact (cthickening r K) := hK.cthickening
  obtain ⟨k₀, K₀, H⟩ := prop_17_10' (hReal := hReal) hC hS hE hK2 hrD (δ := min δ (r * δ)) (by positivity)
  refine ⟨k₀, max 1 K₀, le_max_left _ _, fun X hX hk J hJ b s v hv => ?_⟩
  have hU : 0 < X.U := by linarith [X.one_le]
  have hJ2 : K₀ * X.U ≤ J := (mul_le_mul_of_nonneg_right (le_max_right _ _) hU.le).trans hJ
  have hJ0 : (0 : ℝ) < J := lt_of_lt_of_le (by have := le_max_left 1 K₀; positivity) hJ
  have hJc : (J : ℂ) ≠ 0 := by exact_mod_cast hJ0.ne'
  have near : ∀ a ∈ closedBall ((J : ℂ) * v) r, (s / J, (J : ℂ) * (a / J)) ∈ cthickening r K := fun a ha => by
    rw [mul_div_cancel₀ _ hJc]
    refine mem_cthickening_of_dist_le _ _ _ _ hv ?_
    rw [Prod.dist_eq, dist_self]; exact max_le hr.le ha
  have h1 := fun a ha => H X hX hk J hJ2 b s (a / J) (near a ha)
  have hd : ∀ a ∈ closedBall ((J : ℂ) * v) r, DifferentiableAt ℂ (fun a : ℂ => X.lhs b J s (a / J)) a := fun a ha => by
    obtain ⟨g1, g2, g3, -⟩ := h1 a ha
    exact DifferentiableAt.comp (g := X.lhs b J s) (f := fun a : ℂ => a / J) a (X.lhs_an (hReal := hReal) hC hS b g1 g2 g3).differentiableAt (by fun_prop)
  have hd2 : ∀ a ∈ closedBall ((J : ℂ) * v) r, DifferentiableAt ℂ (rhs b (s / J)) a := fun a ha => by
    have := hrD (near a ha)
    rw [mul_div_cancel₀ _ hJc] at this
    exact rhs_diff b this
  have hself := mem_closedBall_self (x := (J : ℂ) * v) hr.le
  obtain ⟨g1, g2, g3, g4⟩ := h1 _ hself
  rw [mul_div_cancel_left₀ _ hJc] at g1 g2 g3 g4
  refine ⟨g1, g2, g3, g4.trans (min_le_left _ _), hd _ hself, ?_⟩
  rw [← deriv_fun_sub (hd _ hself) (hd2 _ hself)]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := r * δ) hr (DifferentiableOn.diffContOnCl ?_) fun a ha => ?_).trans ?_
  · rw [closure_ball _ hr.ne']
    exact fun a ha => ((hd a ha).fun_sub (hd2 a ha)).differentiableWithinAt
  · have h2 := (h1 a (sphere_subset_closedBall ha)).2.2.2.trans (min_le_right _ _)
    rwa [mul_div_cancel₀ _ hJc] at h2
  · rw [mul_div_cancel_left₀ _ hr.ne']

end Full
end GeneralMultibrot.ParamRays
