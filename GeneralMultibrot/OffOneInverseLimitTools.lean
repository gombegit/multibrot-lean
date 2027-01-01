/-
Degree-free inverse-limit and continuation tools adapted from Kurik
MLC/NoTwins.lean (commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0). No assertion about quadratic dynamics is retained.
-/
module
public import GeneralMultibrot.OffOneCriticalSeparation
public import GeneralMultibrot.UnboundedDerivativeTransport

@[expose] public section
noncomputable section
open Set MeasureTheory Complex Filter Topology Function Metric
open scoped ENNReal Real
namespace GeneralMultibrot.OffOneInverseLimitTools
set_option maxHeartbeats 2000000
theorem montel {𝒰 : Ultrafilter ℕ} {V : Set ℂ} (hV : IsOpen V) {h : ℕ → ℂ → ℂ} {M : ℝ}
    (hh : ∀ᶠ n in (𝒰 : Filter ℕ), DifferentiableOn ℂ (h n) V ∧ ∀ z ∈ V, ‖h n z‖ ≤ M) :
    ∃ g, TendstoLocallyUniformlyOn h g 𝒰 V ∧ DifferentiableOn ℂ g V ∧ ∀ z ∈ V, ‖g z‖ ≤ M := by
  have H : ∀ z, ∃ x, z ∈ V → Tendsto (fun n => h n z) 𝒰 (𝓝 x) := fun z => by
    by_cases hz : z ∈ V
    · obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds (𝒰.map fun n => h n z)
        (by
          rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
          filter_upwards [hh] with n hn
          simpa using hn.2 z hz)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose g hg using H
  have hgM : ∀ z ∈ V, ‖g z‖ ≤ M := fun z hz =>
    le_of_tendsto (hg z hz).norm (hh.mono fun n hn => hn.2 z hz)
  have hl : TendstoLocallyUniformlyOn h g 𝒰 V := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨ρ, hρ, hρV⟩ := Metric.isOpen_iff.1 hV x hx
    have hM : 0 ≤ M := (norm_nonneg _).trans (hgM x hx)
    set A := 2 * M / ρ
    have hA : 0 ≤ A := by positivity
    have key : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ y ∈ ball x ρ, ‖h n y - h n x‖ ≤ A * ‖y - x‖ := by
      filter_upwards [hh] with n hn y hy
      exact GeneralMultibrot.ElementarySchottkyConsequences.osc (hn.1.mono hρV) (fun z hz => hn.2 z (hρV hz)) hy
    have key' : ∀ y ∈ ball x ρ, ‖g y - g x‖ ≤ A * ‖y - x‖ := fun y hy =>
      le_of_tendsto ((hg y (hρV hy)).sub (hg x hx)).norm (key.mono fun n hn => hn y hy)
    set η := min ρ (ε / (4 * (A + 1)))
    have hη : 0 < η := by positivity
    refine ⟨ball x η, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hη), ?_⟩
    have hx' := (Metric.tendsto_nhds.1 (hg x hx)) (ε / 4) (by positivity)
    filter_upwards [key, hx'] with n hn hnx y hy
    have hy' : y ∈ ball x ρ := ball_subset_ball (min_le_left _ _) hy
    have h3 : A * ‖y - x‖ ≤ ε / 4 := by
      have h4 : ‖y - x‖ ≤ ε / (4 * (A + 1)) := (mem_ball_iff_norm.1 hy).le.trans (min_le_right _ _)
      calc A * ‖y - x‖ ≤ (A + 1) * (ε / (4 * (A + 1))) := by gcongr; linarith
        _ = ε / 4 := by field_simp
    have h1 := (key' y hy').trans h3
    have h2 := (hn y hy').trans h3
    rw [dist_eq_norm] at hnx ⊢
    have e : g y - h n y = (g y - g x) - (h n y - h n x) - (h n x - g x) := by ring
    rw [e]
    linarith [norm_sub_le ((g y - g x) - (h n y - h n x)) (h n x - g x),
      norm_sub_le (g y - g x) (h n y - h n x)]
  -- change the sequence on a null set of indices
  refine ⟨g, hl, hl.differentiableOn (hh.mono fun n hn => hn.1) hV, hgM⟩

/-- A subsequence with prescribed properties. -/
lemma exists_subseq {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop) {P : ℕ → ℕ → Prop}
    (h : ∀ m, ∀ᶠ n in F, P m n) : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ m, P m (ψ m) :=
  extraction_forall_of_frequently fun m => (h m).frequently.filter_mono hF

lemma tendstoUniformlyOn_of_lt {h : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {S : Set ℂ}
    (H : ∀ m : ℕ, ∀ y ∈ S, dist (g y) (h m y) < 1 / ((m : ℝ) + 1)) : TendstoUniformlyOn h g atTop S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε] with m hm y hy
  exact (H m y hy).trans hm

/-- Locally uniform convergence is uniform on compact sets. -/
lemma unif_of_compact {F : Filter ℕ} {h : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {V K : Set ℂ} (hV : IsOpen V)
    (hl : TendstoLocallyUniformlyOn h g F V) (hK : IsCompact K) (hKV : K ⊆ V) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in F, ∀ y ∈ K, dist (g y) (h n y) < ε :=
  Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_forall_isCompact hV).1 hl K hKV hK) ε hε

/-- Hurwitz's theorem in the form used: values of the limit are taken, on a fixed disk about them. -/
theorem hurwitz {F : Filter ℕ} [F.NeBot] {V : Set ℂ} (hV : IsOpen V) {h : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hd : ∀ᶠ n in F, DifferentiableOn ℂ (h n) V) (hl : TendstoLocallyUniformlyOn h g F V)
    {x : ℂ} (hx : x ∈ V) (hne : deriv g x ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in F, ball (g x) η ⊆ h n '' (closedBall x ε ∩ V) := by
  have hg := hl.differentiableOn hd hV
  have hgx : HasDerivAt g (deriv g x) x := (hg.differentiableAt (hV.mem_nhds hx)).hasDerivAt
  have h1 : ∀ᶠ z in 𝓝 x, z ∈ V ∧ (z ≠ x → g z ≠ g x) :=
    Filter.Eventually.and (hV.mem_nhds hx) (eventually_nhdsWithin_iff.1 (hgx.eventually_ne hne))
  obtain ⟨r, hr, hrV⟩ := Metric.eventually_nhds_iff_ball.1 h1
  set t := min (r / 2) ε
  have ht : 0 < t := by positivity
  have htr : closedBall x t ⊆ ball x r := closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))
  have htV : closedBall x t ⊆ V := fun z hz => (hrV z (htr hz)).1
  have hcont : ContinuousOn (fun z => ‖g z - g x‖) (sphere x t) :=
    ((hg.continuousOn.mono (sphere_subset_closedBall.trans htV)).sub continuousOn_const).norm
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere x t).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 ht.le) hcont
  set m := ‖g z₀ - g x‖
  have hm : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 ((hrV z₀ (htr (sphere_subset_closedBall hz₀))).2
    (ne_of_mem_sphere hz₀ ht.ne')))
  refine ⟨m / 8, by positivity, ?_⟩
  have hdt : Tendsto (fun n => deriv (h n) x) F (𝓝 (deriv g x)) := (hl.deriv hd hV).tendsto_at hx
  filter_upwards [hd, hdt.eventually_ne hne, unif_of_compact hV hl (isCompact_closedBall x t) htV
    (show 0 < m / 8 by positivity)] with n hn hn1 hn2
  have hxt : x ∈ closedBall x t := mem_closedBall_self ht.le
  have hs : ∀ z ∈ sphere x t, m / 2 ≤ ‖h n z - h n x‖ := fun z hz => by
    have a1 := hn2 z (sphere_subset_closedBall hz)
    have a2 := hn2 x hxt
    have a3 : m ≤ ‖g z - g x‖ := hmin hz
    rw [dist_eq_norm] at a1 a2
    have e : g z - g x = (g z - h n z) + (h n z - h n x) - (g x - h n x) := by ring
    rw [e] at a3
    linarith [norm_sub_le ((g z - h n z) + (h n z - h n x)) (g x - h n x),
      norm_add_le (g z - h n z) (h n z - h n x)]
  have hnx := (hn.differentiableAt (hV.mem_nhds hx)).hasDerivAt
  have hsub := DiffContOnCl.ball_subset_image_closedBall (f := h n) (z₀ := x)
    ((hn.mono htV).diffContOnCl_ball subset_rfl) ht hs
    (((hnx.eventually_ne hn1).frequently).filter_mono nhdsWithin_le_nhds)
  intro w hw
  have : w ∈ ball (h n x) (m / 2 / 2) := by
    have a2 := hn2 x hxt
    rw [mem_ball] at hw ⊢
    linarith [dist_triangle w (g x) (h n x)]
  obtain ⟨z, hz, rfl⟩ := hsub this
  exact ⟨z, ⟨closedBall_subset_closedBall (min_le_right _ _) hz, htV hz⟩, rfl⟩

/-- Holomorphic square root on a disk. -/
lemma ev_notMem {E : Set ℂ} (hE : IsClosed E) (hEd : IsDiscrete E) (x : ℂ) : ∀ᶠ y in 𝓝[≠] x, y ∉ E := by
  by_cases hx : x ∈ E
  · obtain ⟨ε, hε, h⟩ := Metric.exists_ball_inter_eq_singleton_of_mem_discrete hEd hx
    rw [eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds x hε] with y hy hyx hyE
    exact hyx (h ▸ (⟨hy, hyE⟩ : y ∈ ball x ε ∩ E))
  · exact nhdsWithin_le_nhds (hE.isOpen_compl.mem_nhds hx)

/-- A bounded holomorphic function off a closed discrete set is constant. -/
theorem liouville_discrete {E : Set ℂ} (hE : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ E) {g : ℂ → ℂ} {M : ℝ}
    (hEc : IsClosed E) (hg : DifferentiableOn ℂ g Eᶜ) (hM : ∀ z ∉ E, ‖g z‖ ≤ M) :
    ∃ k, ∀ z ∉ E, g z = k := by
  set H : ℂ → ℂ := fun z => limUnder (𝓝[≠] z) g
  have hHg : ∀ z ∉ E, H z = g z := fun z hz =>
    ((hg.differentiableAt (hEc.isOpen_compl.mem_nhds hz)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).limUnder_eq
  have hHd : Differentiable ℂ H := fun x => by
    obtain ⟨r, hr, hrE⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 (hE x))
    have hs : ball x r \ {x} ⊆ Eᶜ := fun y hy => hrE y hy.1 hy.2
    have h1 := differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds x hr) (hg.mono hs)
      ⟨M, by rintro _ ⟨y, hy, rfl⟩; exact hM y (hs hy)⟩
    refine (h1.congr fun y hy => ?_).differentiableAt (ball_mem_nhds x hr)
    by_cases hyx : y = x
    · subst hyx; simp [H]
    · rw [update_of_ne hyx]; exact hHg y (hs ⟨hy, hyx⟩)
  have hHM : ∀ x, ‖H x‖ ≤ M := fun x =>
    le_of_tendsto ((hHd x).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds)
      ((hE x).mono fun y hy => by rw [hHg y hy]; exact hM y hy)
  refine ⟨H 0, fun z hz => ?_⟩
  rw [← hHg z hz]
  exact hHd.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨x, rfl⟩; exact hHM x⟩) _ _

/-- An injective holomorphic function off a closed discrete set is a Möbius map. -/
theorem mobius {E : Set ℂ} (hE : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ E) (hEc : IsClosed E) {I : ℂ → ℂ}
    (hI : DifferentiableOn ℂ I Eᶜ) (hinj : InjOn I Eᶜ) {z₀ : ℂ} (hz₀ : z₀ ∉ E) :
    ∃ k : ℂ, ∀ z ∉ E, (I z - I z₀) * (k * (z - z₀) + (deriv I z₀)⁻¹) = z - z₀ := by
  have hO : IsOpen Eᶜ := hEc.isOpen_compl
  have hd0 : deriv I z₀ ≠ 0 := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hO hI hinj hz₀
  set d := deriv I z₀
  set q := dslope I z₀
  have hq : DifferentiableOn ℂ q Eᶜ := (differentiableOn_dslope (hO.mem_nhds hz₀)).2 hI
  have hq0 : q z₀ = d := dslope_same I z₀
  have hIq : ∀ z, I z - I z₀ = (z - z₀) * q z := fun z => by
    have := sub_smul_dslope I z₀ z
    simpa [smul_eq_mul] using this.symm
  have hqne : ∀ z ∉ E, q z ≠ 0 := fun z hz h => by
    by_cases hzz : z = z₀
    · rw [hzz, hq0] at h; exact hd0 h
    · have := hIq z
      rw [h, mul_zero, sub_eq_zero] at this
      exact hzz (hinj hz hz₀ this)
  set u : ℂ → ℂ := fun z => (q z)⁻¹
  have hu : DifferentiableOn ℂ u Eᶜ := hq.inv hqne
  set g := dslope u z₀
  have hg : DifferentiableOn ℂ g Eᶜ := (differentiableOn_dslope (hO.mem_nhds hz₀)).2 hu
  have hgu : ∀ z, u z - u z₀ = (z - z₀) * g z := fun z => by
    have := sub_smul_dslope u z₀ z
    simpa [smul_eq_mul] using this.symm
  -- bounds
  obtain ⟨r, hr, hrE⟩ := Metric.isOpen_iff.1 hO z₀ hz₀
  have hr2 : ball z₀ (r / 2) ⊆ Eᶜ := (ball_subset_ball (by linarith)).trans hrE
  obtain ⟨δ, hδ, hδI⟩ : ∃ δ > 0, ball (I z₀) δ ⊆ I '' ball z₀ (r / 2) := by
    have := KoebeQuarter.quarter' (half_pos hr) (hI.mono hr2) (hinj.mono hr2)
    exact ⟨_, by have := norm_pos_iff.2 hd0; positivity, this⟩
  have hcomp : ContinuousOn g (closedBall z₀ (r / 2)) :=
    hg.continuousOn.mono ((closedBall_subset_ball (by linarith)).trans hrE)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall z₀ (r / 2)).exists_bound_of_continuousOn hcomp
  have hM₂ : ∀ z ∉ E, ‖g z‖ ≤ max M₁ (δ⁻¹ + ‖d⁻¹‖ / (r / 2)) := fun z hz => by
    by_cases hzr : z ∈ ball z₀ (r / 2)
    · exact (hM₁ z (ball_subset_closedBall hzr)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have hzn : r / 2 ≤ ‖z - z₀‖ := by rwa [mem_ball_iff_norm, not_lt] at hzr
      have hz0 : z - z₀ ≠ 0 := norm_pos_iff.1 ((half_pos hr).trans_le hzn)
      have hI1 : δ ≤ ‖I z - I z₀‖ := by
        by_contra hlt
        push Not at hlt
        obtain ⟨y, hy, hyz⟩ := hδI (mem_ball_iff_norm.2 hlt)
        exact hzr (hinj (hr2 hy) hz hyz ▸ hy)
      have hI0 : I z - I z₀ ≠ 0 := norm_pos_iff.1 (hδ.trans_le hI1)
      have e : g z = (I z - I z₀)⁻¹ - d⁻¹ / (z - z₀) := by
        have h1 := hgu z
        have h2 : u z = (z - z₀) * (I z - I z₀)⁻¹ := by
          simp only [u]; rw [hIq z]; have := hqne z hz; field_simp
        have h3 : u z₀ = d⁻¹ := by simp only [u, hq0]
        rw [h2, h3] at h1
        have h4 : g z = ((z - z₀) * (I z - I z₀)⁻¹ - d⁻¹) / (z - z₀) := by
          rw [h1, mul_div_cancel_left₀ _ hz0]
        rw [h4, sub_div, mul_div_cancel_left₀ _ hz0]
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_inv, norm_div]
      gcongr
  obtain ⟨k, hk⟩ := liouville_discrete hE hEc hg hM₂
  refine ⟨k, fun z hz => ?_⟩
  have h1 := hgu z
  rw [hk z hz] at h1
  have h3 : u z₀ = d⁻¹ := by simp only [u, hq0]
  have h4 : k * (z - z₀) + d⁻¹ = (q z)⁻¹ := by
    have : u z = (q z)⁻¹ := rfl
    rw [← this, ← h3]; linear_combination -h1
  rw [h4, hIq z, mul_assoc, mul_inv_cancel₀ (hqne z hz), mul_one]

/-- The Möbius map of `mobius`, normalized by `I(0) = 0`, `I'(0) = 1/ξ`. -/
lemma mobius_normal {E : Set ℂ} (hE : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ E)
    (hEc : IsClosed E) {I J : ℂ → ℂ} (hI : DifferentiableOn ℂ I Eᶜ) (hinj : InjOn I Eᶜ)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (h0 : ∀ᶠ z in 𝓝[≠] 0, I z = J z) (hJ0 : J 0 = 0)
    (hJ : HasDerivAt J ξ⁻¹ 0) : ∃ κ : ℂ, ∀ z ∉ E, I z * (κ * z + ξ) = z := by
  obtain ⟨z₀, hz₀⟩ := (hE 0).exists
  have hd0 : deriv I z₀ ≠ 0 := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hEc.isOpen_compl hI hinj hz₀
  obtain ⟨k, hk⟩ := mobius hE hEc hI hinj hz₀
  set d := deriv I z₀
  set w₀ := I z₀
  -- the bilinear relation, normalized at `0`
  set B := d⁻¹ - k * z₀
  set C := -(k * w₀ + 1)
  set D := z₀ + k * w₀ * z₀ - w₀ * d⁻¹
  have hrel : ∀ z ∉ E, k * (I z * z) + B * I z + C * z + D = 0 := fun z hz => by
    simp only [B, C, D]; linear_combination hk z hz
  have hJc : Tendsto J (𝓝[≠] 0) (𝓝 0) := by
    have := hJ.continuousAt.tendsto; rw [hJ0] at this; exact this.mono_left nhdsWithin_le_nhds
  have hid : Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hrelJ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), k * (J z * z) + B * J z + C * z + D = 0 := by
    filter_upwards [h0, hE 0] with z h1 h2
    rw [← h1]; exact hrel z h2
  have hD : D = 0 := by
    have h1 : Tendsto (fun z => k * (J z * z) + B * J z + C * z + D) (𝓝[≠] 0) (𝓝 (k * (0 * 0) + B * 0 + C * 0 + D)) :=
      ((((hJc.mul hid).const_mul k).add (hJc.const_mul B)).add (hid.const_mul C)).add_const D
    have h2 := tendsto_nhds_unique (h1.congr' hrelJ) tendsto_const_nhds
    simpa using h2
  have hC : B * ξ⁻¹ + C = 0 := by
    have hs : Tendsto (fun z => J z / z) (𝓝[≠] 0) (𝓝 ξ⁻¹) := by
      have := hasDerivAt_iff_tendsto_slope.1 hJ
      refine this.congr fun z => ?_
      rw [slope_def_field, hJ0]; simp
    have h1 : Tendsto (fun z => k * J z + B * (J z / z) + C) (𝓝[≠] 0) (𝓝 (k * 0 + B * ξ⁻¹ + C)) :=
      ((hJc.const_mul k).add (hs.const_mul B)).add_const C
    have h2 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), k * J z + B * (J z / z) + C = 0 := by
      filter_upwards [hrelJ, self_mem_nhdsWithin] with z h3 h4
      have h4 : z ≠ 0 := h4
      rw [hD] at h3
      field_simp
      linear_combination h3
    have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
    simpa using h3
  have hB : B ≠ 0 := fun hB => by
    have hC0 : C = 0 := by simpa [hB] using hC
    have hall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), k = 0 := by
      have h5 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), J z ≠ 0 := by
        have := hJ.eventually_ne (inv_ne_zero hξ0) (c := J 0)
        rwa [hJ0] at this
      filter_upwards [hrelJ, h5, self_mem_nhdsWithin] with z h3 h4 h6
      rw [hB, hC0, hD] at h3
      simpa [h4, show z ≠ 0 from h6] using h3
    have hk0 : k = 0 := hall.exists.choose_spec
    simp only [B, hk0, zero_mul, sub_zero] at hB
    exact hd0 (inv_eq_zero.1 hB)
  refine ⟨k * ξ / B, fun z hz => ?_⟩
  have h1 := hrel z hz
  have h2 : C = -B * ξ⁻¹ := by linear_combination hC
  rw [hD, h2] at h1
  field_simp at h1 ⊢
  linear_combination h1

/-- **End of Step 4 of Proposition 7.2.** A sequence of entire maps fixing `1` cannot converge to the inverse of
an injective holomorphic `I` on the complement of a countable closed set, if `I(0) = 0` and `I'(0) = 1/ξ`, `ξ ≠ 1`. -/
theorem no_univalent_inverse {F : Filter ℕ} [F.NeBot] {E : Set ℂ} (hE : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ E)
    (hEc : IsClosed E) (hEn : E.Countable) {I J : ℂ → ℂ} (hI : DifferentiableOn ℂ I Eᶜ) (hinj : InjOn I Eᶜ)
    {ξ : ℂ} (hξ0 : ξ ≠ 0) (hξ : ξ ≠ 1) (h0 : ∀ᶠ z in 𝓝[≠] 0, I z = J z) (hJ0 : J 0 = 0)
    (hJ : HasDerivAt J ξ⁻¹ 0) {T : ℕ → ℂ → ℂ} (hTd : ∀ n, Differentiable ℂ (T n)) (hT1 : ∀ᶠ n in F, T n 1 = 1)
    (hT : ∀ z ∉ E, ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in F, ∀ w ∈ ball (I z) η, ‖T n w - z‖ < ε) : False := by
  obtain ⟨κ, hrel'⟩ := mobius_normal hE hEc hI hinj hξ0 h0 hJ0 hJ
  -- a circle in the image
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, (1 + ‖κ‖⁻¹) < R ∧ ∀ z ∈ E, ‖z / (κ * z + ξ)‖ ≠ R := by
    have hc := hEn.image fun z => ‖z / (κ * z + ξ)‖
    obtain ⟨R, hR, h⟩ := (hc.dense_compl ℝ).exists_gt (1 + ‖κ‖⁻¹)
    exact ⟨R, h, fun z hz he => hR ⟨z, hz, he⟩⟩
  have hκi : 0 ≤ ‖κ‖⁻¹ := inv_nonneg.2 (norm_nonneg _)
  have hR0 : 0 < R := by linarith
  have hne : ∀ w ∈ sphere (0 : ℂ) R, 1 - κ * w ≠ 0 := fun w hw h => by
    have hw' : ‖w‖ = R := by simpa using hw
    have h1 : κ * w = 1 := by linear_combination -h
    have h2 : ‖κ‖ * R = 1 := by rw [← hw', ← norm_mul, h1, norm_one]
    have h3 : ‖κ‖⁻¹ = R := by
      have : ‖κ‖ ≠ 0 := fun h => by simp [h] at h2
      field_simp; linarith
    linarith
  set φ : ℂ → ℂ := fun w => ξ * w / (1 - κ * w)
  have hφc : ContinuousOn φ (sphere 0 R) := by
    intro w hw
    have h1 : ContinuousAt (fun w : ℂ => ξ * w) w := by fun_prop
    have h2 : ContinuousAt (fun w : ℂ => 1 - κ * w) w := by fun_prop
    exact (h1.div₀ h2 (hne w hw)).continuousWithinAt
  have hφ : ∀ w ∈ sphere (0 : ℂ) R, φ w ∉ E ∧ I (φ w) = w := fun w hw => by
    have h1 := hne w hw
    have hw' : ‖w‖ = R := by simpa using hw
    have h2 : κ * φ w + ξ = ξ / (1 - κ * w) := by simp only [φ]; field_simp; ring
    have h3 : φ w / (κ * φ w + ξ) = w := by
      rw [h2, div_div_eq_mul_div, div_eq_iff hξ0]
      simp only [φ]; rw [div_mul_cancel₀ _ h1]; ring
    have h4 : φ w ∉ E := fun h => hR _ h (by rw [h3, hw'])
    refine ⟨h4, ?_⟩
    have h5 := hrel' _ h4
    have h6 : κ * φ w + ξ ≠ 0 := by rw [h2]; exact div_ne_zero hξ0 h1
    rw [← eq_div_iff h6] at h5
    rw [h5, h3]
  have hunif : TendstoUniformlyOn T φ F (sphere 0 R) := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere _ _),
      Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε w hw
    obtain ⟨h1, h2⟩ := hφ w hw
    obtain ⟨η, hη, h3⟩ := hT _ h1 (ε / 2) (by positivity)
    rw [h2] at h3
    refine ⟨{y | dist (φ y) (φ w) < ε / 2} ∩ ball w η, inter_mem
      ((Metric.tendsto_nhds.1 (hφc w hw)) _ (by positivity)) (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hη)), ?_⟩
    filter_upwards [h3] with n hn y hy
    have h4 := hn y hy.2
    have h5 : dist (φ y) (φ w) < ε / 2 := hy.1
    rw [← dist_eq_norm, dist_comm] at h4
    linarith [dist_triangle (φ y) (φ w) (T n y)]
  -- the maximum principle
  have hmax : ∀ x ∈ closedBall (0 : ℂ) R, Tendsto (fun n => (1 - κ * x) * T n x - ξ * x) F (𝓝 0) := fun x hx => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hA : 0 < 1 + ‖κ‖ * R := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2 / (1 + ‖κ‖ * R)) (by positivity)] with n hn
    have hG : Differentiable ℂ fun x => (1 - κ * x) * T n x - ξ * x :=
      (((differentiable_const _).sub (differentiable_id.const_mul κ)).mul (hTd n)).sub (differentiable_id.const_mul ξ)
    have h1 : ‖(1 - κ * x) * T n x - ξ * x‖ ≤ ε / 2 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := fun x => (1 - κ * x) * T n x - ξ * x)
        (U := ball 0 R) isBounded_ball hG.diffContOnCl
        (fun w hw => ?_) (by rwa [closure_ball _ hR0.ne'])
      rw [frontier_ball _ hR0.ne'] at hw
      have hw' : ‖w‖ = R := by simpa using hw
      have h2 := hn w hw
      have h3 : (1 - κ * w) * T n w - ξ * w = -((1 - κ * w) * (φ w - T n w)) := by
        have := hne w hw
        simp only [φ]; field_simp; ring
      rw [h3, norm_neg, norm_mul]
      rw [dist_eq_norm] at h2
      have h4 : ‖1 - κ * w‖ ≤ 1 + ‖κ‖ * R := by
        rw [← hw', ← norm_mul]; simpa using norm_sub_le (1 : ℂ) (κ * w)
      calc _ ≤ (1 + ‖κ‖ * R) * (ε / 2 / (1 + ‖κ‖ * R)) := by gcongr
        _ = ε / 2 := by field_simp
    rw [dist_zero_right]; linarith
  have h1 : 1 - κ = ξ := by
    have h2 := hmax 1 (by simp; linarith)
    have h3 : ∀ᶠ n in F, (1 - κ * 1) * T n 1 - ξ * 1 = 1 - κ - ξ := hT1.mono fun n hn => by rw [hn]; ring
    have h4 := tendsto_nhds_unique (h2.congr' h3) tendsto_const_nhds
    linear_combination -h4
  by_cases hκ : κ = 0
  · exact hξ (by rw [← h1, hκ, sub_zero])
  · have h2 := hmax κ⁻¹ (by
      rw [mem_closedBall_zero_iff, norm_inv]; linarith)
    have h3 : (fun n => (1 - κ * κ⁻¹) * T n κ⁻¹ - ξ * κ⁻¹) = fun _ => -(ξ * κ⁻¹) := by
      funext n; rw [mul_inv_cancel₀ hκ]; ring
    rw [h3] at h2
    have h4 := tendsto_nhds_unique h2 tendsto_const_nhds
    exact mul_ne_zero hξ0 (inv_ne_zero hκ) (by linear_combination h4)

/-- Packing: at most `(1 + 2R/ε)²` points with mutual distance at least `ε` lie in a disk of radius `R`. -/
lemma packing {s : Finset ℂ} {a : ℂ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hs : ∀ x ∈ s, ‖x - a‖ ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ε ≤ ‖x - y‖) : (s.card : ℝ) ≤ (1 + 2 * R / ε) ^ 2 := by
  have hv : ∀ (x : ℂ) (r : ℝ), 0 ≤ r → (volume (ball x r)).toReal = π * r ^ 2 := fun x r hr => by
    rw [Complex.volume_ball]; simp [ENNReal.toReal_ofReal hr, mul_comm]
  have h1 : volume (⋃ x ∈ s, ball x (ε / 2)) ≤ volume (ball a (R + ε / 2)) := by
    refine measure_mono (iUnion₂_subset fun x hx y hy => ?_)
    rw [mem_ball_iff_norm] at hy ⊢
    calc ‖y - a‖ = ‖(y - x) + (x - a)‖ := by ring_nf
      _ ≤ ‖y - x‖ + ‖x - a‖ := norm_add_le _ _
      _ < _ := by linarith [hs x hx]
  rw [measure_biUnion_finset (fun x hx y hy hxy => ?_) (fun _ _ => measurableSet_ball)] at h1
  · have h2 := ENNReal.toReal_mono measure_ball_lt_top.ne h1
    rw [ENNReal.toReal_sum (fun _ _ => measure_ball_lt_top.ne), hv _ _ (by positivity)] at h2
    simp_rw [hv _ _ (half_pos hε).le] at h2
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 : (s.card : ℝ) * (ε / 2) ^ 2 ≤ (R + ε / 2) ^ 2 := by
      have := Real.pi_pos
      refine le_of_mul_le_mul_left ?_ this; linarith
    have h4 : (1 + 2 * R / ε) ^ 2 * (ε / 2) ^ 2 = (R + ε / 2) ^ 2 := by field_simp; ring
    rw [← h4] at h3
    exact le_of_mul_le_mul_right h3 (by positivity)
  · refine Metric.ball_disjoint_ball ?_
    rw [dist_eq_norm]; linarith [hsep x hx y hy hxy]

/-- Cauchy's estimate for the second derivative. -/
lemma second_deriv_le {F : ℂ → ℂ} {b b' : ℂ} {ρ M : ℝ} (hρ : 0 < ρ) (hF : DifferentiableOn ℂ F (ball b ρ))
    (hM : ∀ z ∈ ball b ρ, ‖F z - b'‖ ≤ M) : ‖deriv (deriv F) b‖ ≤ 8 * M / ρ ^ 2 := by
  have hsub : closedBall b (ρ / 2) ⊆ ball b ρ := closedBall_subset_ball (by linarith)
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := b) (f := fun z => F z - b') 2
    (half_pos hρ) (((hF.sub_const b').mono hsub).diffContOnCl_ball subset_rfl)
    (fun z hz => hM z (hsub (sphere_subset_closedBall hz)))
  have h2 : iteratedDeriv 2 (fun z => F z - b') b = deriv (deriv F) b := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    congr 1; funext z; simp
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  simp [Nat.factorial]; field_simp; ring


end GeneralMultibrot.OffOneInverseLimitTools
