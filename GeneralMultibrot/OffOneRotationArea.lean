/-
Degree-independent limit-domain rotation/area contradiction underlying
Jaswal Proposition 4.1. Adapted from Kaarel Kurik,
mandelbrot-mlc, MLC/CriticalOrbit.lean Sections 1–5,
commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
The statements are for arbitrary polynomial returns, not quadratic
polynomials. Replaced Near and Koebe imports by checked local modules.
License: ported/LICENSE-Kurik-Apache-2.0.
-/
module
public import GeneralMultibrot.ElementarySchottkyConsequences
public import GeneralMultibrot.KoebeQuarter
public import GeneralMultibrot.UnboundedA2SecondArea
public import GeneralMultibrot.UnboundedA2SecondConclusion

@[expose] public section
set_option maxHeartbeats 2500000
section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial

namespace GeneralMultibrot.OffOneRotationArea

/-! ## 1. Limits along an ultrafilter -/

variable {𝒰 : Ultrafilter ℕ}

/-- Continuous convergence of `g n` at `z` with limit `w`: `g n z' → w` as `n → 𝒰`, `z' → z`. -/
def CC (𝒰 : Ultrafilter ℕ) (g : ℕ → ℂ → ℂ) (z w : ℂ) : Prop :=
  Tendsto (fun x : ℕ × ℂ => g x.1 x.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 z) (𝓝 w)

lemma exists_ulim {x : ℕ → ℂ} {C : ℝ} (h : ∀ᶠ n in (𝒰 : Filter ℕ), ‖x n‖ ≤ C) :
    ∃ y, ‖y‖ ≤ C ∧ Tendsto x 𝒰 (𝓝 y) := by
  obtain ⟨y, hy, h1⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (𝒰.map x)
    (by rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        filter_upwards [h] with n hn
        simpa using hn)
  exact ⟨y, by simpa using hy, h1⟩

lemma CC.pt {g : ℕ → ℂ → ℂ} {z w : ℂ} (h : CC 𝒰 g z w) {x : ℕ → ℂ} (hx : Tendsto x 𝒰 (𝓝 z)) :
    Tendsto (fun n => g n (x n)) 𝒰 (𝓝 w) :=
  Tendsto.comp h (tendsto_id.prodMk hx)

lemma CC.comp {g k : ℕ → ℂ → ℂ} {z w u : ℂ} (h : CC 𝒰 g z w) (h' : CC 𝒰 k w u) :
    CC 𝒰 (fun n x => k n (g n x)) z u :=
  Tendsto.comp h' (tendsto_fst.prodMk h)

lemma CC.iter {g : ℕ → ℂ → ℂ} {z : ℕ → ℂ} (h : ∀ m, CC 𝒰 g (z m) (z (m + 1))) (m : ℕ) :
    CC 𝒰 (fun n => (g n)^[m]) (z 0) (z m) := by
  induction m with
  | zero => exact tendsto_snd
  | succ m ih =>
    have := ih.comp (h m)
    simp only [← Function.iterate_succ_apply'] at this
    exact this

lemma CC.eventually {g : ℕ → ℂ → ℂ} {z w : ℂ} (h : CC 𝒰 g z w) {s : Set ℂ} (hs : s ∈ 𝓝 w) :
    ∃ δ > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ x ∈ ball z δ, g n x ∈ s := by
  have h1 := h.eventually_mem hs
  rw [((𝒰 : Filter ℕ).basis_sets.prod nhds_basis_ball).eventually_iff] at h1
  obtain ⟨⟨A, δ⟩, ⟨hA, hδ⟩, h2⟩ := h1
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hA] with n hn x hx
  exact h2 (mk_mem_prod hn hx)

/-- A property that holds near every point of a compact set holds eventually on it. -/
lemma compact_eventually {K : Set ℂ} (hK : IsCompact K) {P : ℕ → ℂ → Prop}
    (h : ∀ z ∈ K, ∃ δ > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ x ∈ ball z δ, P n x) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∀ x ∈ K, P n x := by
  refine hK.induction_on (p := fun s => ∀ᶠ n in (𝒰 : Filter ℕ), ∀ x ∈ s, P n x) (by simp)
    (fun s t hst ht => ht.mono fun n hn x hx => hn x (hst hx))
    (fun s t hs ht => (hs.and ht).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x)) fun z hz => ?_
  obtain ⟨δ, hδ, h1⟩ := h z hz
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ), h1⟩

lemma cc_of_tluo {g : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : TendstoLocallyUniformlyOn g G 𝒰 U) (hG : ContinuousOn G U) {z : ℂ} (hz : z ∈ U) :
    CC 𝒰 g z (G z) := by
  rw [CC, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t, ht, h1⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 h (ε / 2) (by linarith) z hz
  rw [hU.nhdsWithin_eq hz] at ht
  have h2 : ∀ᶠ x in 𝓝 z, dist (G x) (G z) < ε / 2 :=
    Metric.tendsto_nhds.1 (hG.continuousAt (hU.mem_nhds hz)) (ε / 2) (by linarith)
  filter_upwards [h1.prod_mk (h2.and ht)] with x hx
  have := hx.1 x.2 hx.2.2
  rw [dist_comm] at this
  linarith [dist_triangle (g x.1 x.2) (G x.2) (G z), hx.2.1]

/-- **Montel along an ultrafilter.** -/
theorem exists_limit {g : ℕ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hd : ∀ n, DifferentiableOn ℂ (g n) U)
    (hb : ∀ z ∈ U, ∃ ρ > 0, ∃ C : ℝ, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ w ∈ ball z ρ, ‖g n w‖ ≤ C) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ (∀ z ∈ U, CC 𝒰 g z (G z)) ∧
      ∀ z ∈ U, CC 𝒰 (fun n => deriv (g n)) z (deriv G z) := by
  have h1 : ∀ z ∈ U, ∃ y, Tendsto (fun n => g n z) 𝒰 (𝓝 y) := fun z hz => by
    obtain ⟨ρ, hρ, C, h⟩ := hb z hz
    obtain ⟨y, -, hy⟩ := exists_ulim (h.mono fun n hn => hn z (mem_ball_self hρ))
    exact ⟨y, hy⟩
  choose! G hG using h1
  have h2 : TendstoLocallyUniformlyOn g G 𝒰 U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨ρ₁, hρ₁, C, h⟩ := hb z hz
    obtain ⟨ρ₂, hρ₂, hU'⟩ := Metric.isOpen_iff.1 hU z hz
    set ρ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    have hC : 0 ≤ |C| + 1 := by positivity
    have hosc : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ w ∈ ball z ρ, ‖g n w - g n z‖ ≤ 2 * (|C| + 1) / ρ * ‖w - z‖ := by
      filter_upwards [h] with n hn w hw
      exact GeneralMultibrot.ElementarySchottkyConsequences.osc ((hd n).mono ((ball_subset_ball (min_le_right _ _)).trans hU'))
        (fun x hx => (hn x (ball_subset_ball (min_le_left _ _) hx)).trans (by linarith [le_abs_self C])) hw
    have hoscG : ∀ w ∈ ball z ρ, ‖G w - G z‖ ≤ 2 * (|C| + 1) / ρ * ‖w - z‖ := fun w hw => by
      have hwU := hU' (ball_subset_ball (min_le_right _ _) hw)
      exact le_of_tendsto ((hG w hwU).sub (hG z hz)).norm (hosc.mono fun n hn => hn w hw)
    set δ := min ρ (ε / 3 / (2 * (|C| + 1) / ρ + 1))
    have hL : 0 ≤ 2 * (|C| + 1) / ρ := by positivity
    have hδ : 0 < δ := lt_min hρ (by positivity)
    refine ⟨ball z δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ), ?_⟩
    filter_upwards [hosc, Metric.tendsto_nhds.1 (hG z hz) (ε / 3) (by linarith)] with n hn hn' w hw
    have hw' := ball_subset_ball (min_le_left _ _) hw
    have h3 := hn w hw'
    have h4 := hoscG w hw'
    have h5 : 2 * (|C| + 1) / ρ * ‖w - z‖ < ε / 3 := by
      have : ‖w - z‖ < ε / 3 / (2 * (|C| + 1) / ρ + 1) := (mem_ball_iff_norm.1 hw).trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by linarith)] at this
      nlinarith [norm_nonneg (w - z)]
    rw [dist_eq_norm_sub] at hn' ⊢
    calc ‖G w - g n w‖ = ‖(G w - G z) - (g n z - G z) - (g n w - g n z)‖ := by ring_nf
      _ ≤ ‖G w - G z‖ + ‖g n z - G z‖ + ‖g n w - g n z‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ < ε := by linarith
  have hev : ∀ᶠ n in (𝒰 : Filter ℕ), DifferentiableOn ℂ (g n) U := Eventually.of_forall hd
  have hGd := h2.differentiableOn hev hU
  exact ⟨G, hGd, fun z hz => cc_of_tluo hU h2 hGd.continuousOn hz,
    fun z hz => cc_of_tluo hU (h2.deriv hev hU) (hGd.deriv hU).continuousOn hz⟩

/-- **Hurwitz.** Near a point where the limit is not locally constant, `g n` takes all values near `G t₀`. -/
theorem hit {g : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {t₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ n, DifferentiableOn ℂ (g n) (ball t₀ r)) (hG : DifferentiableOn ℂ G (ball t₀ r))
    (hc : ∀ z ∈ ball t₀ r, CC 𝒰 g z (G z)) (hne : ¬ ∀ᶠ z in 𝓝 t₀, G z = G t₀) :
    ∃ δ > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ball (G t₀) δ ⊆ g n '' ball t₀ r := by
  have ha : AnalyticAt ℂ G t₀ := hG.analyticAt (ball_mem_nhds t₀ hr)
  have h1 : ∀ᶠ z in 𝓝[≠] t₀, G z ≠ G t₀ :=
    ((ha.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hne)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, hε, h1⟩ := h1
  set s := min (r / 2) (ε / 2)
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hsr : s < r := (min_le_left _ _).trans_lt (by linarith)
  have hsε : s < ε := (min_le_right _ _).trans_lt (by linarith)
  have hcb : closedBall t₀ s ⊆ ball t₀ r := closedBall_subset_ball hsr
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere t₀ s).exists_isMinOn (NormedSpace.sphere_nonempty.2 hs.le)
    (((hG.continuousOn.mono (sphere_subset_closedBall.trans hcb)).sub continuousOn_const).norm :
      ContinuousOn (fun z => ‖G z - G t₀‖) _)
  set m := ‖G w - G t₀‖
  have hm : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 (h1 (by rw [mem_sphere.1 hw]; exact hsε)
    (by rintro rfl; simp at hw; linarith)))
  have h2 : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ closedBall t₀ s, ‖g n z - G z‖ < m / 8 := by
    refine compact_eventually (isCompact_closedBall t₀ s) fun z hz => ?_
    obtain ⟨δ, hδ, h3⟩ := (hc z (hcb hz)).eventually (ball_mem_nhds _ (by linarith : (0 : ℝ) < m / 16))
    have h4 := (hG.continuousOn.continuousAt (isOpen_ball.mem_nhds (hcb hz))).eventually_mem
      (ball_mem_nhds _ (by linarith : (0 : ℝ) < m / 16))
    obtain ⟨δ', hδ', h4⟩ := Metric.eventually_nhds_iff.1 h4
    refine ⟨min δ δ', lt_min hδ hδ', h3.mono fun n hn x hx => ?_⟩
    have h5 := hn x (ball_subset_ball (min_le_left _ _) hx)
    have h6 := h4 (mem_ball.1 (ball_subset_ball (min_le_right _ _) hx))
    rw [mem_ball_iff_norm] at h5 h6
    calc ‖g n x - G x‖ = ‖(g n x - G z) - (G x - G z)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ < m / 8 := by linarith
  refine ⟨m / 8, by linarith, h2.mono fun n hn => ?_⟩
  have h0 := hn t₀ (mem_closedBall_self hs.le)
  have h3 := (((hd n).mono hcb).diffContOnCl_ball (c := t₀) (R := s) subset_rfl).ball_subset_image_closedBall
    hs (ε := m / 2) (fun z hz => by
      have h4 := hn z (sphere_subset_closedBall hz)
      have h5 : m ≤ ‖G z - G t₀‖ := hmin hz
      have h6 : G z - G t₀ = (g n z - g n t₀) - (g n z - G z) + (g n t₀ - G t₀) := by ring
      have h7 := norm_add_le ((g n z - g n t₀) - (g n z - G z)) (g n t₀ - G t₀)
      rw [← h6] at h7
      have h8 := norm_sub_le (g n z - g n t₀) (g n z - G z)
      linarith) (by
      intro hcon
      have h4 := hn w (sphere_subset_closedBall hw)
      have h7 : g n w = g n t₀ := by
        have h8 : g n =ᶠ[𝓝 t₀] fun _ => g n t₀ := hcon.mono fun z hz => not_not.1 hz
        exact ((hd n).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
          (convex_ball t₀ r).isPreconnected (mem_ball_self hr) h8 (hcb (sphere_subset_closedBall hw))
      have h9 : m ≤ ‖g n t₀ - G t₀‖ + ‖g n w - G w‖ := by
        have : G w - G t₀ = (g n t₀ - G t₀) - (g n w - G w) := by rw [h7]; ring
        simp only [m]; rw [this]; exact norm_sub_le _ _
      linarith)
  intro y hy
  have : y ∈ ball (g n t₀) (m / 2 / 2) := by
    rw [mem_ball_iff_norm] at hy ⊢
    calc ‖y - g n t₀‖ = ‖(y - G t₀) - (g n t₀ - G t₀)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ < _ := by linarith
  exact image_mono hcb (h3 this)

end GeneralMultibrot.OffOneRotationArea

end

section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial

namespace GeneralMultibrot.OffOneRotationArea
variable {𝒰 : Ultrafilter ℕ}

/-! ## 2. Polynomial hulls, and why the limit of the return has one fixed point -/

/-- The polynomial hull. For `K` in the plane it is `K` with its holes filled in. -/
def hull (K : Set ℂ) : Set ℂ := {z | ∀ (P : ℂ[X]) (C : ℝ), (∀ x ∈ K, ‖P.eval x‖ ≤ C) → ‖P.eval z‖ ≤ C}

/-- Uniform limits of polynomials on `X`. -/
def Approx (X : Set ℂ) (g : ℂ → ℂ) : Prop := ∀ η > 0, ∃ P : ℂ[X], ∀ z ∈ X, ‖P.eval z - g z‖ ≤ η

variable {K : Set ℂ} {g G : ℂ → ℂ}

lemma subset_hull (K : Set ℂ) : K ⊆ hull K := fun _ hz _ _ h => h _ hz

lemma isCompact_hull (hK : IsCompact K) : IsCompact (hull K) := by
  have h1 : hull K = ⋂ (P : ℂ[X]) (C : ℝ) (_ : ∀ x ∈ K, ‖P.eval x‖ ≤ C), {z | ‖P.eval z‖ ≤ C} := by
    ext z; simp [hull]
  have h2 : IsClosed (hull K) := by
    rw [h1]
    exact isClosed_iInter fun P => isClosed_iInter fun C => isClosed_iInter fun _ =>
      isClosed_le P.continuous.norm continuous_const
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine (isCompact_closedBall (0 : ℂ) C).of_isClosed_subset h2 fun z hz => ?_
  simpa using hz Polynomial.X C (by simpa using hC)

lemma Approx.le (h : Approx (hull K) g) {C : ℝ} (hC : ∀ x ∈ K, ‖g x‖ ≤ C) {z : ℂ} (hz : z ∈ hull K) :
    ‖g z‖ ≤ C := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨P, hP⟩ := h (η / 2) (by linarith)
  have h1 := hz P (C + η / 2) fun x hx => by
    have h2 := hP x (subset_hull K hx)
    have h3 := norm_add_le (P.eval x - g x) (g x)
    rw [sub_add_cancel] at h3
    linarith [hC x hx]
  have h2 := hP z hz
  have h3 := norm_sub_le (P.eval z) (P.eval z - g z)
  rw [sub_sub_cancel] at h3
  linarith

lemma approx_poly (X : Set ℂ) (P : ℂ[X]) : Approx X P.eval := fun η hη => ⟨P, fun z _ => by simpa using hη.le⟩

lemma Approx.continuousOn {X : Set ℂ} (h : Approx X g) : ContinuousOn g X := by
  intro z hz
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hP⟩ := h (ε / 4) (by linarith)
  have h1 : ∀ᶠ x in 𝓝[X] z, dist (P.eval x) (P.eval z) < ε / 4 :=
    mem_nhdsWithin_of_mem_nhds (Metric.tendsto_nhds.1 P.continuous.continuousAt _ (by linarith))
  filter_upwards [h1, self_mem_nhdsWithin] with x hx hxX
  rw [dist_eq_norm_sub] at hx ⊢
  have h2 := hP x hxX
  have h3 := hP z hz
  calc ‖g x - g z‖ = ‖(P.eval x - P.eval z) - (P.eval x - g x) + (P.eval z - g z)‖ := by ring_nf
    _ ≤ ‖P.eval x - P.eval z‖ + ‖P.eval x - g x‖ + ‖P.eval z - g z‖ :=
      (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ < ε := by linarith

lemma Approx.comp {X : Set ℂ} (hX : IsCompact X) (hg : Approx X g) (hG : Approx X G) (hm : MapsTo G X X) :
    Approx X (g ∘ G) := by
  intro η hη
  obtain ⟨P, hP⟩ := hg (η / 2) (by linarith)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hX.isBounded
  have hu := (isCompact_closedBall (0 : ℂ) (C + 1)).uniformContinuousOn_of_continuous P.continuous.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu (η / 2) (by linarith)
  obtain ⟨R, hR⟩ := hG (min 1 (δ / 2)) (lt_min one_pos (by linarith))
  refine ⟨P.comp R, fun z hz => ?_⟩
  have h1 := hR z hz
  have h2 := hC _ (hm hz)
  have h3 : ‖R.eval z‖ ≤ C + 1 := by
    have := norm_add_le (R.eval z - G z) (G z)
    rw [sub_add_cancel] at this
    linarith [min_le_left (1 : ℝ) (δ / 2)]
  have h4 := hu (R.eval z) (by simpa using h3) (G z) (by simpa using by linarith)
    (by rw [dist_eq_norm_sub]; linarith [min_le_right (1 : ℝ) (δ / 2)])
  rw [dist_eq_norm_sub] at h4
  have h5 := hP _ (hm hz)
  simp only [Polynomial.eval_comp, Function.comp_apply]
  calc ‖P.eval (R.eval z) - g (G z)‖ = ‖(P.eval (R.eval z) - P.eval (G z)) + (P.eval (G z) - g (G z))‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ η := by linarith

lemma Approx.mul {X : Set ℂ} (hX : IsCompact X) (hg : Approx X g) (hG : Approx X G) :
    Approx X (fun z => g z * G z) := by
  intro η hη
  obtain ⟨A, hA⟩ := hX.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨B, hB⟩ := hX.exists_bound_of_continuousOn hG.continuousOn
  set e := min 1 (η / (|A| + |B| + 1))
  have he : 0 < e := lt_min one_pos (by positivity)
  obtain ⟨P, hP⟩ := hg e he
  obtain ⟨R, hR⟩ := hG e he
  refine ⟨P * R, fun z hz => ?_⟩
  have h1 := hP z hz
  have h2 := hR z hz
  have h3 := (hA z hz).trans (le_abs_self A)
  have h4 := (hB z hz).trans (le_abs_self B)
  have h5 : ‖P.eval z‖ ≤ |A| + 1 := by
    have := norm_add_le (P.eval z - g z) (g z)
    rw [sub_add_cancel] at this
    linarith [min_le_left (1 : ℝ) (η / (|A| + |B| + 1))]
  have h6 : e * (|A| + |B| + 1) ≤ η := by
    have := min_le_right (1 : ℝ) (η / (|A| + |B| + 1))
    rwa [le_div_iff₀ (by positivity)] at this
  rw [Polynomial.eval_mul]
  calc ‖P.eval z * R.eval z - g z * G z‖ = ‖P.eval z * (R.eval z - G z) + (P.eval z - g z) * G z‖ := by ring_nf
    _ ≤ ‖P.eval z‖ * ‖R.eval z - G z‖ + ‖P.eval z - g z‖ * ‖G z‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ (|A| + 1) * e + e * |B| := by gcongr
    _ ≤ η := by linarith

lemma Approx.iterate (hK : IsCompact K) (hG : Approx (hull K) G) (hm : MapsTo G (hull K) (hull K)) (m : ℕ) :
    Approx (hull K) G^[m] := by
  induction m with
  | zero => exact fun η hη => ⟨Polynomial.X, fun z _ => by simpa using hη.le⟩
  | succ m ih => rw [Function.iterate_succ]; exact ih.comp (isCompact_hull hK) hG hm

lemma Approx.mapsTo (hK : IsCompact K) (hG : Approx (hull K) G) (hm : MapsTo G K K) :
    MapsTo G (hull K) (hull K) := by
  intro z hz P C hC
  suffices h : Approx (hull K) (fun z => P.eval (G z)) from h.le (fun x hx => hC _ (hm hx)) hz
  intro η hη
  obtain ⟨B, hB⟩ := (isCompact_hull hK).exists_bound_of_continuousOn hG.continuousOn
  have hu := (isCompact_closedBall (0 : ℂ) (B + 1)).uniformContinuousOn_of_continuous P.continuous.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu η hη
  obtain ⟨R, hR⟩ := hG (min 1 (δ / 2)) (lt_min one_pos (by linarith))
  refine ⟨P.comp R, fun z hz => ?_⟩
  have h1 := hR z hz
  have h2 := hB _ hz
  have h3 : ‖R.eval z‖ ≤ B + 1 := by
    have := norm_add_le (R.eval z - G z) (G z)
    rw [sub_add_cancel] at this
    linarith [min_le_left (1 : ℝ) (δ / 2)]
  have h4 := hu (R.eval z) (by simpa using h3) (G z) (by simpa using by linarith)
    (by rw [dist_eq_norm_sub]; linarith [min_le_right (1 : ℝ) (δ / 2)])
  rw [dist_eq_norm_sub] at h4
  simpa only [Polynomial.eval_comp] using h4.le

lemma closedBall_subset_hull {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : sphere q ρ ⊆ hull K) :
    closedBall q ρ ⊆ hull K := by
  intro z hz P C hC
  refine norm_le_of_forall_mem_frontier_norm_le (U := ball q ρ) isBounded_ball
    (P.differentiable.diffContOnCl) (fun x hx => ?_) (by rwa [closure_ball q hρ.ne'])
  rw [frontier_ball q hρ.ne'] at hx
  exact h hx P C hC

/-- Limits of polynomials that converge on `K` exist on the hull. -/
lemma approx_lim (κ : ℕ → ℂ[X]) (h : ∀ η > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ K, ‖(κ n).eval z - g z‖ ≤ η) :
    ∃ G : ℂ → ℂ, EqOn G g K ∧ Approx (hull K) G ∧
      ∀ η > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ hull K, ‖(κ n).eval z - G z‖ ≤ η := by
  have h1 : ∀ η > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ᶠ m in (𝒰 : Filter ℕ), ∀ z ∈ hull K,
      ‖(κ n).eval z - (κ m).eval z‖ ≤ η := fun η hη => by
    filter_upwards [h (η / 2) (by linarith)] with n hn
    filter_upwards [h (η / 2) (by linarith)] with m hm z hz
    have := hz (κ n - κ m) η fun x hx => by
      rw [Polynomial.eval_sub]
      calc ‖(κ n).eval x - (κ m).eval x‖ = ‖((κ n).eval x - g x) - ((κ m).eval x - g x)‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
        _ ≤ η := by linarith [hn x hx, hm x hx]
    rwa [Polynomial.eval_sub] at this
  have h2 : ∀ z ∈ hull K, ∃ y, Tendsto (fun n => (κ n).eval z) 𝒰 (𝓝 y) := fun z hz => by
    obtain ⟨n, hn⟩ := (h1 1 one_pos).exists
    obtain ⟨y, -, hy⟩ := exists_ulim (𝒰 := 𝒰) (x := fun n => (κ n).eval z) (C := ‖(κ n).eval z‖ + 1)
      (hn.mono fun m hm => by
        have := norm_sub_le ((κ n).eval z) ((κ n).eval z - (κ m).eval z)
        rw [sub_sub_cancel] at this
        linarith [hm z hz])
    exact ⟨y, hy⟩
  choose! G hG using h2
  have h3 : ∀ η > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ hull K, ‖(κ n).eval z - G z‖ ≤ η := fun η hη =>
    (h1 η hη).mono fun n hn z hz => le_of_tendsto ((hG z hz).const_sub _).norm (hn.mono fun m hm => hm z hz)
  refine ⟨G, fun z hz => ?_, fun η hη => ?_, h3⟩
  · refine tendsto_nhds_unique (hG z (subset_hull K hz)) ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h (ε / 2) (by linarith)] with n hn
    rw [dist_eq_norm_sub]; linarith [hn z hz]
  · obtain ⟨n, hn⟩ := (h3 η hη).exists
    exact ⟨κ n, hn⟩

/-- A function near `1` has a logarithm. -/
lemma log_near {X : Set ℂ} {u : ℂ → ℂ} (hu : ContinuousOn u X) (h : ∀ z ∈ X, ‖u z - 1‖ < 1) :
    ContinuousOn (fun z => log (u z)) X ∧ ∀ z ∈ X, exp (log (u z)) = u z := by
  have h1 : ∀ z ∈ X, 0 < (u z).re := fun z hz => by
    have h2 := (abs_re_le_norm (u z - 1)).trans_lt (h z hz)
    rw [sub_re, one_re, abs_lt] at h2; linarith
  refine ⟨hu.clog fun z hz => Or.inl (h1 z hz), fun z hz => exp_log fun h0 => ?_⟩
  have := h1 z hz
  rw [h0, zero_re] at this; exact lt_irrefl _ this

lemma log_transfer {X : Set ℂ} {x y : ℂ} {e : ℝ} (he : 0 < e) (hxy : ‖x - y‖ < e) (hx : ∀ z ∈ X, e ≤ ‖z - x‖)
    (h : ∃ l : ℂ → ℂ, ContinuousOn l X ∧ ∀ z ∈ X, exp (l z) = z - x) :
    ∃ l : ℂ → ℂ, ContinuousOn l X ∧ ∀ z ∈ X, exp (l z) = z - y := by
  obtain ⟨l, hl, hl'⟩ := h
  have hne : ∀ z ∈ X, z - x ≠ 0 := fun z hz h0 => by
    have := hx z hz
    rw [h0, norm_zero] at this
    linarith
  have hu : ContinuousOn (fun z : ℂ => (z - y) / (z - x)) X := by
    have h1 : ContinuousOn (fun z : ℂ => z - y) X := by fun_prop
    have h2 : ContinuousOn (fun z : ℂ => z - x) X := by fun_prop
    exact h1.div h2 hne
  obtain ⟨h1, h2⟩ := log_near hu fun z hz => by
    have h3 : (z - y) / (z - x) - 1 = (x - y) / (z - x) := by
      rw [div_sub_one (hne z hz)]
      congr 1
      ring
    rw [h3, norm_div, div_lt_one (norm_pos_iff.2 (hne z hz))]
    exact hxy.trans_le (hx z hz)
  refine ⟨fun z => l z + log ((z - y) / (z - x)), hl.add h1, fun z hz => ?_⟩
  rw [exp_add, hl' z hz, h2 z hz, mul_div_cancel₀ _ (hne z hz)]

/-- `z - a` has a logarithm on the hull of `K`, for `a` outside. -/
lemma log_factor (hK : IsCompact K) {a : ℂ} (ha : a ∉ hull K) :
    ∃ l : ℂ → ℂ, ContinuousOn l (hull K) ∧ ∀ z ∈ hull K, exp (l z) = z - a := by
  set X := hull K
  have hX : IsCompact X := isCompact_hull hK
  by_contra hcon
  let U : Set ℂ := {a | a ∉ X ∧ ¬ ∃ l : ℂ → ℂ, ContinuousOn l X ∧ ∀ z ∈ X, exp (l z) = z - a}
  -- nearby points have logarithms together
  have key : ∀ a ∉ X, ∃ δ > 0, ∀ a' ∈ ball a δ, a' ∉ X ∧
      ((∃ l : ℂ → ℂ, ContinuousOn l X ∧ ∀ z ∈ X, exp (l z) = z - a) ↔
        ∃ l : ℂ → ℂ, ContinuousOn l X ∧ ∀ z ∈ X, exp (l z) = z - a') := by
    intro a ha
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hX.isClosed.isOpen_compl a ha
    have hd : ∀ z ∈ X, ε ≤ ‖z - a‖ := fun z hz => by
      by_contra hlt
      push Not at hlt
      exact hb (mem_ball_iff_norm.2 hlt) hz
    have hd' : ∀ a' ∈ ball a (ε / 2), ∀ z ∈ X, ε / 2 < ‖z - a'‖ := fun a' ha' z hz => by
      have h1 := hd z hz
      rw [mem_ball_iff_norm] at ha'
      have h2 := norm_add_le (z - a') (a' - a)
      rw [sub_add_sub_cancel] at h2
      linarith
    have tr := fun x y : ℂ => log_transfer (X := X) (x := x) (y := y) (e := ε / 2) (by linarith)
    refine ⟨ε / 2, by linarith, fun a' ha' => ⟨hb (ball_subset_ball (by linarith) ha'), ?_, ?_⟩⟩
    · exact tr a a' (by rw [← mem_ball_iff_norm']; exact ha') fun z hz => by linarith [hd z hz]
    · exact tr a' a (mem_ball_iff_norm.1 ha') fun z hz => (hd' a' ha' z hz).le
  have hUo : IsOpen U := Metric.isOpen_iff.2 fun x hx => by
    obtain ⟨δ, hδ, h⟩ := key x hx.1
    exact ⟨δ, hδ, fun y hy => ⟨(h y hy).1, fun h' => hx.2 ((h y hy).2.2 h')⟩⟩
  have hUb : Bornology.IsBounded U := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hX.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨|C|, fun x hx => ?_⟩
    by_contra hlt
    push Not at hlt
    have hx0 : x ≠ 0 := by rintro rfl; rw [norm_zero] at hlt; exact absurd (abs_nonneg C) (not_le.2 hlt)
    obtain ⟨h1, h2⟩ := log_near (X := X) (u := fun z => 1 - z / x)
      (continuousOn_const.sub (continuousOn_id.div_const x)) fun z hz => by
        rw [sub_sub_cancel_left, norm_neg, norm_div, div_lt_one (norm_pos_iff.2 hx0)]
        exact ((hC z hz).trans (le_abs_self C)).trans_lt hlt
    refine hx.2 ⟨fun z => log (-x) + log (1 - z / x), continuousOn_const.add h1, fun z hz => ?_⟩
    rw [exp_add, h2 z hz, exp_log (neg_ne_zero.2 hx0)]; field_simp; ring
  have hfr : frontier U ⊆ X := fun x hx => by
    by_contra hxX
    obtain ⟨δ, hδ, h⟩ := key x hxX
    rw [hUo.frontier_eq] at hx
    obtain ⟨y, hyU, hy⟩ := Metric.mem_closure_iff.1 hx.1 δ hδ
    have h1 := h y (by rwa [mem_ball, dist_comm])
    exact hx.2 ⟨hxX, fun h' => hyU.2 (h1.2.1 h')⟩
  refine ha fun P C hC => ?_
  exact norm_le_of_forall_mem_frontier_norm_le hUb P.differentiable.diffContOnCl
    (fun x hx => hfr hx P C hC) (subset_closure ⟨ha, hcon⟩)

lemma approx_log (hK : IsCompact K) {k : ℂ → ℂ} (hk : Approx (hull K) k) (h0 : ∀ z ∈ hull K, k z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (hull K) ∧ ∀ z ∈ hull K, exp (L z) = k z := by
  rcases (hull K).eq_empty_or_nonempty with he | hne
  · rw [he]; exact ⟨0, continuousOn_empty _, by simp⟩
  have hX := isCompact_hull hK
  obtain ⟨w, hw, hmin⟩ := hX.exists_isMinOn hne hk.continuousOn.norm
  have hm : 0 < ‖k w‖ := norm_pos_iff.2 (h0 w hw)
  obtain ⟨P, hP⟩ := hk (‖k w‖ / 2) (by linarith)
  have hPk : ∀ z ∈ hull K, ‖P.eval z / k z - 1‖ < 1 := fun z hz => by
    rw [div_sub_one (h0 z hz), norm_div, div_lt_one (norm_pos_iff.2 (h0 z hz))]
    have h1 : ‖k w‖ ≤ ‖k z‖ := hmin hz
    linarith [hP z hz]
  have hP0 : ∀ z ∈ hull K, P.eval z ≠ 0 := fun z hz h => by
    have := hPk z hz; rw [h, zero_div, zero_sub, norm_neg, norm_one] at this; exact lt_irrefl _ this
  have hPne : P ≠ 0 := by rintro rfl; exact hP0 w hw (by simp)
  have hs : ∀ s : Multiset ℂ, (∀ a ∈ s, a ∉ hull K) → ∃ l : ℂ → ℂ, ContinuousOn l (hull K) ∧
      ∀ z ∈ hull K, exp (l z) = (s.map fun a => z - a).prod := fun s => by
    induction s using Multiset.induction_on with
    | empty => exact fun _ => ⟨0, continuousOn_const, by simp⟩
    | cons a s ih =>
      intro h
      obtain ⟨l, hl, hl'⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
      obtain ⟨l₁, h1, h1'⟩ := log_factor hK (h a (Multiset.mem_cons_self a s))
      refine ⟨fun z => l₁ z + l z, h1.add hl, fun z hz => ?_⟩
      rw [exp_add, h1' z hz, hl' z hz, Multiset.map_cons, Multiset.prod_cons]
  obtain ⟨l, hl, hl'⟩ := hs P.roots fun a ha haX => hP0 a haX (Polynomial.isRoot_of_mem_roots ha)
  obtain ⟨h1, h2⟩ := log_near (u := fun z => P.eval z / k z) (P.continuous.continuousOn.div hk.continuousOn h0) hPk
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hPne
  refine ⟨fun z => log P.leadingCoeff + l z - log (P.eval z / k z), (continuousOn_const.add hl).sub h1, fun z hz => ?_⟩
  have h3 : P.eval z = P.leadingCoeff * (P.roots.map fun a => z - a).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  rw [exp_sub, exp_add, exp_log hlc, hl' z hz, h2 z hz, ← h3, div_div_cancel₀ (hP0 z hz)]

lemma CC.uniform {F : ℕ → ℂ → ℂ} (hK : IsCompact K) (h : ∀ z ∈ K, CC 𝒰 F z (g z)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ K, ‖F n z - g z‖ ≤ η := by
  have := compact_eventually (𝒰 := 𝒰) hK (P := fun n x => x ∈ K → ‖F n x - g x‖ ≤ η) fun z hz => by
    obtain ⟨δ, hδ, h1⟩ := (h z hz).eventually (closedBall_mem_nhds (g z) (by linarith : (0 : ℝ) < η / 2))
    refine ⟨δ, hδ, h1.mono fun n hn x hx hxK => ?_⟩
    have h2 : g x ∈ closedBall (g z) (η / 2) :=
      isClosed_closedBall.mem_of_tendsto ((h x hxK).pt tendsto_const_nhds) (h1.mono fun m hm => hm x hx)
    have h3 := hn x hx
    rw [mem_closedBall_iff_norm] at h2 h3
    calc ‖F n x - g x‖ = ‖(F n x - g z) - (g x - g z)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ η := by linarith
  exact this.mono fun n hn z hz => hn z hz hz

/-- **The limit of the return fixes only `0`**, [Jas26d, proof of Prop 4.1, Step 3]. If the polynomials `F n` fix `0`
and `x n → q ≠ 0`, have derivative tending to `ξ ≠ 1`, `|ξ| = 1`, at `0`, and are conjugate by `ψ` in the limit to the
rotation by `ξ`, then no circle about `q` lies in the image of `ψ`. The proof replaces the Riemann map of the filled
domain by a logarithm of `G z / z` on a polynomial hull: `∏ (G^j z)`-telescoping gives `M (L 0 - L q) → 0`. -/
theorem no_second_fixed {F : ℕ → ℂ → ℂ} {ψ : ℂ → ℂ} {ξ q : ℂ} (hF : ∀ n, ∃ P : ℂ[X], ∀ z, F n z = P.eval z)
    (hF0 : ∀ n, F n 0 = 0) (hd : Tendsto (fun n => deriv (F n) 0) 𝒰 (𝓝 ξ)) (hξ : ‖ξ‖ = 1) (hξ1 : ξ ≠ 1)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (h0 : ψ 0 = 0) (hne : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → ψ t ≠ 0)
    (hlim : ∀ t ∈ ball (0 : ℂ) 1, CC 𝒰 F (ψ t) (ψ (ξ * t))) (hq : q ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : sphere q ρ ⊆ ψ '' ball 0 1) {x : ℕ → ℂ} (hx : Tendsto x 𝒰 (𝓝 q)) (hfix : ∀ n, F n (x n) = x n) : False := by
  choose P hP using hF
  -- the radius h
  obtain ⟨h, hh0, hh1, hsh⟩ : ∃ h : ℝ, 0 < h ∧ h < 1 ∧ sphere q ρ ⊆ ψ '' ball 0 h := by
    have hopen : ∀ n : ℕ, IsOpen (ψ '' ball 0 (1 - 1 / ((n : ℝ) + 2))) := fun n => by
      have hlt : 1 - 1 / ((n : ℝ) + 2) < 1 := by have : 0 < 1 / ((n : ℝ) + 2) := by positivity
                                                 linarith
      have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
        rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hs : ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ⊆ ball 0 1 := ball_subset_ball hlt.le
      rcases (((hψ.mono hs).analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _ _).isPreconnected) with h | h
      · obtain ⟨w, hw⟩ := h
        have hz : (((1 - 1 / ((n : ℝ) + 2)) / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) := by
          rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by linarith)]; linarith
        refine absurd ((hw _ hz).trans ((hw 0 (mem_ball_self h1)).symm.trans h0)) (hne _ (hs hz) ?_)
        exact_mod_cast (by linarith : (1 - 1 / ((n : ℝ) + 2)) / 2 ≠ 0)
      · exact h _ subset_rfl isOpen_ball
    obtain ⟨n, hn⟩ := (isCompact_sphere q ρ).elim_directed_cover _ hopen (fun z hz => by
      obtain ⟨t, ht, rfl⟩ := hs hz
      rw [mem_ball_zero_iff] at ht
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
      refine mem_iUnion.2 ⟨n, t, ?_, rfl⟩
      rw [mem_ball_zero_iff]
      have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by gcongr; linarith
      linarith) (directed_of_isDirected_le fun a b hab => image_mono (ball_subset_ball (by
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        gcongr)))
    refine ⟨1 - 1 / ((n : ℝ) + 2), ?_, ?_, hn⟩
    · rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    · have : 0 < 1 / ((n : ℝ) + 2) := by positivity
      linarith
  have hcb : closedBall (0 : ℂ) h ⊆ ball 0 1 := closedBall_subset_ball hh1
  have hψc : ContinuousOn ψ (closedBall 0 h) := hψ.continuousOn.mono hcb
  -- the annulus and its image
  set A : Set ℂ := closedBall 0 h \ ball 0 (h / 2)
  have hA : IsCompact A := (isCompact_closedBall 0 h).diff isOpen_ball
  have hAs : A ⊆ closedBall 0 h := sdiff_subset
  set K := ψ '' A
  have hK : IsCompact K := hA.image_of_continuousOn (hψc.mono hAs)
  have hAne : ∀ t ∈ A, t ≠ 0 := by
    rintro t ht rfl; exact ht.2 (mem_ball_self (by linarith))
  have hK0 : ∀ z ∈ K, z ≠ 0 := by
    rintro _ ⟨t, ht, rfl⟩; exact hne t (hcb (hAs ht)) (hAne t ht)
  have hrot : ∀ m : ℕ, ∀ t : ℂ, ‖ξ ^ m * t‖ = ‖t‖ := fun m t => by rw [norm_mul, norm_pow, hξ, one_pow, one_mul]
  have hrotA : ∀ m : ℕ, ∀ t ∈ A, ξ ^ m * t ∈ A := fun m t ht =>
    ⟨by have := ht.1; rw [mem_closedBall_zero_iff] at this ⊢; rwa [hrot],
      by have := ht.2; rw [mem_ball_zero_iff] at this ⊢; rwa [hrot]⟩
  have hKne : K.Nonempty := ⟨_, (h : ℂ), ⟨by simp [abs_of_pos hh0], by simp [abs_of_pos hh0]; linarith⟩, rfl⟩
  -- the whole closed disk goes into the hull
  have hDX : ψ '' closedBall 0 h ⊆ hull K := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases htA : t ∈ ball (0 : ℂ) (h / 2)
    · intro R C hC
      have hsub : closedBall (0 : ℂ) (h / 2) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
      refine norm_le_of_forall_mem_frontier_norm_le (f := fun t => R.eval (ψ t)) (U := ball 0 (h / 2)) isBounded_ball
        ((R.differentiable.comp_differentiableOn (hψ.mono hsub)).diffContOnCl_ball subset_rfl) (fun x hx => ?_)
        (subset_closure htA)
      rw [frontier_ball _ (by linarith : h / 2 ≠ 0), mem_sphere_zero_iff_norm] at hx
      exact hC _ ⟨x, ⟨by rw [mem_closedBall_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith⟩, rfl⟩
    · exact subset_hull K ⟨t, ⟨ht, htA⟩, rfl⟩
  have hbX : closedBall q ρ ⊆ hull K := closedBall_subset_hull hρ
    (hsh.trans ((image_mono ball_subset_closedBall).trans hDX))
  have h0X : (0 : ℂ) ∈ hull K := hDX ⟨0, mem_closedBall_self hh0.le, h0⟩
  have hqX : q ∈ hull K := hbX (mem_closedBall_self hρ.le)
  -- limits on K
  choose! τ hτ hτ' using (fun z (hz : z ∈ K) => hz : ∀ z ∈ K, ∃ t, t ∈ A ∧ ψ t = z)
  have hCC : ∀ z ∈ K, CC 𝒰 F z (ψ (ξ * τ z)) := fun z hz => by
    have := hlim (τ z) (hcb (hAs (hτ z hz))); rwa [hτ' z hz] at this
  have hval : ∀ t ∈ closedBall (0 : ℂ) h, ∀ w, Tendsto (fun n => F n (ψ t)) 𝒰 (𝓝 w) → w = ψ (ξ * t) := fun t ht w hw =>
    tendsto_nhds_unique hw ((hlim t (hcb ht)).pt tendsto_const_nhds)
  obtain ⟨G, hGK, hGa, hGu⟩ := approx_lim (𝒰 := 𝒰) (K := K) (g := fun z => ψ (ξ * τ z)) P fun η hη => by
    simpa only [hP] using CC.uniform hK hCC hη
  have hGt : ∀ z ∈ hull K, Tendsto (fun n => F n z) 𝒰 (𝓝 (G z)) := fun z hz => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hGu (ε / 2) (by linarith)] with n hn
    rw [dist_eq_norm_sub, hP]; linarith [hn z hz]
  have hGψ : ∀ t ∈ closedBall (0 : ℂ) h, G (ψ t) = ψ (ξ * t) := fun t ht => hval t ht _ (hGt _ (hDX ⟨t, ht, rfl⟩))
  have hGmK : MapsTo G K K := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hGψ t (hAs ht)]; exact ⟨_, by simpa using hrotA 1 t ht, rfl⟩
  have hGm := hGa.mapsTo hK hGmK
  have hG0 : G 0 = 0 := tendsto_nhds_unique (hGt 0 h0X) (by simp only [hF0]; exact tendsto_const_nhds)
  have hX := isCompact_hull hK
  have hGq : G q = q := by
    have h1 : ∀ᶠ n in (𝒰 : Filter ℕ), x n ∈ closedBall q ρ := hx.eventually_mem (closedBall_mem_nhds q hρ)
    have h2 : Tendsto (fun n => G (x n)) 𝒰 (𝓝 (G q)) :=
      (hGa.continuousOn.continuousAt (mem_of_superset (closedBall_mem_nhds q hρ) hbX)).tendsto.comp hx
    refine tendsto_nhds_unique (tendsto_of_tendsto_of_dist h2 ?_) hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h1, hGu (ε / 2) (by linarith)] with n hn hn'
    have := hn' _ (hbX hn)
    rw [← hP, hfix, norm_sub_rev] at this
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_eq_norm_sub]; linarith
  have hGiter : ∀ m : ℕ, ∀ t ∈ closedBall (0 : ℂ) h, G^[m] (ψ t) = ψ (ξ ^ m * t) := fun m t ht => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hGψ _ (by rw [mem_closedBall_zero_iff] at ht ⊢; rwa [hrot]), pow_succ']
      ring_nf
  -- the quotient
  let κ : ℕ → ℂ[X] := fun n => (P n).divX
  have hκ : ∀ n z, (κ n).eval z * z = F n z := fun n z => by
    have h1 := congrArg (Polynomial.eval z) (Polynomial.divX_mul_X_add (P n))
    have h2 : (P n).coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, ← hP, hF0]
    rw [hP]; simpa [h2] using h1
  have hκ0 : ∀ n, (κ n).eval 0 = deriv (F n) 0 := fun n => by
    have h1 : F n = fun z => (κ n).eval z * z := funext fun z => (hκ n z).symm
    have h2 : HasDerivAt (fun z => (κ n).eval z * z) ((κ n).derivative.eval 0 * 0 + (κ n).eval 0 * 1) 0 :=
      ((κ n).hasDerivAt 0).mul (hasDerivAt_id' 0)
    rw [h1, h2.deriv]; ring
  have hκCC : ∀ z ∈ K, CC 𝒰 (fun n z => (κ n).eval z) z (ψ (ξ * τ z) / z) := fun z hz => by
    have h1 : Tendsto (fun x : ℕ × ℂ => F x.1 x.2 / x.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 z) (𝓝 (ψ (ξ * τ z) / z)) :=
      Tendsto.div (hCC z hz) tendsto_snd (hK0 z hz)
    refine h1.congr' ?_
    have h2 : ∀ᶠ x : ℕ × ℂ in (𝒰 : Filter ℕ) ×ˢ 𝓝 z, x.2 ≠ 0 :=
      tendsto_snd.eventually (isOpen_ne.mem_nhds (hK0 z hz))
    filter_upwards [h2] with x hx
    rw [← hκ, mul_div_cancel_right₀ _ hx]
  obtain ⟨k, -, hka, hku⟩ := approx_lim (𝒰 := 𝒰) (K := K) (g := fun z => ψ (ξ * τ z) / z) κ
    fun η hη => CC.uniform hK hκCC hη
  have hkt : ∀ z ∈ hull K, Tendsto (fun n => (κ n).eval z) 𝒰 (𝓝 (k z)) := fun z hz => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hku (ε / 2) (by linarith)] with n hn
    rw [dist_eq_norm_sub]; linarith [hn z hz]
  have hkG : ∀ z ∈ hull K, k z * z = G z := fun z hz =>
    tendsto_nhds_unique (((hkt z hz).mul_const z).congr fun n => hκ n z) (hGt z hz)
  have hk0 : k 0 = ξ := tendsto_nhds_unique (hkt 0 h0X) (by simpa only [hκ0] using hd)
  have hkq : k q = 1 := mul_right_cancel₀ hq (by rw [hkG q hqX, hGq, one_mul])
  -- iterates close to the identity
  have hω : ∀ η > 0, ∃ m : ℕ, 0 < m ∧ ∀ z ∈ K, ‖G^[m] z - z‖ ≤ η := fun η hη => by
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall 0 h).uniformContinuousOn_of_continuous hψc) η hη
    obtain ⟨m, hm, hm'⟩ := GeneralMultibrot.ElementarySchottkyConsequences.exists_pow_near hξ hδ
    refine ⟨m, hm, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht' := hAs ht
    rw [hGiter m t ht', ← dist_eq_norm_sub]
    refine (hu _ (hAs (hrotA m t ht)) _ ht' ?_).le
    rw [mem_closedBall_zero_iff] at ht'
    rw [dist_eq_norm_sub, show ξ ^ m * t - t = -((1 - ξ ^ m) * t) by ring, norm_neg, norm_mul]
    nlinarith [norm_nonneg (1 - ξ ^ m), norm_nonneg t]
  have hωX : ∀ m : ℕ, ∀ η, (∀ z ∈ K, ‖G^[m] z - z‖ ≤ η) → ∀ z ∈ hull K, ‖G^[m] z - z‖ ≤ η := fun m η hm z hz => by
    refine Approx.le (g := fun z => G^[m] z - z) (fun e he => ?_) hm hz
    obtain ⟨R, hR⟩ := hGa.iterate hK hGm m e he
    exact ⟨R - Polynomial.X, fun w hw => by
      have := hR w hw
      rw [Polynomial.eval_sub, Polynomial.eval_X, sub_sub_sub_cancel_right]; exact this⟩
  have hGne : ∀ z ∈ hull K, z ≠ 0 → G z ≠ 0 := fun z hz hz0 h1 => by
    obtain ⟨m, hm, hm'⟩ := hω (‖z‖ / 2) (by have := norm_pos_iff.2 hz0; linarith)
    have h2 := hωX m _ hm' z hz
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Function.iterate_succ_apply, h1, Function.iterate_fixed hG0, zero_sub, norm_neg] at h2
    have := norm_pos_iff.2 hz0; linarith
  have hkne : ∀ z ∈ hull K, k z ≠ 0 := fun z hz h1 => by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hk0] at h1; rw [h1, norm_zero] at hξ; exact zero_ne_one hξ
    · exact hGne z hz hz0 (by rw [← hkG z hz, h1, zero_mul])
  obtain ⟨L, hLc, hL⟩ := approx_log hK hka hkne
  have hGj : ∀ j : ℕ, MapsTo G^[j] (hull K) (hull K) := fun j => hGm.iterate j
  -- the telescoping product
  let kk : ℕ → ℂ → ℂ := fun m z => ∏ j ∈ Finset.range m, k (G^[j] z)
  have hkka : ∀ m, Approx (hull K) (kk m) := fun m => by
    induction m with
    | zero => simpa [kk] using approx_poly (hull K) (1 : ℂ[X])
    | succ m ih =>
      simp only [kk, Finset.prod_range_succ]
      exact ih.mul hX (hka.comp hX (hGa.iterate hK hGm m) (hGj m))
  have hkkG : ∀ m, ∀ z ∈ hull K, kk m z * z = G^[m] z := fun m z hz => by
    induction m with
    | zero => simp [kk]
    | succ m ih =>
      simp only [kk, Finset.prod_range_succ] at ih ⊢
      rw [mul_right_comm, ih, mul_comm, hkG _ (hGj m hz), Function.iterate_succ_apply']
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (hK0 w hw)
  -- the connected set
  set S := ψ '' closedBall 0 h ∪ closedBall q ρ
  have hSX : S ⊆ hull K := union_subset hDX hbX
  have hSc : IsPreconnected S := by
    obtain ⟨y, hy⟩ : (sphere q ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ.le
    exact IsPreconnected.union y (image_mono ball_subset_closedBall (hsh hy)) (sphere_subset_closedBall hy)
      ((convex_closedBall 0 h).isPreconnected.image _ hψc) (convex_closedBall q ρ).isPreconnected
  have h0S : (0 : ℂ) ∈ S := Or.inl ⟨0, mem_closedBall_self hh0.le, h0⟩
  have hqS : q ∈ S := Or.inr (mem_closedBall_self hρ.le)
  have hfinal : ∀ η > 0, ‖L 0 - L q‖ ≤ 3 * η := fun η hη => by
    set e := min η (1 / 2)
    have he : 0 < e := lt_min hη (by norm_num)
    obtain ⟨m, hm, hm'⟩ := hω (e * ‖w‖) (by positivity)
    have h1 : ∀ z ∈ hull K, ‖kk m z - 1‖ ≤ e := fun z hz => by
      refine Approx.le (g := fun z => kk m z - 1) (fun e' he' => ?_) (fun z hz => ?_) hz
      · obtain ⟨R, hR⟩ := hkka m e' he'
        exact ⟨R - 1, fun w hw => by simpa using hR w hw⟩
      · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (hK0 z hz)
        have h2 : (kk m z - 1) * z = G^[m] z - z := by rw [sub_mul, hkkG m z (subset_hull K hz), one_mul]
        have h3 := hm' z hz
        rw [← h2, norm_mul] at h3
        have h4 : ‖w‖ ≤ ‖z‖ := hmin hz
        by_contra hlt
        push Not at hlt
        nlinarith
    have he2 : e ≤ 1 / 2 := min_le_right _ _
    obtain ⟨hc1, hc2⟩ := log_near (hkka m).continuousOn fun z hz => (h1 z hz).trans_lt (by linarith)
    let Λ : ℂ → ℂ := fun z => ∑ j ∈ Finset.range m, L (G^[j] z)
    have hΛc : ContinuousOn Λ (hull K) := continuousOn_finsetSum _ fun j _ =>
      hLc.comp (hGa.iterate hK hGm j).continuousOn (hGj j)
    have hΛ : ∀ z ∈ hull K, exp (Λ z) = kk m z := fun z hz => by
      simp only [Λ, kk, exp_sum]
      exact Finset.prod_congr rfl fun j _ => hL _ (hGj j hz)
    have hT : MapsTo (fun z => Λ z - log (kk m z)) S (AddSubgroup.zmultiples (2 * π * I : ℂ)) := fun z hz => by
      have h2 : exp (Λ z - log (kk m z)) = 1 := by
        rw [exp_sub, hΛ z (hSX hz), hc2 z (hSX hz), div_self]
        rw [← hΛ z (hSX hz)]; exact exp_ne_zero _
      obtain ⟨j, hj⟩ := exp_eq_one_iff.1 h2
      exact ⟨j, by simp only [hj, zsmul_eq_mul]⟩
    have h3 : Λ 0 - log (kk m 0) = Λ q - log (kk m q) := hSc.constant_of_mapsTo ⟨NormedSpace.discreteTopology_zmultiples _⟩ ((hΛc.sub hc1).mono hSX) hT h0S hqS
    have hΛ0 : Λ 0 = m * L 0 := by simp [Λ, Function.iterate_fixed hG0]
    have hΛq : Λ q = m * L q := by simp [Λ, Function.iterate_fixed hGq]
    have h4 : ∀ z ∈ hull K, ‖log (kk m z)‖ ≤ 3 / 2 * e := fun z hz => by
      have h5 := norm_log_one_add_half_le_self (z := kk m z - 1) ((h1 z hz).trans he2)
      rw [add_sub_cancel] at h5
      linarith [h1 z hz]
    have h6 : (m : ℂ) * (L 0 - L q) = log (kk m 0) - log (kk m q) := by
      rw [hΛ0, hΛq] at h3; linear_combination h3
    have h7 := congrArg norm h6
    rw [norm_mul, Complex.norm_natCast] at h7
    have h8 := norm_sub_le (log (kk m 0)) (log (kk m q))
    have h9 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := h4 0 h0X
    have := h4 q hqX
    have h10 : e ≤ η := min_le_left _ _
    nlinarith [norm_nonneg (L 0 - L q)]
  have hLe : L 0 = L q := by
    by_contra hne
    have h1 := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have := hfinal (‖L 0 - L q‖ / 6) (by linarith)
    linarith
  exact hξ1 (by rw [← hk0, ← hkq, ← hL 0 h0X, ← hL q hqX, hLe])

end GeneralMultibrot.OffOneRotationArea

end

section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial

namespace GeneralMultibrot.OffOneRotationArea
variable {𝒰 : Ultrafilter ℕ}

/-! ## 3. The limit domain -/

/-- What the area argument uses of a cusp chart `ψ` at `e` of the plane punctured at `E`: it lifts disks, is a local
isometry from the punctured disk to the metric `lam`, and satisfies the bounds of [Jas26d, Lemmas 2.1(a), 2.3]. -/
structure Chart (E : Set ℂ) (lam : ℂ → ℝ) (Cu cl : ℝ → ℝ) (e : ℂ) (ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ (ball 0 1)
  zero : ψ 0 = e
  avoid : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → ψ t ∉ E
  lift : ∀ (z : ℂ) (r : ℝ), ball z r ⊆ Eᶜ → ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → ψ t ∈ ball z r →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z r) ∧ g (ψ t) = t ∧ ∀ w ∈ ball z r, g w ∈ ball (0 : ℂ) 1 ∧ ψ (g w) = w
  metric : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → lam (ψ t) * (‖t‖ * Real.log (1 / ‖t‖) * ‖deriv ψ t‖) = 1
  upper : ∀ a < 1, ∀ t : ℂ, ‖t‖ ≤ a → ∀ e' ∈ E, e' ≠ e → ‖ψ t - e‖ ≤ Cu a * ‖e' - e‖
  lower : ∀ a < 1, ∀ t : ℂ, ‖t‖ ≤ a → ∀ e' ∈ E, e' ≠ e → cl a * ‖e - e'‖ ≤ ‖ψ t - e'‖
  der : ∀ s : ℝ, (∀ e' ∈ E, e' ≠ e → s ≤ ‖e' - e‖) → s ≤ ‖deriv ψ 0‖

/-- A sequence of counterexamples to Proposition 4.1 after Steps 1 and 2 of its proof, in the units in which a closest
pair of the cycle is `0, 1`: `Q n` is the polynomial, `b n l` the point `P^l` of the cycle counted from the one at `0`. -/
structure Seq (𝒰 : Ultrafilter ℕ) (ξ : ℂ) (η : ℝ) (Cu cl : ℝ → ℝ) (p : ℕ → ℕ) (E : ℕ → Set ℂ) (b : ℕ → ℕ → ℂ)
    (Q : ℕ → ℂ → ℂ) (ψ : ℕ → ℕ → ℂ → ℂ) (lam : ℕ → ℂ → ℝ) : Prop where
  xi_norm : ‖ξ‖ = 1
  xi_ne : ξ ≠ 1
  eta_pos : 0 < η
  cl_pos : ∀ a < 1, 0 < cl a
  p_pos : ∀ n, 0 < p n
  fin : ∀ n, (E n).Finite
  poly : ∀ n, ∃ P : ℂ[X], ∀ z, (Q n)^[p n] z = P.eval z
  Qd : ∀ n, Differentiable ℂ (Q n)
  b_zero : ∀ n, b n 0 = 0
  b_one : ∀ n, ∃ k, b n k = 1
  b_mem : ∀ n i, b n i ∈ E n
  fix : ∀ n i, (Q n)^[p n] (b n i) = b n i
  sep : ∀ n i, ∀ e ∈ E n, e ≠ b n i → η ≤ ‖e - b n i‖
  ne : ∀ n i, 0 < i → i < p n → b n i ≠ 0
  psi_per : ∀ n, ψ n (p n) = ψ n 0
  chart : ∀ n i, Chart (E n) (lam n) Cu cl (b n i) (ψ n i)
  rot : ∀ a < (1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in (𝒰 : Filter ℕ), ∀ l ≤ p n, ∃ (Φ : ℂ → ℂ) (ζ : ℂ),
    DifferentiableOn ℂ Φ (ball 0 a) ∧ ‖ζ‖ = 1 ∧ (l = p n → ‖ζ - ξ‖ ≤ ε) ∧ ∀ t ∈ ball (0 : ℂ) a,
      ‖Φ t‖ < 1 ∧ (t ≠ 0 → Φ t ≠ 0) ∧ (Q n)^[l] (ψ n 0 t) = ψ n l (Φ t) ∧ ‖Φ t - ζ * t‖ ≤ ε ∧ ‖deriv Φ t - ζ‖ ≤ ε
  area : ∀ n, ∫⁻ z in (E n)ᶜ, ENNReal.ofReal (lam n z ^ 2) ≤ ENNReal.ofReal (4 * π * p n)

/-- The punctured unit disk. -/
noncomputable def Dst : Set ℂ := ball 0 1 \ {0}

lemma isOpen_Dst : IsOpen Dst := isOpen_ball.sdiff isClosed_singleton

lemma punctured_preconnected (c : ℂ) {r : ℝ} (hr : 0 < r) : IsPreconnected (ball c r \ {c}) := by
  have h1 : ball c r \ {c} = (fun s => c + exp s) '' {s | s.re < Real.log r} := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      have h2 : z - c ≠ 0 := sub_ne_zero.2 hz'
      refine ⟨log (z - c), ?_, by simp only [exp_log h2]; ring⟩
      rw [mem_ball_iff_norm] at hz
      change (log (z - c)).re < _
      rw [log_re]; exact Real.log_lt_log (norm_pos_iff.2 h2) hz
    · rintro ⟨s, hs, rfl⟩
      refine ⟨?_, fun h => exp_ne_zero s (by simpa using h)⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_exp]
      exact (Real.lt_log_iff_exp_lt hr).1 hs
  rw [h1]
  exact ((convex_halfSpace_re_lt _).isPreconnected).image _ (by fun_prop)

lemma cc_of {g : ℕ → ℂ → ℂ} {z w : ℂ} (h : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ x ∈ ball z δ, g n x ∈ ball w ε) :
    CC 𝒰 g z w := by
  rw [CC, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := h ε hε
  filter_upwards [h1.prod_mk (ball_mem_nhds z hδ)] with x hx using hx.1 _ hx.2

lemma not_const {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hd : deriv f 0 ≠ 0) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) :
    ¬ ∀ᶠ z in 𝓝 t, f z = f t := fun h => by
  have h1 := (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := f t)) (convex_ball 0 1).isPreconnected ht h
  have h2 : f =ᶠ[𝓝 0] fun _ => f t := h1.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)
  exact hd (by rw [h2.deriv_eq, deriv_const])

lemma image_open {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hd : deriv f 0 ≠ 0) {s : Set ℂ} (hs : IsOpen s)
    (h : s ⊆ ball 0 1) : IsOpen (f '' s) := by
  rcases (hf.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball 0 1).isPreconnected with ⟨w, hw⟩ | h'
  · exfalso
    refine not_const hf hd (mem_ball_self one_pos) ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [hw z hz, hw 0 (mem_ball_self one_pos)]
  · exact h' s h hs

section
variable {ξ : ℂ} {η : ℝ} {Cu cl : ℝ → ℝ} {p : ℕ → ℕ} {E : ℕ → Set ℂ} {b : ℕ → ℕ → ℂ}
  {Q : ℕ → ℂ → ℂ} {ψ : ℕ → ℕ → ℂ → ℂ} {lam : ℕ → ℂ → ℝ}

/-- Limits of the charts at points of the cycle that stay bounded. -/
lemma Seq.chart_limit (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (i : ℕ → ℕ) {B : ℝ}
    (hB : ∀ᶠ n in (𝒰 : Filter ℕ), ‖b n (i n)‖ ≤ B) : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
      (∀ t ∈ ball (0 : ℂ) 1, CC 𝒰 (fun n => ψ n (i n)) t (f t)) ∧
      (∀ t ∈ ball (0 : ℂ) 1, CC 𝒰 (fun n => deriv (ψ n (i n))) t (deriv f t)) ∧
      Tendsto (fun n => b n (i n)) 𝒰 (𝓝 (f 0)) ∧ deriv f 0 ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → f t ≠ f 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsp : ∀ n, ∃ e ∈ E n, e ≠ b n (i n) ∧ ‖e - b n (i n)‖ ≤ max 1 ‖b n (i n)‖ := fun n => by
    obtain ⟨k, hk⟩ := H.b_one n
    by_cases h : b n (i n) = 0
    · exact ⟨1, hk ▸ H.b_mem n k, by rw [h]; exact one_ne_zero, by simp [h]⟩
    · exact ⟨0, H.b_zero n ▸ H.b_mem n 0, Ne.symm h, by simp⟩
  obtain ⟨f, hf, h1, h2⟩ := exists_limit (𝒰 := 𝒰) (g := fun n => ψ n (i n)) isOpen_ball (fun n => (H.chart n _).diff)
    fun z hz => by
      rw [mem_ball_zero_iff] at hz
      refine ⟨(1 - ‖z‖) / 2, by linarith, B + |Cu ((1 + ‖z‖) / 2)| * max 1 B, hB.mono fun n hn w hw => ?_⟩
      obtain ⟨e, he, hne, hle⟩ := hsp n
      have h3 : ‖w‖ ≤ (1 + ‖z‖) / 2 := by
        rw [mem_ball_iff_norm] at hw
        have := norm_add_le (w - z) z
        rw [sub_add_cancel] at this; linarith
      have h4 := (H.chart n (i n)).upper _ (by linarith) w h3 e he hne
      have h5 : Cu ((1 + ‖z‖) / 2) * ‖e - b n (i n)‖ ≤ |Cu ((1 + ‖z‖) / 2)| * max 1 B := by
        gcongr
        · exact le_abs_self _
        · exact hle.trans (max_le_max le_rfl hn)
      have h6 := norm_add_le (ψ n (i n) w - b n (i n)) (b n (i n))
      rw [sub_add_cancel] at h6; linarith
  have h3 : Tendsto (fun n => b n (i n)) 𝒰 (𝓝 (f 0)) :=
    ((h1 0 h0).pt tendsto_const_nhds).congr fun n => (H.chart n _).zero
  have h4 : η ≤ ‖deriv f 0‖ := ge_of_tendsto ((h2 0 h0).pt tendsto_const_nhds).norm
    (Eventually.of_forall fun n => (H.chart n _).der η (H.sep n (i n)))
  have h5 : deriv f 0 ≠ 0 := norm_pos_iff.1 (H.eta_pos.trans_le h4)
  refine ⟨f, hf, h1, h2, h3, h5, fun t ht ht0 he => ?_⟩
  have h6 : 0 < ‖t‖ := norm_pos_iff.2 ht0
  rw [mem_ball_zero_iff] at ht
  have hr : 0 < min ‖t‖ (1 - ‖t‖) := lt_min h6 (by linarith)
  have hs : ball t (min ‖t‖ (1 - ‖t‖)) ⊆ ball 0 1 := fun x hx => by
    rw [mem_ball_iff_norm] at hx
    have := norm_add_le (x - t) t
    rw [sub_add_cancel] at this
    rw [mem_ball_zero_iff]; linarith [min_le_right ‖t‖ (1 - ‖t‖)]
  obtain ⟨δ, hδ, h7⟩ := hit hr (fun n => (H.chart n (i n)).diff.mono hs) (hf.mono hs) (fun z hz => h1 z (hs hz))
    (not_const hf h5 (by rwa [mem_ball_zero_iff]))
  obtain ⟨n, h8, h9⟩ := (h7.and (h3.eventually_mem (ball_mem_nhds _ hδ))).exists
  rw [← he] at h9
  obtain ⟨x, hx, hx'⟩ := h8 h9
  refine (H.chart n (i n)).avoid x (hs hx) ?_ (hx' ▸ H.b_mem n _)
  rintro rfl
  rw [mem_ball_iff_norm, zero_sub, norm_neg] at hx
  exact absurd (min_le_left ‖t‖ (1 - ‖t‖)) (not_le.2 hx)

/-- The limit chart at `0` and its properties; `f '' Dst` is the domain `Ω` of the paper. -/
structure Lim (𝒰 : Ultrafilter ℕ) (ψ : ℕ → ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f (ball 0 1)
  cc : ∀ t ∈ ball (0 : ℂ) 1, CC 𝒰 (fun n => ψ n 0) t (f t)
  cc' : ∀ t ∈ ball (0 : ℂ) 1, CC 𝒰 (fun n => deriv (ψ n 0)) t (deriv f t)
  zero : f 0 = 0
  der : deriv f 0 ≠ 0
  ne : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → f t ≠ 0

lemma Seq.exists_lim (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) : ∃ f, Lim 𝒰 ψ f := by
  obtain ⟨f, h1, h2, h3, h4, h5, h6⟩ := H.chart_limit (fun _ => 0) (B := 0) (Eventually.of_forall fun n => by simp [H.b_zero])
  have h7 : f 0 = 0 := tendsto_nhds_unique h4 (by simp only [H.b_zero]; exact tendsto_const_nhds)
  exact ⟨f, h1, h2, h3, h7, h5, fun t ht h0 => h7 ▸ h6 t ht h0⟩

variable {f : ℂ → ℂ}

/-- Points near `f t₀` are `ψ n 0 t` with `t` near `t₀`. -/
lemma Seq.near (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {t₀ : ℂ} (ht : t₀ ∈ ball (0 : ℂ) 1) {r : ℝ}
    (hr : 0 < r) : ∃ δ > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ x ∈ ball (f t₀) δ, ∃ t ∈ ball t₀ r ∩ ball 0 1, ψ n 0 t = x := by
  rw [mem_ball_zero_iff] at ht
  have hr' : 0 < min r (1 - ‖t₀‖) := lt_min hr (by linarith)
  have hs : ball t₀ (min r (1 - ‖t₀‖)) ⊆ ball 0 1 := fun x hx => by
    rw [mem_ball_iff_norm] at hx
    have := norm_add_le (x - t₀) t₀
    rw [sub_add_cancel] at this
    rw [mem_ball_zero_iff]; linarith [min_le_right r (1 - ‖t₀‖)]
  obtain ⟨δ, hδ, h⟩ := hit hr' (fun n => (H.chart n 0).diff.mono hs) (L.diff.mono hs) (fun z hz => L.cc z (hs hz))
    (not_const L.diff L.der (by rwa [mem_ball_zero_iff]))
  refine ⟨δ, hδ, h.mono fun n hn x hx => ?_⟩
  obtain ⟨t, h1, h2⟩ := hn hx
  exact ⟨t, ⟨ball_subset_ball (min_le_left _ _) h1, hs h1⟩, h2⟩

/-- The limit of the return: `G (f t) = f (ξ t)`. -/
lemma Seq.ret (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {t₀ : ℂ} (ht : t₀ ∈ ball (0 : ℂ) 1) :
    CC 𝒰 (fun n => (Q n)^[p n]) (f t₀) (f (ξ * t₀)) := by
  have hx : ξ * t₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at ht ⊢; rwa [norm_mul, H.xi_norm, one_mul]
  refine cc_of fun ε hε => ?_
  obtain ⟨r, hr, h1⟩ := (L.cc _ hx).eventually (ball_mem_nhds _ hε)
  have ht' := mem_ball_zero_iff.1 ht
  obtain ⟨δ, hδ, h2⟩ := H.near L ht (r := min (r / 4) ((1 - ‖t₀‖) / 2)) (lt_min (by linarith) (by linarith))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1, h2, H.rot ((1 + ‖t₀‖) / 2) (by linarith) (r / 4) (by linarith)] with n hn1 hn2 hn3 x hx
  obtain ⟨t, ⟨h3, -⟩, rfl⟩ := hn2 x hx
  obtain ⟨Φ, ζ, -, hζ, hζ', h4⟩ := hn3 (p n) le_rfl
  rw [mem_ball_iff_norm] at h3
  have h3a := h3.trans_le (min_le_left _ _)
  have h3b := h3.trans_le (min_le_right _ _)
  have h5 : ‖t‖ < (1 + ‖t₀‖) / 2 := by
    have := norm_add_le (t - t₀) t₀
    rw [sub_add_cancel] at this; linarith
  obtain ⟨-, -, h6, h7, -⟩ := h4 t (mem_ball_zero_iff.2 h5)
  simp only [h6, H.psi_per]
  refine hn1 _ (mem_ball_iff_norm.2 ?_)
  have h8 : Φ t - ξ * t₀ = (Φ t - ζ * t) + (ζ - ξ) * t + ξ * (t - t₀) := by ring
  rw [h8]
  refine (norm_add₃_le).trans_lt ?_
  rw [norm_mul, norm_mul, H.xi_norm, one_mul]
  have h9 := hζ' rfl
  have h10 : ‖ζ - ξ‖ * ‖t‖ ≤ r / 4 * 1 := by gcongr; linarith
  linarith

lemma Seq.deriv_ret (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) :
    Tendsto (fun n => deriv ((Q n)^[p n]) 0) 𝒰 (𝓝 ξ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [H.rot (1 / 2) (by norm_num) (ε / 3) (by linarith)] with n hn
  obtain ⟨Φ, ζ, hΦ, hζ, hζ', h4⟩ := hn (p n) le_rfl
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  have hψ0 := (H.chart n 0).zero
  rw [H.b_zero] at hψ0
  have h1 := h4 0 h0
  have hF0 : (Q n)^[p n] 0 = 0 := by simpa [H.b_zero] using H.fix n 0
  have hΦ0 : Φ 0 = 0 := by
    by_contra hne
    have h2 := (H.chart n 0).avoid (Φ 0) (mem_ball_zero_iff.2 h1.1) hne
    rw [← H.psi_per, ← h1.2.2.1, hψ0, hF0] at h2
    exact h2 (H.b_zero n ▸ H.b_mem n 0)
  have hψd : HasDerivAt (ψ n 0) (deriv (ψ n 0) 0) 0 :=
    ((H.chart n 0).diff.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have hΦd : HasDerivAt Φ (deriv Φ 0) 0 := (hΦ.differentiableAt (ball_mem_nhds 0 (by norm_num))).hasDerivAt
  have hFd : HasDerivAt (Q n)^[p n] (deriv ((Q n)^[p n]) 0) (ψ n 0 0) := by
    rw [hψ0]; exact ((H.Qd n).iterate (p n)).differentiableAt.hasDerivAt
  have h5 := hFd.comp 0 hψd
  have h6 : HasDerivAt (ψ n 0 ∘ Φ) (deriv (ψ n 0) 0 * deriv Φ 0) 0 := by
    have : HasDerivAt (ψ n 0) (deriv (ψ n 0) 0) (Φ 0) := by rwa [hΦ0]
    exact this.comp 0 hΦd
  have h7 : (Q n)^[p n] ∘ ψ n 0 =ᶠ[𝓝 0] ψ n 0 ∘ Φ := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have := (h4 t ht).2.2.1
    rwa [H.psi_per] at this
  have h8 := h5.unique (h6.congr_of_eventuallyEq h7)
  have h9 : deriv (ψ n 0) 0 ≠ 0 := norm_pos_iff.1 (H.eta_pos.trans_le ((H.chart n 0).der η (H.sep n 0)))
  have h10 : deriv ((Q n)^[p n]) 0 = deriv Φ 0 := mul_right_cancel₀ h9 (by rw [h8, mul_comm])
  rw [h10, dist_eq_norm_sub]
  calc ‖deriv Φ 0 - ξ‖ = ‖(deriv Φ 0 - ζ) + (ζ - ξ)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith [h1.2.2.2.2, hζ' rfl]

/-- No fixed point of the return other than `0` in the filled domain. -/
lemma Seq.no_circle (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {i : ℕ → ℕ} {q : ℂ} (hq : q ≠ 0)
    (hx : Tendsto (fun n => b n (i n)) 𝒰 (𝓝 q)) {ρ : ℝ} (hρ : 0 < ρ) (hs : sphere q ρ ⊆ f '' Dst) : False :=
  no_second_fixed H.poly (fun n => by simpa [H.b_zero] using H.fix n 0) H.deriv_ret H.xi_norm H.xi_ne L.diff L.zero L.ne
    (fun _ ht => H.ret L ht) hq hρ (hs.trans (image_mono sdiff_subset)) hx fun n => H.fix n _

/-- Values of the limit chart are not limits of points of `E n`. -/
lemma Seq.away (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {z : ℂ} (hz : z ∈ f '' Dst) :
    ∃ r > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ball z r ⊆ (E n)ᶜ := by
  obtain ⟨t, ⟨ht, ht0⟩, rfl⟩ := hz
  obtain ⟨δ, hδ, h⟩ := H.near L ht (norm_pos_iff.2 ht0)
  refine ⟨δ, hδ, h.mono fun n hn x hx => ?_⟩
  obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := hn x hx
  refine (H.chart n 0).avoid s h2 ?_
  rintro rfl
  simp [mem_ball_iff_norm] at h1

/-- The domain is relatively closed in the set of points away from `E n`: lifting of disks. -/
lemma Seq.closed (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {z₀ z₁ : ℂ} {r : ℝ}
    (hE : ∀ᶠ n in (𝒰 : Filter ℕ), ball z₀ r ⊆ (E n)ᶜ) (hz : z₁ ∈ ball z₀ r) (h1 : z₁ ∈ f '' Dst) : z₀ ∈ f '' Dst := by
  have hr : 0 < r := nonempty_ball.1 ⟨_, hz⟩
  obtain ⟨t₁, ⟨ht, ht0⟩, rfl⟩ := h1
  have ht' := mem_ball_zero_iff.1 ht
  have ht0' : 0 < ‖t₁‖ := norm_pos_iff.2 ht0
  set a := (1 + ‖t₁‖) / 2
  obtain ⟨δ, hδ, h2⟩ := H.near L ht (r := min ‖t₁‖ ((1 - ‖t₁‖) / 2)) (lt_min ht0' (by linarith))
  have h3 : ∀ᶠ n in (𝒰 : Filter ℕ), ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z₀ r) ∧ ‖g (f t₁)‖ ≤ a ∧
      ∀ w ∈ ball z₀ r, g w ∈ ball (0 : ℂ) 1 ∧ ψ n 0 (g w) = w := by
    filter_upwards [hE, h2] with n hn hn2
    obtain ⟨t, ⟨h4, h5⟩, h6⟩ := hn2 _ (mem_ball_self hδ)
    rw [mem_ball_iff_norm] at h4
    have h4a := h4.trans_le (min_le_left _ _)
    have h4b := h4.trans_le (min_le_right _ _)
    obtain ⟨g, hg, hg1, hg2⟩ := (H.chart n 0).lift z₀ r hn t h5 (by
      rintro rfl; rw [zero_sub, norm_neg] at h4a; exact lt_irrefl _ h4a) (by rwa [h6])
    refine ⟨g, hg, ?_, hg2⟩
    rw [← h6, hg1]
    have := norm_add_le (t - t₁) t₁
    rw [sub_add_cancel] at this
    simp only [a]; linarith
  classical
  let g : ℕ → ℂ → ℂ := fun n => if h : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z₀ r) ∧ ‖g (f t₁)‖ ≤ a ∧
      ∀ w ∈ ball z₀ r, g w ∈ ball (0 : ℂ) 1 ∧ ψ n 0 (g w) = w then h.choose else 0
  have hg : ∀ᶠ n in (𝒰 : Filter ℕ), DifferentiableOn ℂ (g n) (ball z₀ r) ∧ ‖g n (f t₁)‖ ≤ a ∧
      ∀ w ∈ ball z₀ r, g n w ∈ ball (0 : ℂ) 1 ∧ ψ n 0 (g n w) = w := h3.mono fun n hn => by
    simp only [g, dite_eq_left hn]; exact hn.choose_spec
  have hgd : ∀ n, DifferentiableOn ℂ (g n) (ball z₀ r) := fun n => by
    by_cases h : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z₀ r) ∧ ‖g (f t₁)‖ ≤ a ∧
      ∀ w ∈ ball z₀ r, g w ∈ ball (0 : ℂ) 1 ∧ ψ n 0 (g w) = w
    · simp only [g, dite_eq_left h]; exact h.choose_spec.1
    · simp only [g, dite_eq_right h]; exact differentiableOn_const 0
  obtain ⟨G, hG, hc, -⟩ := exists_limit (𝒰 := 𝒰) isOpen_ball hgd fun z hz => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
    exact ⟨ε, hε, 1, hg.mono fun n hn w hw => (mem_ball_zero_iff.1 (hn.2.2 w (hb hw)).1).le⟩
  have hG1 : ∀ w ∈ ball z₀ r, ‖G w‖ ≤ 1 := fun w hw => le_of_tendsto ((hc w hw).pt tendsto_const_nhds).norm
    (hg.mono fun n hn => (mem_ball_zero_iff.1 (hn.2.2 w hw).1).le)
  have hz0 : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hG2 : ‖G z₀‖ < 1 := by
    refine lt_of_le_of_ne (hG1 _ hz0) fun he => ?_
    have h5 := norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball z₀ r).isPreconnected isOpen_ball hG hz0
      (fun w hw => by simpa [he] using hG1 w hw) hz
    have h6 : ‖G (f t₁)‖ ≤ a := le_of_tendsto ((hc _ hz).pt tendsto_const_nhds).norm (hg.mono fun n hn => hn.2.1)
    simp only [Function.comp_apply, Function.const_apply, he] at h5
    rw [h5] at h6; simp only [a] at h6; linarith
  have h7 : f (G z₀) = z₀ := by
    refine tendsto_nhds_unique ((L.cc _ (mem_ball_zero_iff.2 hG2)).pt ((hc _ hz0).pt tendsto_const_nhds)) ?_
    exact tendsto_const_nhds.congr' (hg.mono fun n hn => (hn.2.2 _ hz0).2.symm)
  refine ⟨G z₀, ⟨mem_ball_zero_iff.2 hG2, fun h0 => ?_⟩, h7⟩
  rw [mem_singleton_iff] at h0
  rw [h0, L.zero] at h7
  obtain ⟨n, hn⟩ := hE.exists
  exact hn hz0 (h7 ▸ H.b_zero n ▸ H.b_mem n 0)

lemma Lim.isOpen (L : Lim 𝒰 ψ f) : IsOpen (f '' Dst) := image_open L.diff L.der isOpen_Dst sdiff_subset

lemma Seq.subset (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {V : Set ℂ} (hV : IsPreconnected V)
    (hE : ∀ z ∈ V, ∃ r > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ball z r ⊆ (E n)ᶜ) (h : (V ∩ f '' Dst).Nonempty) : V ⊆ f '' Dst := by
  refine hV.subset_of_closure_inter_subset L.isOpen h fun z hz => ?_
  obtain ⟨r, hr, h1⟩ := hE z hz.2
  obtain ⟨y, hy, hy'⟩ := Metric.mem_closure_iff.1 hz.1 r hr
  exact H.closed L h1 (by rwa [mem_ball, dist_comm]) hy

/-- **Disjointness**, [Jas26d, proof of Prop 4.1, Step 4]: a cusp at another point of the cycle does not reach `Ω`. -/
lemma Seq.no_other (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {i : ℕ → ℕ} {w : ℕ → ℂ} {s y : ℂ}
    (hi : ∀ᶠ n in (𝒰 : Filter ℕ), 0 < i n ∧ i n < p n) (hs : s ∈ Dst) (hw : Tendsto w 𝒰 (𝓝 s))
    (hy : Tendsto (fun n => ψ n (i n) (w n)) 𝒰 (𝓝 y)) (hyΩ : y ∈ f '' Dst) : False := by
  obtain ⟨hs1, hs0⟩ := hs
  have hs1' := mem_ball_zero_iff.1 hs1
  have hcl := H.cl_pos ((1 + ‖s‖) / 2) (by linarith)
  have hB : ∀ᶠ n in (𝒰 : Filter ℕ), ‖b n (i n)‖ ≤ (‖y‖ + 1) / cl ((1 + ‖s‖) / 2) := by
    filter_upwards [hi, hw.norm.eventually_lt_const (by linarith : ‖s‖ < (1 + ‖s‖) / 2),
      hy.norm.eventually_lt_const (by linarith : ‖y‖ < ‖y‖ + 1)] with n h1 h2 h3
    have h4 := (H.chart n (i n)).lower _ (by linarith) (w n) h2.le 0 (H.b_zero n ▸ H.b_mem n 0)
      (H.ne n _ h1.1 h1.2).symm
    rw [sub_zero, sub_zero] at h4
    rw [le_div_iff₀ hcl]; linarith
  obtain ⟨g, hg, hc, -, hb, hd, hne⟩ := H.chart_limit i hB
  have hgy : g s = y := tendsto_nhds_unique ((hc s hs1).pt hw) hy
  have hq : g 0 ≠ 0 := by
    have : η ≤ ‖g 0‖ := ge_of_tendsto hb.norm (hi.mono fun n hn => by
      have := H.sep n 0 _ (H.b_mem n (i n)) (by rw [H.b_zero]; exact H.ne n _ hn.1 hn.2)
      rwa [H.b_zero, sub_zero] at this)
    exact norm_pos_iff.1 (H.eta_pos.trans_le this)
  have hV : g '' Dst ⊆ f '' Dst := by
    refine H.subset L ((punctured_preconnected 0 one_pos).image g (hg.continuousOn.mono sdiff_subset)) ?_
      ⟨y, ⟨s, ⟨hs1, hs0⟩, hgy⟩, hyΩ⟩
    rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
    have ht' := mem_ball_zero_iff.1 ht
    have hcl' := H.cl_pos ‖t‖ ht'
    have hη := H.eta_pos
    have hpos : 0 < ‖g t - g 0‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne t ht ht0))
    refine ⟨min (cl ‖t‖ * η / 2) (‖g t - g 0‖ / 2), lt_min (by positivity) (by positivity), ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 ((hc t ht).pt tendsto_const_nhds) (cl ‖t‖ * η / 2) (by positivity),
      Metric.tendsto_nhds.1 hb (‖g t - g 0‖ / 2) (by positivity)] with n h1 h2 x hx hxE
    rw [dist_eq_norm_sub] at h1 h2
    rw [mem_ball_iff_norm'] at hx
    by_cases hxb : x = b n (i n)
    · have h3 := norm_add_le (g t - x) (x - g 0)
      rw [sub_add_sub_cancel] at h3
      rw [← hxb] at h2
      linarith [min_le_right (cl ‖t‖ * η / 2) (‖g t - g 0‖ / 2)]
    · have h3 := (H.chart n (i n)).lower _ ht' t le_rfl x hxE hxb
      have h4 := H.sep n (i n) x hxE hxb
      rw [norm_sub_rev] at h4
      have h5 := norm_add_le (ψ n (i n) t - g t) (g t - x)
      rw [sub_add_sub_cancel] at h5
      have h6 : cl ‖t‖ * η ≤ cl ‖t‖ * ‖b n (i n) - x‖ := by gcongr
      linarith [min_le_left (cl ‖t‖ * η / 2) (‖g t - g 0‖ / 2)]
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (image_open hg hd isOpen_ball subset_rfl) (g 0)
    ⟨0, mem_ball_self one_pos, rfl⟩
  refine H.no_circle L hq hb (ρ := δ / 2) (by linarith) fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := h1 (by rw [mem_ball, mem_sphere.1 hx]; linarith)
  refine hV ⟨t, ⟨ht, ?_⟩, rfl⟩
  rintro rfl
  simp at hx; linarith

/-- The point `1` is outside the filled domain: a disk about it misses `Ω`. -/
lemma Seq.at_one (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) : Disjoint (ball 1 η) (f '' Dst) := by
  choose k hk using H.b_one
  have h1E : ∀ n, (1 : ℂ) ∈ E n := fun n => hk n ▸ H.b_mem n (k n)
  have hη := H.eta_pos
  rw [Set.disjoint_left]
  intro z hz hzΩ
  have hz1 : z ≠ 1 := by
    rintro rfl
    obtain ⟨r, hr, h⟩ := H.away L hzΩ
    obtain ⟨n, hn⟩ := h.exists
    exact hn (mem_ball_self hr) (h1E n)
  have hV := H.subset L (V := ball 1 η \ {1}) (punctured_preconnected 1 hη) (fun x hx => by
    have hx1 : 0 < ‖x - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hx.2)
    have hx2 := mem_ball_iff_norm.1 hx.1
    refine ⟨min ‖x - 1‖ (η - ‖x - 1‖), lt_min hx1 (by linarith), Eventually.of_forall fun n y hy hyE => ?_⟩
    rw [mem_ball_iff_norm'] at hy
    by_cases hy1 : y = 1
    · rw [hy1] at hy; exact absurd (min_le_left _ _) (not_le.2 hy)
    · have h2 := H.sep n (k n) y hyE (by rwa [hk])
      rw [hk] at h2
      have h3 := norm_sub_le (x - 1) (x - y)
      rw [sub_sub_sub_cancel_left] at h3
      linarith [min_le_right ‖x - 1‖ (η - ‖x - 1‖)]) ⟨z, ⟨hz, hz1⟩, hzΩ⟩
  refine H.no_circle L (i := k) one_ne_zero (by simp only [hk]; exact tendsto_const_nhds) (ρ := η / 2) (by linarith)
    fun x hx => hV ⟨?_, ?_⟩
  · rw [mem_ball, mem_sphere.1 hx]; linarith
  · rintro rfl; simp at hx; linarith

/-- A punctured disk about `0` lies in `Ω`. -/
lemma Seq.at_zero (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) : ball 0 η \ {0} ⊆ f '' Dst := by
  have hη := H.eta_pos
  refine H.subset L (punctured_preconnected 0 hη) (fun x hx => ?_) ?_
  · have hx1 : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    have hx2 := mem_ball_zero_iff.1 hx.1
    refine ⟨min ‖x‖ (η - ‖x‖), lt_min hx1 (by linarith), Eventually.of_forall fun n y hy hyE => ?_⟩
    rw [mem_ball_iff_norm'] at hy
    by_cases hy1 : y = 0
    · rw [hy1, sub_zero] at hy; exact absurd (min_le_left _ _) (not_le.2 hy)
    · have h2 := H.sep n 0 y hyE (by rwa [H.b_zero])
      rw [H.b_zero, sub_zero] at h2
      have h3 := norm_sub_le x (x - y)
      rw [sub_sub_cancel] at h3
      linarith [min_le_right ‖x‖ (η - ‖x‖)]
  · obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (image_open L.diff L.der isOpen_ball subset_rfl) (f 0)
      ⟨0, mem_ball_self one_pos, rfl⟩
    rw [L.zero] at h1
    have h2 : 0 < min δ η / 2 := by have := lt_min hδ hη; linarith
    have h3 : ‖((min δ η / 2 : ℝ) : ℂ)‖ = min δ η / 2 := by rw [norm_real, Real.norm_of_nonneg h2.le]
    have h4 : ((min δ η / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    obtain ⟨t, ht, ht'⟩ := h1 (mem_ball_zero_iff.2 (by rw [h3]; linarith [min_le_left δ η]))
    refine ⟨_, ⟨mem_ball_zero_iff.2 (by rw [h3]; linarith [min_le_right δ η]), h4⟩, t, ⟨ht, ?_⟩, ht'⟩
    rintro rfl
    exact h4 (ht'.symm.trans L.zero)

end
end GeneralMultibrot.OffOneRotationArea

end

section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial ENNReal

namespace GeneralMultibrot.OffOneRotationArea
variable {𝒰 : Ultrafilter ℕ}

/-! ## 4. The area argument -/

lemma exists_ulim_mem {K : Set ℂ} (hK : IsCompact K) {x : ℕ → ℂ} (h : ∀ᶠ n in (𝒰 : Filter ℕ), x n ∈ K) :
    ∃ y ∈ K, Tendsto x 𝒰 (𝓝 y) :=
  hK.ultrafilter_le_nhds (𝒰.map x) (by rw [Ultrafilter.coe_map, le_principal_iff, mem_map]; exact h)

lemma cc_continuousOn {g : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {S : Set ℂ} (h : ∀ z ∈ S, CC 𝒰 g z (G z)) : ContinuousOn G S := by
  intro z hz
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := (h z hz).eventually (closedBall_mem_nhds (G z) (half_pos hε))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ), self_mem_nhdsWithin] with x hx hxS
  have : G x ∈ closedBall (G z) (ε / 2) :=
    isClosed_closedBall.mem_of_tendsto ((h x hxS).pt tendsto_const_nhds) (h1.mono fun m hm => hm x hx)
  rw [mem_closedBall] at this; linarith

/-- `u log (1/u)`, the reciprocal of the density of the punctured disk. -/
noncomputable def gg (u : ℝ) : ℝ := u * Real.log (1 / u)

lemma gg_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : 0 < gg u :=
  mul_pos h0 (Real.log_pos ((one_lt_div h0).2 h1))

lemma gg_cont {a₀ a₁ : ℝ} (h0 : 0 < a₀) : ContinuousOn gg (Icc a₀ a₁) := by
  unfold gg
  refine continuousOn_id.mul (ContinuousOn.log (continuousOn_const.div continuousOn_id fun x hx => ?_) fun x hx => ?_)
  · exact (h0.trans_le hx.1).ne'
  · exact (one_div_pos.2 (h0.trans_le hx.1)).ne'

lemma gg_near {a₀ a₁ : ℝ} (h0 : 0 < a₀) (h1 : a₁ < 1) : ∃ ε > 0, ∀ u v d : ℝ, a₀ ≤ u → u ≤ a₁ → |v - u| ≤ ε →
    1 - ε ≤ d → 0 < v ∧ v < 1 ∧ gg v ≤ 2 * d * gg u := by
  rcases le_or_gt a₀ a₁ with hle | hlt
  swap
  · exact ⟨1, one_pos, fun u v d h2 h3 => absurd (h2.trans h3) (not_le.2 hlt)⟩
  have hI : IsCompact (Icc (a₀ / 2) ((1 + a₁) / 2)) := isCompact_Icc
  have hc := gg_cont (a₀ := a₀ / 2) (a₁ := (1 + a₁) / 2) (by linarith)
  obtain ⟨w, hw, hmin⟩ := hI.exists_isMinOn ⟨a₀, by constructor <;> linarith⟩ hc
  have hm : 0 < gg w := gg_pos (by linarith [hw.1]) (by linarith [hw.2])
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hI.uniformContinuousOn_of_continuous hc) (gg w / 4) (by linarith)
  refine ⟨min (δ / 2) (min (1 / 4) (min (a₀ / 2) ((1 - a₁) / 2))), by
    refine lt_min (by linarith) (lt_min (by norm_num) (lt_min (by linarith) (by linarith))), fun u v d h2 h3 h4 h5 => ?_⟩
  have e1 := min_le_left (δ / 2) (min (1 / 4) (min (a₀ / 2) ((1 - a₁) / 2)))
  have e2 := (min_le_right (δ / 2) (min (1 / 4) (min (a₀ / 2) ((1 - a₁) / 2)))).trans (min_le_left _ _)
  have e3 := (min_le_right (δ / 2) (min (1 / 4) (min (a₀ / 2) ((1 - a₁) / 2)))).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have e4 := (min_le_right (δ / 2) (min (1 / 4) (min (a₀ / 2) ((1 - a₁) / 2)))).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have h6 := abs_le.1 h4
  have hvI : v ∈ Icc (a₀ / 2) ((1 + a₁) / 2) := ⟨by linarith, by linarith⟩
  have huI : u ∈ Icc (a₀ / 2) ((1 + a₁) / 2) := ⟨by linarith, by linarith⟩
  have h7 := hu v hvI u huI (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at h7
  have h8 := (abs_lt.1 h7).2
  have h9 : gg w ≤ gg u := hmin huI
  refine ⟨by linarith [hvI.1], by linarith [hvI.2], ?_⟩
  have h10 : 3 / 4 ≤ d := by linarith
  nlinarith

/-- **Landau's estimate near an omitted value**, from Schottky's theorem. -/
lemma landau (hS : GeneralMultibrot.ElementarySchottkyConsequences.Schottky) : ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
    (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ 1 → ‖deriv g 0‖ ≤ C * √‖g 0‖ := by
  obtain ⟨S, hS⟩ := hS 1
  refine ⟨4 * √(|S| + 1), by positivity, fun g hg h01 h1 => ?_⟩
  obtain ⟨l₀, -, hl₀, hl₀'⟩ := GeneralMultibrot.KoebeQuarter.exists_log hg fun z hz => (h01 z hz).1
  have hg0 : g 0 ≠ 0 := (h01 0 (mem_ball_self one_pos)).1
  let l : ℂ → ℂ := fun z => l₀ z + log (g 0)
  have hl : DifferentiableOn ℂ l (ball 0 1) := fun z hz =>
    ((hl₀ z hz).add_const _).differentiableAt.differentiableWithinAt
  have hl' : ∀ z ∈ ball (0 : ℂ) 1, exp (l z) = g z := fun z hz => by
    simp only [l]; rw [exp_add, hl₀' z hz, exp_log hg0, div_mul_cancel₀ _ hg0]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let v : ℂ → ℂ := fun z => exp (l z / 2)
  have hv : ∀ z ∈ ball (0 : ℂ) 1, v z * v z = g z := fun z hz => by
    simp only [v]; rw [← exp_add, add_halves, hl' z hz]
  have hvd : DifferentiableOn ℂ v (ball 0 1) := (hl.div_const 2).cexp
  have hvn : ∀ z ∈ ball (0 : ℂ) 1, ‖v z‖ = √‖g z‖ := fun z hz => by
    rw [← hv z hz, norm_mul, Real.sqrt_mul_self (norm_nonneg _)]
  have h2 : ‖deriv v 0‖ ≤ √(|S| + 1) / (1 / 2) := by
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      ((hvd.mono (closedBall_subset_ball (by norm_num))).diffContOnCl_ball subset_rfl) fun z hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz
    rw [hvn z (by rw [mem_ball_zero_iff, hz]; norm_num)]
    exact Real.sqrt_le_sqrt ((hS g hg h01 h1 z hz.le).trans (by linarith [le_abs_self S]))
  have h3 : HasDerivAt v (deriv v 0) 0 := (hvd.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have h4 : deriv g 0 = deriv v 0 * v 0 + v 0 * deriv v 0 := by
    refine ((h3.mul h3).congr_of_eventuallyEq ?_).deriv
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using (hv z hz).symm
  rw [h4, show deriv v 0 * v 0 + v 0 * deriv v 0 = 2 * (deriv v 0 * v 0) by ring, norm_mul, norm_mul, hvn 0 h0]
  have h5 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h5]
  have := Real.sqrt_nonneg ‖g 0‖
  rw [div_eq_mul_inv] at h2
  norm_num at h2
  nlinarith

section
variable {ξ : ℂ} {η : ℝ} {Cu cl : ℝ → ℝ} {p : ℕ → ℕ} {E : ℕ → Set ℂ} {b : ℕ → ℕ → ℂ}
  {Q : ℕ → ℂ → ℂ} {ψ : ℕ → ℕ → ℂ → ℂ} {lam : ℕ → ℂ → ℝ} {f : ℂ → ℂ} {K : Set ℂ}

lemma Seq.cover (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) (hK : IsCompact K) (hKs : K ⊆ f '' Dst) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₁ < 1 ∧ ∀ᶠ n in (𝒰 : Filter ℕ), ∀ w ∈ K, ∃ t : ℂ, a₀ ≤ ‖t‖ ∧ ‖t‖ ≤ a₁ ∧ ψ n 0 t = w := by
  refine hK.induction_on (p := fun s => ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₁ < 1 ∧ ∀ᶠ n in (𝒰 : Filter ℕ), ∀ w ∈ s,
    ∃ t : ℂ, a₀ ≤ ‖t‖ ∧ ‖t‖ ≤ a₁ ∧ ψ n 0 t = w) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by simp⟩ ?_ ?_ fun z hz => ?_
  · rintro s t hst ⟨a₀, a₁, h0, h1, h⟩
    exact ⟨a₀, a₁, h0, h1, h.mono fun n hn w hw => hn w (hst hw)⟩
  · rintro s t ⟨a₀, a₁, h0, h1, h⟩ ⟨a₀', a₁', h0', h1', h'⟩
    refine ⟨min a₀ a₀', max a₁ a₁', lt_min h0 h0', max_lt h1 h1', (h.and h').mono fun n hn w hw => ?_⟩
    rcases hw with hw | hw
    · obtain ⟨t, h2, h3, h4⟩ := hn.1 w hw
      exact ⟨t, (min_le_left _ _).trans h2, h3.trans (le_max_left _ _), h4⟩
    · obtain ⟨t, h2, h3, h4⟩ := hn.2 w hw
      exact ⟨t, (min_le_right _ _).trans h2, h3.trans (le_max_right _ _), h4⟩
  · obtain ⟨t₀, ⟨ht, ht0⟩, rfl⟩ := hKs hz
    have h0 : 0 < ‖t₀‖ := norm_pos_iff.2 ht0
    have h1 := mem_ball_zero_iff.1 ht
    obtain ⟨δ, hδ, h⟩ := H.near L ht (r := min (‖t₀‖ / 2) ((1 - ‖t₀‖) / 2)) (lt_min (by linarith) (by linarith))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ), ‖t₀‖ / 2, (1 + ‖t₀‖) / 2, by linarith, by linarith,
      h.mono fun n hn w hw => ?_⟩
    obtain ⟨t, ⟨h2, -⟩, h3⟩ := hn w hw
    rw [mem_ball_iff_norm] at h2
    have h4 := norm_add_le (t - t₀) t₀
    rw [sub_add_cancel] at h4
    have h5 := norm_sub_le t (t - t₀)
    rw [sub_sub_cancel] at h5
    exact ⟨t, by linarith [min_le_left (‖t₀‖ / 2) ((1 - ‖t₀‖) / 2)],
      by linarith [min_le_right (‖t₀‖ / 2) ((1 - ‖t₀‖) / 2)], h3⟩

lemma rot_mem {ξ t : ℂ} (hξ : ‖ξ‖ = 1) (ht : t ∈ ball (0 : ℂ) 1) (m : ℕ) : ξ ^ m * t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at ht ⊢; rwa [norm_mul, norm_pow, hξ, one_pow, one_mul]

lemma Seq.ret_iter (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) (m : ℕ) :
    CC 𝒰 (fun n => ((Q n)^[p n])^[m]) (f t) (f (ξ ^ m * t)) := by
  have := CC.iter (𝒰 := 𝒰) (g := fun n => (Q n)^[p n]) (z := fun m => f (ξ ^ m * t)) (fun m => by
    have h := H.ret L (rot_mem H.xi_norm ht m)
    rwa [← mul_assoc, ← pow_succ'] at h) m
  simpa using this

/-- **Injectivity of the return** on compact subsets of `Ω`, by iterates close to the identity. -/
lemma Seq.inj (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) (hK : IsCompact K) (hKs : K ⊆ f '' Dst) :
    ∀ᶠ n in (𝒰 : Filter ℕ), InjOn (Q n)^[p n] K := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have h1 : ∀ n, ∃ x y : ℂ, ¬ InjOn (Q n)^[p n] K → x ∈ K ∧ y ∈ K ∧ x ≠ y ∧ (Q n)^[p n] x = (Q n)^[p n] y := fun n => by
    by_cases h : InjOn (Q n)^[p n] K
    · exact ⟨0, 0, fun h' => absurd h h'⟩
    · have h' := h
      simp only [InjOn, not_forall] at h'
      obtain ⟨x, hx, y, hy, he, hne⟩ := h'
      exact ⟨x, y, fun _ => ⟨hx, hy, hne, he⟩⟩
  choose x y hxy using h1
  have h2 := hcon.mono fun n hn => hxy n hn
  obtain ⟨X, hX, hxX⟩ := exists_ulim_mem hK (h2.mono fun n hn => hn.1)
  obtain ⟨Y, hY, hyY⟩ := exists_ulim_mem hK (h2.mono fun n hn => hn.2.1)
  obtain ⟨s, ⟨hs, -⟩, rfl⟩ := hKs hX
  obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hKs hY
  have hit' : ∀ m : ℕ, 0 < m → f (ξ ^ m * s) = f (ξ ^ m * t) := fun m hm => by
    refine tendsto_nhds_unique ((H.ret_iter L hs m).pt hxX) (((H.ret_iter L ht m).pt hyY).congr' ?_)
    refine h2.mono fun n hn => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [Function.iterate_succ_apply, hn.2.2.2]
  have hs' := mem_ball_zero_iff.1 hs
  have ht' := mem_ball_zero_iff.1 ht
  -- a common compact disk
  set a := (1 + max ‖s‖ ‖t‖) / 2
  have hm1 : max ‖s‖ ‖t‖ < 1 := max_lt hs' ht'
  have ha1 : a < 1 := by simp only [a]; linarith
  have hsa : ‖s‖ < a := by simp only [a]; linarith [le_max_left ‖s‖ ‖t‖]
  have hta : ‖t‖ < a := by simp only [a]; linarith [le_max_right ‖s‖ ‖t‖]
  have ha0 : 0 < a := (norm_nonneg s).trans_lt hsa
  have hfu := (isCompact_closedBall (0 : ℂ) a).uniformContinuousOn_of_continuous
    (L.diff.continuousOn.mono (closedBall_subset_ball ha1))
  have hω : ∀ ε > 0, ∃ m : ℕ, 0 < m ∧ ∀ u : ℂ, ‖u‖ ≤ a → ‖f (ξ ^ m * u) - f u‖ < ε := fun ε hε => by
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hfu ε hε
    obtain ⟨m, hm, hm'⟩ := GeneralMultibrot.ElementarySchottkyConsequences.exists_pow_near H.xi_norm hδ
    refine ⟨m, hm, fun u hu' => ?_⟩
    rw [← dist_eq_norm_sub]
    refine hu _ ?_ _ (mem_closedBall_zero_iff.2 hu') ?_
    · rwa [mem_closedBall_zero_iff, norm_mul, norm_pow, H.xi_norm, one_pow, one_mul]
    · rw [dist_eq_norm_sub, show ξ ^ m * u - u = -((1 - ξ ^ m) * u) by ring, norm_neg, norm_mul]
      nlinarith [norm_nonneg (1 - ξ ^ m), norm_nonneg u]
  have hst : f s = f t := by
    by_contra hne
    have h3 := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨m, hm, h4⟩ := hω (‖f s - f t‖ / 2) (by linarith)
    have h5 := h4 s hsa.le
    have h6 := h4 t hta.le
    rw [hit' m hm] at h5
    have h7 : f s - f t = (f (ξ ^ m * t) - f t) - (f (ξ ^ m * t) - f s) := by ring
    have h8 := norm_sub_le (f (ξ ^ m * t) - f t) (f (ξ ^ m * t) - f s)
    rw [← h7] at h8; linarith
  -- near the common limit an iterate is close to the identity
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (image_open L.diff L.der (isOpen_ball (x := (0 : ℂ)) (ε := a))
    (ball_subset_ball ha1.le)) (f s) ⟨s, mem_ball_zero_iff.2 hsa, rfl⟩
  set r := δ / 2
  have hr : 0 < r := by simp only [r]; linarith
  obtain ⟨m, hm, h4⟩ := hω (r / 32) (by linarith)
  have h5 : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ closedBall (f s) r, ‖((Q n)^[p n])^[m] z - z‖ ≤ r / 16 := by
    refine compact_eventually (isCompact_closedBall _ _) fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := hb (closedBall_subset_ball (by simp only [r]; linarith) hz)
    rw [mem_ball_zero_iff] at hu
    obtain ⟨δ', hδ', h6⟩ := (H.ret_iter L (mem_ball_zero_iff.2 (hu.trans ha1)) m).eventually
      (ball_mem_nhds _ (by linarith : (0 : ℝ) < r / 64))
    refine ⟨min δ' (r / 64), lt_min hδ' (by linarith), h6.mono fun n hn x hx => ?_⟩
    have h7 := mem_ball_iff_norm.1 (hn x (ball_subset_ball (min_le_left _ _) hx))
    have h8 := (mem_ball_iff_norm'.1 hx).trans_le (min_le_right _ _)
    have h9 := (h4 u hu.le).le
    calc ‖((Q n)^[p n])^[m] x - x‖ = ‖(((Q n)^[p n])^[m] x - f (ξ ^ m * u)) + (f (ξ ^ m * u) - f u) + (f u - x)‖ := by
          ring_nf
      _ ≤ _ := norm_add₃_le
      _ ≤ r / 16 := by linarith
  have hyY' : Tendsto y 𝒰 (𝓝 (f s)) := hst ▸ hyY
  obtain ⟨n, ⟨⟨-, -, hne, he⟩, h6⟩, h7, h8⟩ := ((h2.and h5).and ((hxX.eventually_mem (ball_mem_nhds _
    (by linarith : (0 : ℝ) < r / 8))).and (hyY'.eventually_mem (ball_mem_nhds _ (by linarith : (0 : ℝ) < r / 8))))).exists
  have h9 := GeneralMultibrot.ElementarySchottkyConsequences.osc (g := fun z => ((Q n)^[p n])^[m] z - z) (a := y n) (ρ := r / 2) (C := r / 16) (z := x n)
    ((((H.Qd n).iterate _).iterate _).sub differentiable_id).differentiableOn (fun z hz => h6 z (by
      rw [mem_ball] at hz h8
      rw [mem_closedBall]; linarith [dist_triangle z (y n) (f s)])) (by
      rw [mem_ball] at h7 h8 ⊢
      linarith [dist_triangle_right (x n) (y n) (f s)])
  have h10 : ((Q n)^[p n])^[m] (x n) = ((Q n)^[p n])^[m] (y n) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [Function.iterate_succ_apply, he]
  simp only [h10] at h9
  rw [sub_sub_sub_cancel_left, norm_sub_rev] at h9
  have h11 : 2 * (r / 16) / (r / 2) = 1 / 4 := by field_simp; norm_num
  rw [h11] at h9
  have := norm_pos_iff.2 (sub_ne_zero.2 hne)
  linarith

/-- **Disjointness of the images** `P^m (K)`, `0 ≤ m < p`. -/
lemma Seq.disj (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) (hK : IsCompact K) (hKs : K ⊆ f '' Dst) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∀ m l : ℕ, m < l → l < p n → ∀ x ∈ K, ∀ y ∈ K, (Q n)^[m] x ≠ (Q n)^[l] y := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have h1 : ∀ n, ∃ (m l : ℕ) (x y : ℂ), (¬ ∀ m l : ℕ, m < l → l < p n → ∀ x ∈ K, ∀ y ∈ K, (Q n)^[m] x ≠ (Q n)^[l] y) →
      m < l ∧ l < p n ∧ x ∈ K ∧ y ∈ K ∧ (Q n)^[m] x = (Q n)^[l] y := fun n => by
    by_cases h : ∀ m l : ℕ, m < l → l < p n → ∀ x ∈ K, ∀ y ∈ K, (Q n)^[m] x ≠ (Q n)^[l] y
    · exact ⟨0, 0, 0, 0, fun h' => absurd h h'⟩
    · have h' := h
      push Not at h'
      obtain ⟨m, l, h1, h2, x, hx, y, hy, he⟩ := h'
      exact ⟨m, l, x, y, fun _ => ⟨h1, h2, hx, hy, he⟩⟩
  choose m l x y hxy using h1
  have h2 := hcon.mono fun n hn => hxy n hn
  obtain ⟨X, hX, hxX⟩ := exists_ulim_mem hK (h2.mono fun n hn => hn.2.2.1)
  obtain ⟨s, ⟨hs, hs0⟩, rfl⟩ := hKs hX
  obtain ⟨a₀, a₁, h0, h1, hcov⟩ := H.cover L hK hKs
  set ε := min (a₀ / 4) ((1 - a₁) / 4)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ a₀ / 4 := min_le_left _ _
  have hε2 : ε ≤ (1 - a₁) / 4 := min_le_right _ _
  have h3 : ∀ᶠ n in (𝒰 : Filter ℕ), ∃ w : ℂ, w ∈ closedBall (0 : ℂ) ((1 + a₁) / 2) \ ball 0 (a₀ / 2) ∧
      ψ n (l n - m n) w = (Q n)^[p n] (x n) := by
    filter_upwards [h2, hcov, H.rot ((1 + a₁) / 2) (by linarith) ε hε] with n hn hn1 hn2
    obtain ⟨h4, h5, h6, h7, h8⟩ := hn
    obtain ⟨t, h9, h10, h11⟩ := hn1 _ h7
    obtain ⟨Φ, ζ, -, hζ, -, h12⟩ := hn2 (p n) le_rfl
    obtain ⟨Φ', ζ', -, hζ', -, h13⟩ := hn2 (l n - m n) (by omega)
    have h14 := h12 t (mem_ball_zero_iff.2 (by linarith))
    have key : ∀ (A B z : ℂ), ‖z‖ = 1 → ‖A - z * B‖ ≤ ε → ‖A‖ ≤ ‖B‖ + ε ∧ ‖B‖ - ε ≤ ‖A‖ := fun A B z hz h => by
      have e1 := norm_add_le (A - z * B) (z * B)
      have e2 := norm_sub_le A (A - z * B)
      rw [sub_add_cancel, norm_mul, hz, one_mul] at e1
      rw [sub_sub_cancel, norm_mul, hz, one_mul] at e2
      constructor <;> linarith
    have h15 := key _ _ _ hζ h14.2.2.2.1
    have h16 := h13 (Φ t) (mem_ball_zero_iff.2 (by linarith))
    have h17 := key _ _ _ hζ' h16.2.2.2.1
    refine ⟨Φ' (Φ t), ⟨mem_closedBall_zero_iff.2 (by linarith), fun h => ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff] at h; linarith
    · rw [← h16.2.2.1, ← H.psi_per, ← h14.2.2.1, h11, ← Function.iterate_add_apply]
      have e1 : l n - m n + p n = (p n - m n) + l n := by omega
      rw [e1, Function.iterate_add_apply, ← h8, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  have h4 : ∀ n, ∃ w : ℂ, (∃ w : ℂ, w ∈ closedBall (0 : ℂ) ((1 + a₁) / 2) \ ball 0 (a₀ / 2) ∧
      ψ n (l n - m n) w = (Q n)^[p n] (x n)) → w ∈ closedBall (0 : ℂ) ((1 + a₁) / 2) \ ball 0 (a₀ / 2) ∧
      ψ n (l n - m n) w = (Q n)^[p n] (x n) := fun n => by
    by_cases h : ∃ w : ℂ, w ∈ closedBall (0 : ℂ) ((1 + a₁) / 2) \ ball 0 (a₀ / 2) ∧
      ψ n (l n - m n) w = (Q n)^[p n] (x n)
    · obtain ⟨w, hw⟩ := h; exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose w hw using h4
  have h5 := h3.mono fun n hn => hw n hn
  obtain ⟨W, hW, hwW⟩ := exists_ulim_mem ((isCompact_closedBall (0 : ℂ) ((1 + a₁) / 2)).diff
    (isOpen_ball (x := (0 : ℂ)) (ε := a₀ / 2))) (h5.mono fun n hn => hn.1)
  have hW1 := mem_closedBall_zero_iff.1 hW.1
  refine H.no_other L (i := fun n => l n - m n) (w := w) (s := W) (y := f (ξ * s)) (h2.mono fun n hn => ?_) ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩ hwW
    (((H.ret L hs).pt hxX).congr' (h5.mono fun n hn => hn.2.symm)) ⟨ξ * s, ⟨?_, ?_⟩, rfl⟩
  · constructor <;> omega
  · rintro rfl; exact hW.2 (mem_ball_self (by linarith))
  · simpa using rot_mem H.xi_norm hs 1
  · exact mul_ne_zero (norm_pos_iff.1 (by rw [H.xi_norm]; exact one_pos)) hs0

/-- **The partial iterates are almost isometries** on compact subsets of `Ω`; a factor `2` is enough. -/
lemma Seq.isom (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) (hK : IsCompact K) (hKs : K ⊆ f '' Dst) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∀ m ≤ p n, ∀ z ∈ K, (Q n)^[m] z ∉ E n ∧ 0 < lam n z ∧
      lam n z / 2 ≤ lam n ((Q n)^[m] z) * ‖deriv ((Q n)^[m]) z‖ := by
  obtain ⟨a₀, a₁, h0, h1, hcov⟩ := H.cover L hK hKs
  obtain ⟨ε, hε, hg⟩ := gg_near h0 h1
  filter_upwards [hcov, H.rot ((1 + a₁) / 2) (by linarith) ε hε] with n hn1 hn2 m hm z hz
  obtain ⟨t, h2, h3, rfl⟩ := hn1 z hz
  obtain ⟨Φ, ζ, hΦ, hζ, -, h4⟩ := hn2 m hm
  have hta : t ∈ ball (0 : ℂ) ((1 + a₁) / 2) := mem_ball_zero_iff.2 (by linarith)
  have ht1 : t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have ht0 : t ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨h5, h6, h7, h8, h9⟩ := h4 t hta
  have h6 := h6 ht0
  have hΦ1 : Φ t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h5
  have e1 := norm_add_le (Φ t - ζ * t) (ζ * t)
  have e2 := norm_sub_le (Φ t) (Φ t - ζ * t)
  rw [sub_add_cancel, norm_mul, hζ, one_mul] at e1
  rw [sub_sub_cancel, norm_mul, hζ, one_mul] at e2
  have e3 := norm_sub_le (deriv Φ t) (deriv Φ t - ζ)
  rw [sub_sub_cancel, hζ] at e3
  obtain ⟨-, -, h10⟩ := hg ‖t‖ ‖Φ t‖ ‖deriv Φ t‖ h2 h3 (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
  have hm1 := (H.chart n 0).metric t ht1 ht0
  have hm2 := (H.chart n m).metric (Φ t) hΦ1 h6
  -- chain rule
  have d1 : HasDerivAt (ψ n 0) (deriv (ψ n 0) t) t :=
    ((H.chart n 0).diff.differentiableAt (isOpen_ball.mem_nhds ht1)).hasDerivAt
  have d2 : HasDerivAt (ψ n m) (deriv (ψ n m) (Φ t)) (Φ t) :=
    ((H.chart n m).diff.differentiableAt (isOpen_ball.mem_nhds hΦ1)).hasDerivAt
  have d3 : HasDerivAt Φ (deriv Φ t) t := (hΦ.differentiableAt (isOpen_ball.mem_nhds hta)).hasDerivAt
  have d4 : HasDerivAt (Q n)^[m] (deriv ((Q n)^[m]) (ψ n 0 t)) (ψ n 0 t) :=
    ((H.Qd n).iterate m).differentiableAt.hasDerivAt
  have d5 := (d4.comp t d1).unique ((d2.comp t d3).congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds hta] with u hu using (h4 u hu).2.2.1))
  have d6 := congrArg norm d5
  rw [norm_mul, norm_mul] at d6
  change lam n (ψ n 0 t) * (gg ‖t‖ * ‖deriv (ψ n 0) t‖) = 1 at hm1
  change lam n (ψ n m (Φ t)) * (gg ‖Φ t‖ * ‖deriv (ψ n m) (Φ t)‖) = 1 at hm2
  have g1 : 0 < gg ‖t‖ := gg_pos (by linarith) (by linarith)
  have g2 : 0 < gg ‖Φ t‖ := gg_pos (norm_pos_iff.2 h6) h5
  have g3 : 0 < ‖deriv (ψ n 0) t‖ := (norm_nonneg _).lt_of_ne' fun h => by rw [h] at hm1; simp at hm1
  have hl : 0 < lam n (ψ n 0 t) := by
    by_contra hle
    push Not at hle
    nlinarith [mul_pos g1 g3]
  rw [h7]
  refine ⟨(H.chart n m).avoid _ hΦ1 h6, hl, ?_⟩
  set A := lam n (ψ n 0 t)
  set B := lam n (ψ n m (Φ t))
  set D := ‖deriv ((Q n)^[m]) (ψ n 0 t)‖
  have key : B * D * (gg ‖Φ t‖ * ‖deriv (ψ n 0) t‖) = ‖deriv Φ t‖ := by
    calc B * D * (gg ‖Φ t‖ * ‖deriv (ψ n 0) t‖) = B * gg ‖Φ t‖ * (D * ‖deriv (ψ n 0) t‖) := by ring
      _ = (B * (gg ‖Φ t‖ * ‖deriv (ψ n m) (Φ t)‖)) * ‖deriv Φ t‖ := by rw [d6]; ring
      _ = _ := by rw [hm2, one_mul]
  have h11 : A / 2 * (gg ‖Φ t‖ * ‖deriv (ψ n 0) t‖) ≤ B * D * (gg ‖Φ t‖ * ‖deriv (ψ n 0) t‖) := by
    rw [key]
    calc A / 2 * (gg ‖Φ t‖ * ‖deriv (ψ n 0) t‖) ≤ A / 2 * (2 * ‖deriv Φ t‖ * gg ‖t‖ * ‖deriv (ψ n 0) t‖) := by gcongr
      _ = (A * (gg ‖t‖ * ‖deriv (ψ n 0) t‖)) * ‖deriv Φ t‖ := by ring
      _ = _ := by rw [hm1, one_mul]
  exact le_of_mul_le_mul_right h11 (mul_pos g2 g3)

/-- **The area bound (4.3)**, up to a constant factor. -/
lemma Seq.area_le (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) (hK : IsCompact K) (hKs : K ⊆ f '' Dst) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∫⁻ z in K, ENNReal.ofReal (lam n z ^ 2 / 4) ≤ ENNReal.ofReal (4 * π) := by
  filter_upwards [H.inj L hK hKs, H.disj L hK hKs, H.isom L hK hKs] with n h1 h2 h3
  have hp := H.p_pos n
  have hinj : ∀ m < p n, InjOn (Q n)^[m] K := fun m hm x hx y hy he => h1 hx hy (by
    have : p n = (p n - m) + m := by omega
    rw [this, Function.iterate_add_apply, he, ← Function.iterate_add_apply])
  have hmeas : ∀ m, MeasurableSet ((Q n)^[m] '' K) := fun m =>
    (hK.image ((H.Qd n).iterate m).continuous).measurableSet
  have hone : ∀ m ∈ Finset.range (p n), ∫⁻ z in K, ENNReal.ofReal (lam n z ^ 2 / 4) ≤
      ∫⁻ z in (Q n)^[m] '' K, ENNReal.ofReal (lam n z ^ 2) := fun m hm => by
    rw [Finset.mem_range] at hm
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK.measurableSet
      (f' := fun s => (ContinuousLinearMap.toSpanSingleton ℂ (deriv ((Q n)^[m]) s)).restrictScalars ℝ)
      (fun s _ => (((H.Qd n).iterate m).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
      (hinj m hm)]
    refine setLIntegral_mono' hK.measurableSet fun z hz => ?_
    obtain ⟨-, h4, h5⟩ := h3 m hm.le z hz
    rw [GeneralMultibrot.KoebeQuarter.abs_det_smulRight, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (lam n z / 2) ^ 2 ≤ (lam n ((Q n)^[m] z) * ‖deriv ((Q n)^[m]) z‖) ^ 2 := by gcongr
    nlinarith
  have hsum := Finset.sum_le_sum hone
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← lintegral_biUnion_finset (fun m hm l hl hne => by
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    simp only [Finset.coe_range, mem_Iio] at hm hl
    rcases lt_or_gt_of_ne hne with h | h
    · exact h2 m l h hl x hx y hy he.symm
    · exact h2 l m h hm y hy x hx he) (fun m _ => hmeas m)] at hsum
  have h4 : ∫⁻ z in ⋃ m ∈ Finset.range (p n), (Q n)^[m] '' K, ENNReal.ofReal (lam n z ^ 2) ≤
      ENNReal.ofReal (4 * π * p n) := by
    refine (lintegral_mono_set ?_).trans (H.area n)
    refine iUnion₂_subset fun m hm => ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (h3 m (Finset.mem_range.1 hm).le z hz).1
  have h5 := hsum.trans h4
  rw [mul_comm (4 * π) _, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at h5
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hp.ne') (ENNReal.natCast_ne_top _)).1 h5

end
end GeneralMultibrot.OffOneRotationArea

end

section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial ENNReal

namespace GeneralMultibrot.OffOneRotationArea
variable {𝒰 : Ultrafilter ℕ}

/-! ## 5. Infinite area near an exit point -/

/-- `1/x` is not integrable at the end of an interval. -/
lemma lintegral_inv_top {a x₀ c : ℝ} (h : a < x₀) (hc : 0 < c) :
    ∫⁻ x in Ioo a x₀, ENNReal.ofReal (c / (x₀ - x)) = ⊤ := by
  by_contra hne
  have h1 : IntegrableOn (fun x => c / (x₀ - x)) (Ioo a x₀) := by
    refine ⟨(measurable_const.div (measurable_const.sub measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
      div_nonneg hc.le (by linarith [hx.2]))]
    exact lt_top_iff_ne_top.2 hne
  have h2 : IntervalIntegrable (fun x => (x - x₀)⁻¹) volume a x₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.le]
    refine IntegrableOn.congr_fun (f := fun x => -(1 / c) * (c / (x₀ - x))) (h1.const_mul (-(1 / c)))
      (fun x hx => ?_) measurableSet_Ioo
    have h3 : x₀ - x ≠ 0 := by linarith [hx.2]
    have h4 : x - x₀ ≠ 0 := by linarith [hx.2]
    field_simp
    ring
  rcases intervalIntegrable_sub_inv_iff.1 h2 with h3 | h3
  · exact h.ne h3
  · exact h3 right_mem_uIcc

section
variable {ξ : ℂ} {η : ℝ} {Cu cl : ℝ → ℝ} {p : ℕ → ℕ} {E : ℕ → Set ℂ} {b : ℕ → ℕ → ℂ}
  {Q : ℕ → ℂ → ℂ} {ψ : ℕ → ℕ → ℂ → ℂ} {lam : ℕ → ℂ → ℝ} {f : ℂ → ℂ} {K : Set ℂ}

lemma Seq.deriv_ne (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {t : ℂ} (ht : t ∈ Dst) : deriv f t ≠ 0 := by
  intro h0
  obtain ⟨ht1, ht0⟩ := ht
  have hG : DifferentiableOn ℂ (deriv f) (ball 0 1) := L.diff.deriv isOpen_ball
  by_cases hc : ∀ᶠ z in 𝓝 t, deriv f z = deriv f t
  · have h1 := (hG.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := deriv f t)) (convex_ball 0 1).isPreconnected ht1 hc
    exact L.der ((h1 (mem_ball_self one_pos)).trans h0)
  · have h6 : 0 < ‖t‖ := norm_pos_iff.2 ht0
    have ht1' := mem_ball_zero_iff.1 ht1
    have hs : ball t (min ‖t‖ (1 - ‖t‖)) ⊆ ball 0 1 := fun x hx => by
      rw [mem_ball_iff_norm] at hx
      have := norm_add_le (x - t) t
      rw [sub_add_cancel] at this
      rw [mem_ball_zero_iff]; linarith [min_le_right ‖t‖ (1 - ‖t‖)]
    obtain ⟨δ, hδ, h7⟩ := hit (lt_min h6 (by linarith)) (fun n => ((H.chart n 0).diff.deriv isOpen_ball).mono hs)
      (hG.mono hs) (fun z hz => L.cc' z (hs hz)) hc
    obtain ⟨n, hn⟩ := h7.exists
    obtain ⟨x, hx, hx'⟩ := hn (mem_ball_self hδ)
    have h8 := (H.chart n 0).metric x (hs hx) (by
      rintro rfl
      rw [mem_ball_iff_norm, zero_sub, norm_neg] at hx
      exact absurd (min_le_left ‖t‖ (1 - ‖t‖)) (not_le.2 hx))
    rw [hx', h0, norm_zero, mul_zero, mul_zero] at h8
    exact zero_ne_one h8

/-- The densities converge near every point of `Ω`. -/
lemma Seq.dens (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {t₀ : ℂ} (ht : t₀ ∈ Dst) :
    CC 𝒰 (fun n z => (lam n z : ℂ)) (f t₀) (((gg ‖t₀‖ * ‖deriv f t₀‖)⁻¹ : ℝ) : ℂ) := by
  have hne := H.deriv_ne L ht
  obtain ⟨ht1, ht0⟩ := ht
  have h0 : 0 < ‖t₀‖ := norm_pos_iff.2 ht0
  have h1 := mem_ball_zero_iff.1 ht1
  -- continuous convergence of the reciprocal in the chart
  have h2 : Tendsto (fun x : ℕ × ℂ => (gg ‖x.2‖ * ‖deriv (ψ x.1 0) x.2‖)⁻¹) ((𝒰 : Filter ℕ) ×ˢ 𝓝 t₀)
      (𝓝 (gg ‖t₀‖ * ‖deriv f t₀‖)⁻¹) := by
    refine Tendsto.inv₀ (Tendsto.mul ?_ (L.cc' t₀ ht1).norm) (mul_pos (gg_pos h0 h1) (norm_pos_iff.2 hne)).ne'
    have h3 : ContinuousAt gg ‖t₀‖ := (gg_cont (a₀ := ‖t₀‖ / 2) (a₁ := 1) (by linarith)).continuousAt
      (Icc_mem_nhds (by linarith) h1)
    exact (h3.tendsto.comp continuous_norm.continuousAt.tendsto).comp tendsto_snd
  refine cc_of fun ε hε => ?_
  have h3 := Metric.tendsto_nhds.1 h2 ε hε
  rw [((𝒰 : Filter ℕ).basis_sets.prod nhds_basis_ball).eventually_iff] at h3
  obtain ⟨⟨A, r⟩, ⟨hA, hr⟩, h4⟩ := h3
  obtain ⟨δ, hδ, h5⟩ := H.near L ht1 (r := min r ‖t₀‖) (lt_min hr h0)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hA, h5] with n hnA hn x hx
  obtain ⟨t, ⟨h6, h7⟩, rfl⟩ := hn x hx
  have ht' : t ≠ 0 := by
    rintro rfl
    rw [mem_ball_iff_norm, zero_sub, norm_neg] at h6
    exact absurd (min_le_right r ‖t₀‖) (not_le.2 h6)
  have h8 := h4 (mk_mem_prod hnA (ball_subset_ball (min_le_left _ _) h6))
  have h9 := (H.chart n 0).metric t h7 ht'
  have h10 : lam n (ψ n 0 t) = (gg ‖t‖ * ‖deriv (ψ n 0) t‖)⁻¹ := eq_inv_of_mul_eq_one_left h9
  rw [mem_ball, dist_eq_norm_sub, ← ofReal_sub, norm_real, h10, ← dist_eq_norm_sub]
  exact h8

/-- **Lower bound for the density near an omitted point**: with `Λ` the density at `f t`, `Λ² ≥ c / |f t - e|`. This
replaces Hempel's bound, Lemma 2.1(c). -/
lemma Lim.lower (hS : GeneralMultibrot.ElementarySchottkyConsequences.Schottky) (L : Lim 𝒰 ψ f) {e : ℂ} (he0 : e ≠ 0) (he : e ∉ f '' Dst)
    (hd : ∀ t ∈ Dst, deriv f t ≠ 0) : ∃ c > 0, ∀ t ∈ Dst,
    ‖f t - e‖ ≤ ‖e‖ → c / ‖f t - e‖ ≤ ((gg ‖t‖ * ‖deriv f t‖)⁻¹) ^ 2 := by
  obtain ⟨C, hC, hL⟩ := landau hS
  have hen : 0 < ‖e‖ := norm_pos_iff.2 he0
  refine ⟨4 / (C ^ 2 * ‖e‖), by positivity, fun t ht hle => ?_⟩
  obtain ⟨ht1, ht0⟩ := ht
  have h0 : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have h1 := mem_ball_zero_iff.1 ht1
  have hy : (log t).re < 0 := by rw [log_re]; exact Real.log_neg h0 h1
  let U : ℂ → ℂ := fun w => exp ((log t).re * ((1 + w) / (1 - w)) + (log t).im * I)
  have hne : ∀ w ∈ ball (0 : ℂ) 1, (1 : ℂ) - w ≠ 0 := fun w hw h => by
    rw [sub_eq_zero] at h; rw [← h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw
  have hUm : ∀ w ∈ ball (0 : ℂ) 1, U w ∈ Dst := fun w hw => by
    refine ⟨?_, exp_ne_zero _⟩
    rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]
    have h2 : 0 < ((1 + w) / (1 - w)).re := by
      have h3 : ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / normSq (1 - w) := by
        rw [div_re, ← add_div]
        have h4 : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [Complex.sq_norm, normSq_apply]
        rw [h4]; congr 1; simp; ring
      rw [h3]
      rw [mem_ball_zero_iff] at hw
      exact div_pos (by nlinarith [norm_nonneg w]) (normSq_pos.2 (hne w (mem_ball_zero_iff.2 hw)))
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
    nlinarith
  have hU0 : U 0 = t := by
    simp only [U, add_zero, sub_zero, div_one, mul_one, re_add_im]; exact exp_log ht0
  have hUd : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt U (U w * ((log t).re * ((1 * (1 - w) - (1 + w) * (-1)) / (1 - w) ^ 2))) w :=
    fun w hw => by
      have h2 : HasDerivAt (fun w : ℂ => 1 + w) 1 w := by simpa using (hasDerivAt_id' w).const_add (1 : ℂ)
      have h3 : HasDerivAt (fun w : ℂ => 1 - w) (-1) w := by simpa using (hasDerivAt_id' w).const_sub (1 : ℂ)
      exact (((h2.fun_div h3 (hne w hw)).const_mul ((log t).re : ℂ)).add_const ((log t).im * I)).cexp
  have hUd0 := hUd 0 (mem_ball_self one_pos)
  rw [hU0] at hUd0
  let g : ℂ → ℂ := fun w => 1 - f (U w) / e
  have hfd : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ f (U w) := fun w hw =>
    L.diff.differentiableAt (isOpen_ball.mem_nhds (hUm w hw).1)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun w hw =>
    ((((hfd w hw).comp w (hUd w hw).differentiableAt).div_const e).const_sub 1).differentiableWithinAt
  have hg0 : g 0 = (e - f t) / e := by simp only [g, hU0]; field_simp
  have hgn : ‖g 0‖ = ‖f t - e‖ / ‖e‖ := by rw [hg0, norm_div, norm_sub_rev]
  have h4 := hL g hgd (fun w hw => ⟨fun h => ?_, fun h => ?_⟩) (by rw [hgn, div_le_one hen]; exact hle)
  rotate_left
  · refine he ⟨U w, hUm w hw, ?_⟩
    simp only [g] at h
    rw [sub_eq_zero, eq_div_iff he0, one_mul] at h; exact h.symm
  · simp only [g] at h
    rw [sub_eq_self, div_eq_zero_iff] at h
    exact L.ne _ (hUm w hw).1 (hUm w hw).2 (h.resolve_right he0)
  have h5 : HasDerivAt g (-(deriv f t * (t * ((log t).re * 2)) / e)) 0 := by
    have h6 : HasDerivAt f (deriv f t) (U 0) := by rw [hU0]; exact (L.diff.differentiableAt (isOpen_ball.mem_nhds ht1)).hasDerivAt
    have h7 := ((h6.comp 0 hUd0).div_const e).const_sub 1
    refine h7.congr_deriv ?_
    norm_num
  have h6 : ‖deriv g 0‖ = 2 * (gg ‖t‖ * ‖deriv f t‖) / ‖e‖ := by
    rw [h5.deriv, norm_neg, norm_div, norm_mul, norm_mul, norm_mul, norm_real, log_re, Real.norm_of_nonpos (by
      rw [← log_re]; exact hy.le)]
    simp only [gg, one_div, Real.log_inv, norm_ofNat]; ring
  rw [h6, hgn] at h4
  set M := gg ‖t‖ * ‖deriv f t‖
  set s := ‖f t - e‖
  have hs : 0 < s := norm_pos_iff.2 (sub_ne_zero.2 fun h => he ⟨t, ⟨ht1, ht0⟩, h⟩)
  have hM0 : 0 ≤ M := mul_nonneg (gg_pos h0 h1).le (norm_nonneg _)
  have h7 : (2 * M / ‖e‖) ^ 2 ≤ C ^ 2 * (s / ‖e‖) := by
    calc (2 * M / ‖e‖) ^ 2 ≤ (C * √(s / ‖e‖)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h8 : 4 * M ^ 2 ≤ C ^ 2 * ‖e‖ * s := by
    have h9 : (2 * M / ‖e‖) ^ 2 * ‖e‖ ^ 2 ≤ C ^ 2 * (s / ‖e‖) * ‖e‖ ^ 2 := by gcongr
    have h10 : (2 * M / ‖e‖) ^ 2 * ‖e‖ ^ 2 = 4 * M ^ 2 := by field_simp; ring
    have h11 : C ^ 2 * (s / ‖e‖) * ‖e‖ ^ 2 = C ^ 2 * ‖e‖ * s := by field_simp
    linarith
  have hM : 0 < M := mul_pos (gg_pos h0 h1) (norm_pos_iff.2 (hd t ⟨ht1, ht0⟩))
  rw [inv_pow, div_div, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **The contradiction in the proof of Proposition 4.1.** -/
theorem Seq.false (hS : GeneralMultibrot.ElementarySchottkyConsequences.Schottky) (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) : False := by
  obtain ⟨f, L⟩ := H.exists_lim
  set Ω := f '' Dst
  have hΩ : IsOpen Ω := L.isOpen
  have hη := H.eta_pos
  -- the limit density
  choose! τ hτ hτ' using (fun z (hz : z ∈ Ω) => hz : ∀ z ∈ Ω, ∃ t, t ∈ Dst ∧ f t = z)
  let Λ : ℂ → ℝ := fun z => (gg ‖τ z‖ * ‖deriv f (τ z)‖)⁻¹
  have hcc : ∀ z ∈ Ω, CC 𝒰 (fun n z => (lam n z : ℂ)) z ((Λ z : ℝ) : ℂ) := fun z hz => by
    have := H.dens L (hτ z hz); rwa [hτ' z hz] at this
  have hΛc : ContinuousOn Λ Ω := by
    have h1 := cc_continuousOn (G := fun z => ((Λ z : ℝ) : ℂ)) hcc
    exact (continuous_re.comp_continuousOn h1).congr fun z _ => (ofReal_re _).symm
  have hΛpos : ∀ z ∈ Ω, 0 < Λ z := fun z hz => inv_pos.2 (mul_pos
    (gg_pos (norm_pos_iff.2 (hτ z hz).2) (mem_ball_zero_iff.1 (hτ z hz).1)) (norm_pos_iff.2 (H.deriv_ne L (hτ z hz))))
  let φ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Λ z ^ 2 / 16)
  -- compact parts have bounded area
  have hK : ∀ K, IsCompact K → K ⊆ Ω → ∫⁻ z in K, φ z ≤ ENNReal.ofReal (4 * π) := fun K hK hKs => by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne (hΛc.mono hKs)
    have hm := hΛpos w (hKs hw)
    obtain ⟨n, hn, hn'⟩ := ((H.area_le L hK hKs).and
      (CC.uniform hK (fun z hz => hcc z (hKs hz)) (half_pos hm))).exists
    refine le_trans (setLIntegral_mono' hK.measurableSet fun z hz => ENNReal.ofReal_le_ofReal ?_) hn
    have h1 := hn' z hz
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le] at h1
    have h2 : Λ w ≤ Λ z := hmin hz
    have h3 := hΛpos z (hKs hz)
    have h4 : (Λ z / 2) ^ 2 ≤ lam n z ^ 2 := by gcongr; linarith
    nlinarith
  have htot : ∫⁻ z in Ω, φ z ≤ ENNReal.ofReal (4 * π) := by
    let A : ℕ → Set ℂ := fun j : ℕ => f '' (closedBall 0 (1 - 1 / ((j : ℝ) + 2)) \ ball 0 (1 / ((j : ℝ) + 2)))
    have hq : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 2) := fun j => by positivity
    have hAs : ∀ j : ℕ, closedBall (0 : ℂ) (1 - 1 / ((j : ℝ) + 2)) \ ball 0 (1 / ((j : ℝ) + 2)) ⊆ Dst := fun j t ht => by
      refine ⟨closedBall_subset_ball (by linarith [hq j]) ht.1, ?_⟩
      rintro rfl; exact ht.2 (mem_ball_self (hq j))
    have hAc : ∀ j, IsCompact (A j) := fun j => ((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
      (L.diff.continuousOn.mono ((hAs j).trans sdiff_subset))
    have hU : Ω = ⋃ j, A j := by
      refine Subset.antisymm ?_ (iUnion_subset fun j => image_mono (hAs j))
      rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
      have h1 := mem_ball_zero_iff.1 ht
      have h2 : 0 < min ‖t‖ (1 - ‖t‖) := lt_min (norm_pos_iff.2 ht0) (by linarith)
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt h2
      have h3 : 1 / ((j : ℝ) + 2) ≤ 1 / ((j : ℝ) + 1) := by gcongr; linarith
      refine mem_iUnion.2 ⟨j, t, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_closedBall_zero_iff]; linarith [min_le_right ‖t‖ (1 - ‖t‖)]
      · rw [mem_ball_zero_iff]; linarith [min_le_left ‖t‖ (1 - ‖t‖)]
    have hmono : Monotone A := fun i j hij => by
      have h1 : 1 / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) := by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        gcongr
      exact image_mono (sdiff_subset_sdiff (closedBall_subset_closedBall (by linarith)) (ball_subset_ball h1))
    rw [hU, setLIntegral_iUnion_of_directed φ (directed_of_isDirected_le hmono)]
    exact iSup_le fun j => hK _ (hAc j) (image_mono (hAs j))
  -- every horizontal line near `0, 1` has infinite integral
  have hline : ∀ y ∈ Icc (-(η / 4)) (η / 4), ∫⁻ x : ℝ, Ω.indicator φ (x + y * I) = ⊤ := fun y hy => by
    have hy' : |y| ≤ η / 4 := abs_le.2 hy
    have h1η : η ≤ 1 := by
      obtain ⟨k, hk⟩ := H.b_one 0
      have := H.sep 0 0 1 (hk ▸ H.b_mem 0 k) (by rw [H.b_zero]; exact one_ne_zero)
      simpa [H.b_zero] using this
    have hstart : ((η / 2 : ℝ) + y * I : ℂ) ∈ Ω := by
      refine H.at_zero L ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
      · calc ‖((η / 2 : ℝ) + y * I : ℂ)‖ ≤ ‖((η / 2 : ℝ) : ℂ)‖ + ‖(y * I : ℂ)‖ := norm_add_le _ _
          _ = η / 2 + |y| := by simp [abs_of_pos hη]
          _ < η := by linarith
      · have := congrArg re h
        simp at this; linarith
    have hend : ((1 : ℝ) + y * I : ℂ) ∉ Ω := by
      refine Set.disjoint_left.1 (H.at_one L) ?_
      rw [mem_ball_iff_norm]
      simp only [ofReal_one, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
      linarith
    let T : Set ℝ := {x | x ∈ Icc (η / 2) 1 ∧ (x + y * I : ℂ) ∉ Ω}
    have hcont : Continuous fun x : ℝ => (x + y * I : ℂ) := by fun_prop
    have hT : IsCompact T := isCompact_Icc.inter_right (hΩ.isClosed_compl.preimage hcont)
    obtain ⟨x₀, hx₀, hleast⟩ := hT.exists_isLeast ⟨1, ⟨by linarith, le_rfl⟩, hend⟩
    have hlt : η / 2 < x₀ := lt_of_le_of_ne hx₀.1.1 (by rintro h; exact hx₀.2 (h ▸ hstart))
    set e : ℂ := x₀ + y * I
    have hin : ∀ x ∈ Ico (η / 2) x₀, (x + y * I : ℂ) ∈ Ω := fun x hx => by
      by_contra h
      exact absurd (hleast ⟨⟨hx.1, hx.2.le.trans hx₀.1.2⟩, h⟩) (not_le.2 hx.2)
    have hx₀p : 0 < x₀ := by linarith
    have hee : x₀ ≤ ‖e‖ := by
      have := (le_abs_self _).trans (abs_re_le_norm e)
      simpa [e] using this
    obtain ⟨c, hc, hlow⟩ := L.lower hS (e := e) (norm_pos_iff.1 (hx₀p.trans_le hee)) hx₀.2 fun t ht => H.deriv_ne L ht
    have hle : ∀ x ∈ Ioo (η / 2) x₀, ENNReal.ofReal ((c / 16) / (x₀ - x)) ≤ Ω.indicator φ (x + y * I) := fun x hx => by
      have h1 := hin x ⟨hx.1.le, hx.2⟩
      rw [indicator_of_mem h1]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : ‖(x + y * I : ℂ) - e‖ = x₀ - x := by
        simp only [e, add_sub_add_right_eq_sub, ← ofReal_sub, norm_real]
        rw [Real.norm_of_nonpos (by linarith [hx.2])]; ring
      have h3 := hlow _ (hτ _ h1) (by rw [hτ' _ h1, h2]; linarith [hx.1])
      rw [hτ' _ h1, h2] at h3
      simp only [Λ]
      rw [div_right_comm]; gcongr
    refine top_unique ?_
    rw [← lintegral_inv_top hlt (by positivity : (0 : ℝ) < c / 16)]
    exact (setLIntegral_mono' measurableSet_Ioo hle).trans (setLIntegral_le_lintegral _ _)
  -- Tonelli
  have hmeas : AEMeasurable (Ω.indicator φ) := by
    rw [aemeasurable_indicator_iff hΩ.measurableSet]
    exact (((hΛc.pow 2).div_const 16).aemeasurable hΩ.measurableSet).ennreal_ofReal
  have hF : ∫⁻ z in Ω, φ z = ∫⁻ y : ℝ, ∫⁻ x : ℝ, Ω.indicator φ (x + y * I) := by
    rw [← lintegral_indicator hΩ.measurableSet]
    have h1 := Complex.volume_preserving_equiv_real_prod.symm
    rw [← h1.lintegral_comp_emb measurableEquivRealProd.symm.measurableEmbedding, Measure.volume_eq_prod,
      lintegral_prod_symm]
    · refine lintegral_congr fun y => lintegral_congr fun x => ?_
      rw [measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]
    · rw [← Measure.volume_eq_prod]
      exact AEMeasurable.comp_quasiMeasurePreserving hmeas h1.quasiMeasurePreserving
  have hinf : ∫⁻ z in Ω, φ z = ⊤ := by
    rw [hF]
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Icc (-(η / 4)) (η / 4), ⊤ := by
          rw [setLIntegral_const, Real.volume_Icc, ENNReal.top_mul]
          exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
      _ = ∫⁻ y in Icc (-(η / 4)) (η / 4), ∫⁻ x : ℝ, Ω.indicator φ (x + y * I) :=
          setLIntegral_congr_fun measurableSet_Icc fun y hy => (hline y hy).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [hinf] at htot
  exact ENNReal.ofReal_ne_top (top_unique htot)

end
end GeneralMultibrot.OffOneRotationArea

end

