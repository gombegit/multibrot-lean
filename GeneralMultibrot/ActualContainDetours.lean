/- Adapted from Kaarel Kurik, MLC/Contain.lean §§5–7 and SatRoot.lean local inverse, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296. License: ported/LICENSE-Kurik-Apache-2.0. Actual finite detours and winding enclosure of the entire small filled set, degree-general via accessible noncut vertex rather than a false unique global circle-map fixed point. -/
module
public import GeneralMultibrot.ActualContainDirections
public import GeneralMultibrot.ActualContainShortArcs
public import GeneralMultibrot.CanonicalWinding
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
namespace GeneralMultibrot.ActualContain
open GeneralMultibrot.UnboundedPLYExterior
open GeneralMultibrot.CanonicalWinding
set_option maxHeartbeats 4000000
variable {K:Set ℂ}{φ Θ:ℂ→ℂ}{v:ℂ}{d deg:ℕ}
lemma exists_inverse {T : ℂ → ℂ} {a : ℂ} (hT : AnalyticAt ℂ T a) (h0 : deriv T a ≠ 0) :
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S (T a) ∧ S (T a) = a ∧ HasDerivAt S (deriv T a)⁻¹ (T a) ∧
      (∀ᶠ u in 𝓝 a, S (T u) = u) ∧ ∀ᶠ t in 𝓝 (T a), T (S t) = t := by
  have hs : HasStrictDerivAt T (deriv T a) a := hT.hasStrictDerivAt
  have hs' := hs.hasStrictFDerivAt_equiv h0
  refine ⟨hs.localInverse T _ a h0, ?_, hs'.localInverse_apply_image, ?_, hs'.eventually_left_inverse,
    hs'.eventually_right_inverse⟩
  · exact (ContDiffAt.to_localInverse (n := ⊤) (f' := ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ h0)) hT.contDiffAt
      hs'.hasFDerivAt (by simp)).analyticAt
  · exact (hs.to_localInverse h0).hasDerivAt

/-! ## 5. Detours -/

/-- Near the parameter `t` the curve can be replaced by a curve near `J t` that avoids `K`. -/
def DetourAt (K : Set ℂ) (J : ℝ → ℂ) (t : ℝ) : Prop := ∀ ε > 0, ∃ a b : ℝ, t - ε < a ∧ a < t ∧ t < b ∧ b < t + ε ∧ ∃ δ : ℝ → ℂ, ContinuousOn δ (Icc a b) ∧
  δ a = J a ∧ δ b = J b ∧ ∀ u ∈ Icc a b, δ u ∉ K ∧ ‖δ u - J t‖ < ε

/-- both sides of the curve at `t` have the direction `v`: there is a detour ("they can be joined outside `K` in every neighborhood of `α`") -/
theorem detour_dir (X : Ext K φ Θ) (hv : ‖v‖ = 1) {C : ℝ → ℂ} {t : ℝ} (hc : ∀ᶠ s in 𝓝 t, ContinuousAt C s) (hK : ∀ᶠ s in 𝓝[≠] t, C s ∉ K)
    (hd : Tendsto (fun s => Θ (C s)) (𝓝[≠] t) (𝓝 v)) : DetourAt K C t := by
  intro ε hε
  rw [eventually_nhdsWithin_iff] at hK
  have hnear : ∀ᶠ s in 𝓝 t, ‖C s - C t‖ < ε / 2 := by
    have := (hc.self_of_nhds.sub continuousAt_const).norm.eventually_lt_const (u := ε / 2) (v := ‖C t - C t‖) (by simpa using half_pos hε)
    exact this
  obtain ⟨η₀, hη₀, H⟩ := Metric.eventually_nhds_iff_ball.1 (hc.and (hK.and hnear))
  obtain ⟨η, hη, hη2⟩ := exists_between (show 0 < min η₀ ε by positivity)
  have hηη := hη2.trans_le (min_le_left _ _)
  have hηε := hη2.trans_le (min_le_right _ _)
  have hin : ∀ s, |s - t| ≤ η → s ∈ ball t η₀ := fun s hs => by rw [mem_ball, Real.dist_eq]; linarith
  have hD : ∀ s, |s - t| ≤ η → s ≠ t → ContinuousAt (fun s => ‖Θ (C s) - v‖) s ∧ 0 < ‖Θ (C s) - v‖ := fun s hs hst => by
    obtain ⟨h1, h2, -⟩ := H s (hin s hs)
    have h3 := h2 hst
    refine ⟨((ContinuousAt.comp (g := Θ) (X.Θ_cont h3) h1).sub continuousAt_const).norm, norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)⟩
    have := X.Θ_norm _ h3
    rw [h, hv] at this; exact lt_irrefl _ this
  have hηp : |t + η - t| ≤ η := by rw [add_sub_cancel_left, abs_of_pos hη]
  have hηm : |t - η - t| ≤ η := by rw [show t - η - t = -η by ring, abs_neg, abs_of_pos hη]
  obtain ⟨r, hr, hr2, harc⟩ := short_arc X hv (r₁ := min ‖Θ (C (t + η)) - v‖ ‖Θ (C (t - η)) - v‖) (ε := ε / 4)
    (lt_min (hD _ hηp (by linarith)).2 (hD _ hηm (by linarith)).2) (by positivity)
  have hr3 := hr2.trans_le (min_le_left _ _)
  have hr4 := hr2.trans_le (min_le_right _ _)
  have hsm : ∀ᶠ s in 𝓝[≠] t, ‖Θ (C s) - v‖ < r := by
    have := (hd.sub_const v).norm; rw [sub_self, norm_zero] at this
    exact this.eventually_lt_const hr
  -- the crossings
  obtain ⟨b, hb1, hb2, hb3⟩ : ∃ b, t < b ∧ b ≤ t + η ∧ ‖Θ (C b) - v‖ = r := by
    obtain ⟨s, h1, h2⟩ := ((hsm.filter_mono (nhdsWithin_mono t (show Ioi t ⊆ {t}ᶜ from fun x hx => (ne_of_gt hx : x ≠ t)))).and (Ioo_mem_nhdsGT (show t < t + η by linarith))).exists
    have hcont : ContinuousOn (fun s => ‖Θ (C s) - v‖) (Icc s (t + η)) := fun u hu =>
      (hD u (by rw [abs_of_pos (by linarith [hu.1, h2.1])]; linarith [hu.2]) (by linarith [hu.1, h2.1])).1.continuousWithinAt
    obtain ⟨b, hb, hb'⟩ := intermediate_value_Icc h2.2.le hcont ⟨h1.le, hr3.le⟩
    exact ⟨b, h2.1.trans_le hb.1, hb.2, hb'⟩
  obtain ⟨a, ha1, ha2, ha3⟩ : ∃ a, a < t ∧ t - η ≤ a ∧ ‖Θ (C a) - v‖ = r := by
    obtain ⟨s, h1, h2⟩ := ((hsm.filter_mono (nhdsWithin_mono t (show Iio t ⊆ {t}ᶜ from fun x hx => (ne_of_lt hx : x ≠ t)))).and (Ioo_mem_nhdsLT (show t - η < t by linarith))).exists
    have hcont : ContinuousOn (fun s => ‖Θ (C s) - v‖) (Icc (t - η) s) := fun u hu =>
      (hD u (by rw [abs_of_neg (by linarith [hu.2, h2.2])]; linarith [hu.1]) (by linarith [hu.2, h2.2])).1.continuousWithinAt
    obtain ⟨a, ha, ha'⟩ := intermediate_value_Icc' h2.1.le hcont ⟨h1.le, hr4.le⟩
    exact ⟨a, ha.2.trans_lt h2.2, ha.1, ha'⟩
  have hbη : |b - t| ≤ η := by rw [abs_of_pos (by linarith)]; linarith
  have haη : |a - t| ≤ η := by rw [abs_of_neg (by linarith)]; linarith
  have hbK := (H b (hin b hbη)).2.1 hb1.ne'
  have haK := (H a (hin a haη)).2.1 ha1.ne
  obtain ⟨γ, g1, g2, g3, g4⟩ := harc _ _ (X.Θ_norm _ haK) (X.Θ_norm _ hbK) ha3 hb3
  rw [X.φ_Θ _ haK] at g2
  rw [X.φ_Θ _ hbK] at g3 g4
  have hab : 0 < b - a := by linarith
  have hm : ∀ u ∈ Icc a b, (u - a) / (b - a) ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨div_nonneg (by linarith [hu.1]) hab.le, (div_le_one hab).2 (by linarith [hu.2])⟩
  refine ⟨a, b, by linarith, ha1, hb1, by linarith, fun u => γ ((u - a) / (b - a)), g1.comp (by fun_prop) hm, by simpa using g2, by show γ ((b - a) / (b - a)) = C b; rw [div_self hab.ne']; exact g3,
    fun u hu => ⟨(g4 _ (hm u hu)).1, ?_⟩⟩
  have h1 := (g4 _ (hm u hu)).2
  have h2 := (H b (hin b hbη)).2.2
  have h3 := norm_sub_le_norm_sub_add_norm_sub (γ ((u - a) / (b - a))) (C b) (C t)
  simp only; linarith

/-- **Lifting a detour** by a local inverse of `G = F^l` ("Lifting these connecting arcs to `x` gives the same at `x`, by invariance") -/
theorem detour_lift {G : ℂ → ℂ} {J : ℝ → ℂ} {t : ℝ} (hG : AnalyticAt ℂ G (J t)) (hG' : deriv G (J t) ≠ 0) (hGK : ∀ z ∈ K, G z ∈ K) (hJ : ContinuousAt J t)
    (h : DetourAt K (fun s => G (J s)) t) : DetourAt K J t := by
  intro ε hε
  obtain ⟨S, s1, s2, -, s3, s4⟩ := exists_inverse hG hG'
  have hSc : ∀ᶠ w in 𝓝 (G (J t)), ContinuousAt S w := s1.eventually_analyticAt.mono fun w hw => hw.continuousAt
  have hSn : ∀ᶠ w in 𝓝 (G (J t)), ‖S w - J t‖ < ε := by
    have := (s1.continuousAt.sub continuousAt_const).norm.eventually_lt_const (u := ε) (v := ‖S (G (J t)) - J t‖) (by rw [s2, sub_self, norm_zero]; exact hε)
    exact this
  obtain ⟨ε₁, hε₁, H1⟩ := Metric.eventually_nhds_iff_ball.1 (s4.and (hSc.and hSn))
  obtain ⟨ε₂, hε₂, H2⟩ := Metric.eventually_nhds_iff_ball.1 (hJ.eventually s3)
  obtain ⟨a, b, h1, h2, h3, h4, δ, d1, d2, d3, d4⟩ := h (min ε (min ε₁ ε₂)) (by positivity)
  have e0 := min_le_left ε (min ε₁ ε₂)
  have e1 := (min_le_right ε (min ε₁ ε₂)).trans (min_le_left _ _)
  have e2 := (min_le_right ε (min ε₁ ε₂)).trans (min_le_right _ _)
  have hin : ∀ u ∈ Icc a b, δ u ∈ ball (G (J t)) ε₁ := fun u hu => by
    rw [mem_ball_iff_norm]; exact (d4 u hu).2.trans_le e1
  refine ⟨a, b, by linarith, h2, h3, by linarith, fun u => S (δ u), fun u hu => ContinuousAt.comp_continuousWithinAt (g := S) (H1 _ (hin u hu)).2.1 (d1 u hu), ?_, ?_,
    fun u hu => ⟨fun hk => (d4 u hu).1 ?_, (H1 _ (hin u hu)).2.2⟩⟩
  · simp only [d2]; exact H2 a (by rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  · simp only [d3]; exact H2 b (by rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  · have := hGK _ hk
    rwa [(H1 _ (hin u hu)).1] at this

/-! ## 6. Replacing the meeting points by detours -/

variable {F φ Θ : ℂ → ℂ} {K D D' : Set ℂ}

lemma DetourAt.congr {J J' : ℝ → ℂ} {t : ℝ} (h : DetourAt K J t) (he : J =ᶠ[𝓝 t] J') : DetourAt K J' t := by
  intro ε hε
  obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff_ball.1 he
  obtain ⟨a, b, h1, h2, h3, h4, δ, d1, d2, d3, d4⟩ := h (min ε η) (lt_min hε hη)
  have e1 := min_le_left ε η
  have e2 := min_le_right ε η
  refine ⟨a, b, by linarith, h2, h3, by linarith, δ, d1, ?_, ?_, fun u hu => ⟨(d4 u hu).1, ?_⟩⟩
  · rw [d2]; exact H a (by rw [mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  · rw [d3]; exact H b (by rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  · rw [← H t (mem_ball_self hη)]; exact (d4 u hu).2.trans_le e1

open Classical in
/-- `J` with the part on `[a,b]` replaced by `δ` -/
noncomputable def repl (J δ : ℝ → ℂ) (a b : ℝ) (u : ℝ) : ℂ := if u ∈ Icc a b then δ u else J u

lemma repl_cont {J δ : ℝ → ℂ} {a b : ℝ} (hJ : ContinuousOn J (Icc 0 1)) (hδ : ContinuousOn δ (Icc a b)) (h1 : δ a = J a) (h2 : δ b = J b) (hab : a < b) :
    ContinuousOn (repl J δ a b) (Icc 0 1) := by
  classical
  have hfr : frontier (Icc a b) = {a, b} := frontier_Icc hab.le
  refine ContinuousOn.if (p := fun u => u ∈ Icc a b) (f := δ) (g := J) (fun u hu => ?_) (hδ.mono fun u hu => ?_) (hJ.mono inter_subset_left)
  · have h3 : u ∈ frontier (Icc a b) := hu.2
    rw [hfr] at h3
    rcases h3 with h | h
    · rw [h, h1]
    · rw [mem_singleton_iff.1 h, h2]
  · have h3 : u ∈ closure (Icc a b) := hu.2
    rwa [isClosed_Icc.closure_eq] at h3

/-- a change of the curve inside a ball does not change the winding number about the points outside the ball -/
lemma wind_repl {J δ : ℝ → ℂ} {a b η : ℝ} {p x : ℂ} (hJ : ContinuousOn J (Icc 0 1)) (h01 : J 0 = J 1) (hδ : ContinuousOn δ (Icc a b)) (h1 : δ a = J a) (h2 : δ b = J b)
    (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) (hJb : ∀ u ∈ Icc a b, J u ∈ ball p η) (hδb : ∀ u ∈ Icc a b, δ u ∈ ball p η) (hx : x ∉ ball p η)
    (hxJ : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ x) : wind (repl J δ a b) x = wind J x := by
  have hc := repl_cont hJ hδ h1 h2 hab
  have h5 : ∀ {f : ℝ → ℂ}, ContinuousOn f (Icc 0 1) → ContinuousOn (fun z : ℂ => f z.im) (Icc 0 1 ×ℂ Icc 0 1) := fun hf =>
    hf.comp continuous_im.continuousOn fun _ hz => hz.2
  have e0 : repl J δ a b 0 = J 0 := by rw [repl, ite_eq_right (fun h => absurd h.1 (not_le.2 h0a))]
  have e1 : repl J δ a b 1 = J 1 := by rw [repl, ite_eq_right (fun h => absurd h.2 (not_le.2 hb1))]
  refine (FreeHtpy.wind_eq (Y := {x}ᶜ) ?_ (by simp)).symm
  refine ⟨fun z => J z.im + (z.re : ℂ) * (repl J δ a b z.im - J z.im), ?_, fun z hz => ?_, fun t ht => by simp, fun t ht => by simp, fun s hs => by simp [e0, e1, h01]⟩
  · exact (h5 hJ).add ((by fun_prop : Continuous fun z : ℂ => (z.re : ℂ)).continuousOn.mul ((h5 hc).sub (h5 hJ)))
  · obtain ⟨hz1, hz2⟩ := hz
    have hz1' : z.re ∈ Icc (0 : ℝ) 1 := hz1
    have hz2' : z.im ∈ Icc (0 : ℝ) 1 := hz2
    simp only [mem_compl_iff, mem_singleton_iff]
    by_cases h : z.im ∈ Icc a b
    · intro he
      refine hx (he ▸ ?_)
      rw [repl, ite_eq_left h]
      have := (convex_ball p η).add_smul_sub_mem (hJb _ h) (hδb _ h) hz1'
      rwa [Complex.real_smul] at this
    · rw [repl, ite_eq_right h, sub_self, mul_zero, add_zero]; exact hxJ _ hz2'

/-- **The winding argument** [Jas26b, Section 12.4]: "If a point of `K` lay outside, we would replace small neighborhoods of all the meeting points on the curve by these detours,
keeping the winding numbers about this point and about `z₁`. These are different, which contradicts the connectedness of `K`." -/
theorem wind_detours (hK : IsPreconnected K) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) (T : Finset ℝ) : ∀ J : ℝ → ℂ, ContinuousOn J (Icc 0 1) → J 0 = J 1 →
    (∀ t ∈ T, t ∈ Ioo (0 : ℝ) 1) → (∀ t ∈ Icc (0 : ℝ) 1, J t ∈ K → t ∈ T) → (∀ t ∈ T, DetourAt K J t) → (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ x) → (∀ t ∈ Icc (0 : ℝ) 1, J t ≠ y) →
    wind J x = wind J y := by
  classical
  induction T using Finset.induction_on with
  | empty => exact fun J hJ h01 _ h _ _ _ => wind_const hJ h01 hK (fun q hq t ht he => by simpa using h t ht (he ▸ hq)) hx hy
  | insert t T htT ih =>
    intro J hJ h01 hT hm hd hJx hJy
    have ht := hT t (Finset.mem_insert_self t T)
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    set η := min ‖x - J t‖ ‖y - J t‖ with hη
    have hη0 : 0 < η := lt_min (norm_pos_iff.2 (sub_ne_zero.2 (hJx t htI).symm)) (norm_pos_iff.2 (sub_ne_zero.2 (hJy t htI).symm))
    have hxb : x ∉ ball (J t) η := fun h => absurd (mem_ball_iff_norm.1 h) (not_lt.2 (min_le_left _ _))
    have hyb : y ∉ ball (J t) η := fun h => absurd (mem_ball_iff_norm.1 h) (not_lt.2 (min_le_right _ _))
    have h1 : ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 ∧ J s ∈ ball (J t) η ∧ s ∈ ((T : Set ℝ))ᶜ :=
      (show ∀ᶠ s in 𝓝 t, s ∈ Ioo (0 : ℝ) 1 from Ioo_mem_nhds ht.1 ht.2).and (((hJ.continuousAt (Icc_mem_nhds ht.1 ht.2)).eventually (ball_mem_nhds _ hη0)).and (show ∀ᶠ s in 𝓝 t, s ∈ ((T : Set ℝ))ᶜ from T.finite_toSet.isClosed.isOpen_compl.mem_nhds htT))
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 h1
    obtain ⟨a, b, a1, a2, b1, b2, δ, d1, d2, d3, d4⟩ := hd t (Finset.mem_insert_self t T) (min r η) (lt_min hr hη0)
    have er := min_le_left r η
    have eη := min_le_right r η
    have hin : ∀ u ∈ Icc a b, u ∈ ball t r := fun u hu => by
      rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have hab := a2.trans b1
    have ha0 := (H a (hin a ⟨le_rfl, hab.le⟩)).1.1
    have hb1 := (H b (hin b ⟨hab.le, le_rfl⟩)).1.2
    have hJb : ∀ u ∈ Icc a b, J u ∈ ball (J t) η := fun u hu => (H u (hin u hu)).2.1
    have hδb : ∀ u ∈ Icc a b, δ u ∈ ball (J t) η := fun u hu => mem_ball_iff_norm.2 ((d4 u hu).2.trans_le eη)
    have hoff : ∀ z ∈ K, (∀ s ∈ Icc (0 : ℝ) 1, J s ≠ z) → ∀ s ∈ Icc (0 : ℝ) 1, repl J δ a b s ≠ z := fun z hz hJz s hs => by
      rw [repl]; split_ifs with h
      · exact fun he => (d4 s h).1 (he ▸ hz)
      · exact hJz s hs
    rw [← wind_repl hJ h01 d1 d2 d3 ha0 hab hb1 hJb hδb hxb hJx, ← wind_repl hJ h01 d1 d2 d3 ha0 hab hb1 hJb hδb hyb hJy]
    refine ih _ (repl_cont hJ d1 d2 d3 hab) ?_ (fun s hs => hT s (Finset.mem_insert_of_mem hs)) (fun s hs hk => ?_) (fun s hs => ?_) (hoff x hx hJx) (hoff y hy hJy)
    · rw [repl, repl, ite_eq_right (fun h => absurd h.1 (not_le.2 ha0)), ite_eq_right (fun h => absurd h.2 (not_le.2 hb1)), h01]
    · rw [repl] at hk
      split_ifs at hk with h
      · exact absurd hk (d4 s h).1
      · rcases Finset.mem_insert.1 (hm s hs hk) with rfl | h2
        · exact absurd ⟨a2.le, b1.le⟩ h
        · exact h2
    · have hsn : s ∉ Icc a b := fun h => (H s (hin s h)).2.2 hs
      refine (hd s (Finset.mem_insert_of_mem hs)).congr ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hsn] with u hu
      rw [repl, ite_eq_right hu]

/-! ## 7. The data of Section 12.3, and the containment -/

/-- the closed bounded side of the closed curve `J`: the curve with the points about which it winds -/
def side (J : ℝ → ℂ) : Set ℂ := {x | x ∈ J '' Icc 0 1 ∨ wind J x ≠ 0}

/-- **What Section 12.3 has to supply about the transported curve** `J = h(Γ_l)` at `c = ψ_H(μ)`, `F = f_c^n`. `R false`, `R true` are the two rays of `h(Γ₀)` at `α`, with the parameter
`t` such that `F` lowers it by `1` (potential `G₀ 2^{-nt}`). `T` is a finite set that contains the parameters at which `J` meets `K`. The conditions at the points of `T` are only asked for the
points in `K`. -/
structure Marked (F : ℂ → ℂ) (K : Set ℂ) (α : ℂ) (R : Bool → ℝ → ℂ) (l : ℕ) (J : ℝ → ℂ) (T : Set ℝ) : Prop where
  /-- the vertex is in `K` -/
  vertex : α ∈ K
  vertex_noncut : IsPreconnected (K\{α})
  ray_cont : ∀ b, ContinuousOn (R b) (Ici 0)
  ray_inj : ∀ b, InjOn (R b) (Ici 0)
  /-- the rays avoid `K` -/
  ray_off : ∀ b, ∀ t ≥ 0, R b t ∉ K
  /-- the rays are fixed by `F` -/
  ray_fix : ∀ b, ∀ t ≥ 0, F (R b (t + 1)) = R b t
  /-- the rays land at `α` -/
  ray_land : ∀ b, Tendsto (R b) atTop (𝓝 α)
  cont : ContinuousOn J (Icc 0 1)
  closed : J 0 = J 1
  fin : T.Finite
  /-- the base point of the curve is on a cap or inside a ray -/
  base : T ⊆ Ioo 0 1
  /-- `K` meets the curve only at the landing points -/
  meet : ∀ t ∈ Icc (0 : ℝ) 1, J t ∈ K → t ∈ T
  /-- `F^l` maps the landing points to `α` -/
  land : ∀ t ∈ T, J t ∈ K → F^[l] (J t) = α
  /-- `F^l` is univalent near the landing points -/
  univ : ∀ t ∈ T, J t ∈ K → deriv F^[l] (J t) ≠ 0
  /-- before a landing point the curve runs in a lift of one of the rays -/
  left : ∀ t ∈ T, J t ∈ K → ∃ b, ∀ᶠ s in 𝓝[<] t, F^[l] (J s) ∈ R b '' Ici 0
  /-- after a landing point the curve runs in a lift of one of the rays -/
  right : ∀ t ∈ T, J t ∈ K → ∃ b, ∀ᶠ s in 𝓝[>] t, F^[l] (J s) ∈ R b '' Ici 0

/-- a curve that runs in the ray `R` and tends to its landing point has the direction of the ray -/
lemma dir_of_ray {α v : ℂ} {R C : ℝ → ℂ} (hα : α ∈ K) (hR : ContinuousOn R (Ici 0)) (hRK : ∀ t ≥ 0, R t ∉ K) (hv : Tendsto (fun t => Θ (R t)) atTop (𝓝 v))
    {l : Filter ℝ} (hC : Tendsto C l (𝓝 α)) (hCR : ∀ᶠ s in l, C s ∈ R '' Ici 0) : Tendsto (fun s => Θ (C s)) l (𝓝 v) := by
  intro U hU
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hv hU)
  have hc : IsCompact (R '' Icc 0 M) := isCompact_Icc.image_of_continuousOn (hR.mono Icc_subset_Ici_self)
  have hn : α ∉ R '' Icc 0 M := by rintro ⟨t, ht, h⟩; exact hRK t ht.1 (h ▸ hα)
  show ∀ᶠ s in l, Θ (C s) ∈ U
  filter_upwards [hC (hc.isClosed.isOpen_compl.mem_nhds hn), hCR] with s h1 h2
  obtain ⟨t, ht, he⟩ := h2
  rw [← he]
  refine hM t (le_of_not_ge fun h => h1 ⟨t, ⟨ht, h⟩, he⟩)

/-- "**They can be joined outside `K` in every neighborhood of `α`** ... Lifting these connecting arcs to `x` gives the same at `x`, by invariance." -/
theorem Marked.detour {α : ℂ} {R : Bool → ℝ → ℂ} {l : ℕ} {J : ℝ → ℂ} {T : Set ℝ} (M : Marked F K α R l J T) (Y : Dyn deg F K D D') (X : Ext K φ Θ) {t : ℝ} (ht : t ∈ T)
    (hK : J t ∈ K) : DetourAt K J t := by
  obtain ⟨v,hv,hdir⟩ := common_direction X Y M.vertex M.vertex_noncut R M.ray_cont M.ray_inj M.ray_off M.ray_fix M.ray_land
  have hF : Differentiable ℂ F^[l] := Y.F_diff.iterate l
  have ht01 := M.base ht
  have hJt := M.cont.continuousAt (Icc_mem_nhds ht01.1 ht01.2)
  have hKl : ∀ z ∈ K, F^[l] z ∈ K := fun z hz => (show MapsTo F K K from Y.K_inv).iterate l hz
  refine detour_lift (hF.analyticAt _) (M.univ t ht hK) hKl hJt ?_
  have hC : Tendsto (fun s => F^[l] (J s)) (𝓝 t) (𝓝 α) := by
    rw [← M.land t ht hK]; exact ContinuousAt.comp (g := F^[l]) hF.continuous.continuousAt hJt
  obtain ⟨b, hb⟩ := M.left t ht hK
  obtain ⟨b', hb'⟩ := M.right t ht hK
  have hD := hdir
  have hsp : 𝓝[≠] t = 𝓝[<] t ⊔ 𝓝[>] t := by rw [← nhdsWithin_union, Iio_union_Ioi]
  refine detour_dir X hv ?_ ?_ ?_
  · filter_upwards [Ioo_mem_nhds ht01.1 ht01.2] with s hs
    exact ContinuousAt.comp (g := F^[l]) hF.continuous.continuousAt (M.cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
  · rw [hsp, eventually_sup]
    refine ⟨hb.mono ?_, hb'.mono ?_⟩ <;>
    · rintro s ⟨τ, hτ, he⟩
      simp only [← he]; exact M.ray_off _ τ hτ
  · rw [hsp, tendsto_sup]
    exact ⟨dir_of_ray M.vertex (M.ray_cont b) (M.ray_off b) (hD b) (hC.mono_left nhdsWithin_le_nhds) hb,
      dir_of_ray M.vertex (M.ray_cont b') (M.ray_off b') (hD b') (hC.mono_left nhdsWithin_le_nhds) hb'⟩

/-- **Containment** [Jas26b, Section 12.4]: "the small filled Julia set `K` lies in the closed bounded side of `h(Γ_l)`, without any assumption of local connectivity." `z₁` is the critical value. -/
theorem containment {α : ℂ} {R : Bool → ℝ → ℂ} {l : ℕ} {J : ℝ → ℂ} {T : Set ℝ} (M : Marked F K α R l J T) (Y : Dyn deg F K D D') (X : Ext K φ Θ) {z₁ : ℂ} (hz : z₁ ∈ K)
    (hzJ : ∀ t ∈ Icc (0 : ℝ) 1, J t ≠ z₁) (hw : wind J z₁ ≠ 0) : K ⊆ side J := by
  classical
  intro x hx
  by_cases h : x ∈ J '' Icc 0 1
  · exact Or.inl h
  refine Or.inr ?_
  have hfin : {t | t ∈ T ∧ J t ∈ K}.Finite := M.fin.subset fun t ht => ht.1
  rw [wind_detours Y.conn.isPreconnected hx hz hfin.toFinset J M.cont M.closed (fun t ht => M.base (by simpa using ht : t ∈ T ∧ J t ∈ K).1)
    (fun t ht hk => by simpa using ⟨M.meet t ht hk, hk⟩) (fun t ht => ?_) (fun t ht he => h ⟨t, ht, he⟩) hzJ]
  · exact hw
  · obtain ⟨h1, h2⟩ : t ∈ T ∧ J t ∈ K := by simpa using ht
    exact M.detour Y X h1 h2


end GeneralMultibrot.ActualContain
