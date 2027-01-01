/- Quantitative disks and finite short chains in their prescribed
original lift. Port of degree-neutral Kurik BuS, pinned 1927e00. -/
module
public import GeneralMultibrot.ActualB10BoundedPathClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualB10BoundedPathClass
set_option maxHeartbeats 2400000

def Self (A:ℂ→ℂ):Prop:=DifferentiableOn ℂ A (ball 0 1)∧MapsTo A (ball 0 1) (ball 0 1)

lemma seg_path {x:ℂ}(hx:‖x‖<1):
    ∃g:ℝ→ℂ,Continuous g∧MapsTo g (Icc 0 1) (ball 0 1)∧g 0=0∧g 1=x:=
  ⟨fun t:ℝ=>0+(t:ℂ)*(x-0),by fun_prop,segment_maps (mem_ball_self one_pos) (mem_ball1.2 hx),by simp,by simp⟩

theorem br_of (D : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ L ≥ (0 : ℝ), ∀ (Φ : ℂ → ℂ) (O : Set ℂ), DifferentiableOn ℂ Φ (ball 0 1) → ∀ A : ℂ → ℂ, Self A → ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → dd a b ≤ D → (∀ z, ‖z‖ < 1 → dd a z < D + ε → Φ (A z) ∈ O) → Br Φ O L (A a) (A b) := by
  rcases lt_or_ge D 0 with hD | hD
  · exact ⟨0, le_rfl, fun Φ O _ A _ a b ha hb h _ => absurd (dd_nonneg ha hb) (by linarith)⟩
  set E := Real.exp D with hE
  have E1 : 1 ≤ E := Real.one_le_exp hD
  set E' := Real.exp (D + ε) with hE'
  have EE : E < E' := Real.exp_lt_exp.2 (by linarith)
  set r := (E - 1) / (E + 1) with hr
  set s := (E' - 1) / (E' + 1) with hs
  have r0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have rs : r < s := by rw [hr, hs, div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have s0 : 0 < s := r0.trans_lt rs
  have s1 : s < 1 := by rw [hs, div_lt_one (by linarith)]; linarith
  have q1 : r / s < 1 := (div_lt_one s0).2 rs
  have q0 : 0 ≤ r / s := div_nonneg r0 s0.le
  refine ⟨Real.log ((1 + r / s) / (1 - r / s)), Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith), fun Φ O hΦ A hA a b ha hb hab hz => ?_⟩
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  set b' := mob (-a) b with hb'
  have b1 : ‖b'‖ < 1 := norm_mob_lt ha' hb
  have b2 : ‖b'‖ ≤ r := by
    have h1 := Real.exp_le_exp.2 (show dd 0 b' ≤ D by rw [← dd_mob]; exact hab)
    rw [exp_dd_zero b1, Pick.E, div_le_iff₀ (by linarith)] at h1
    rw [hr, le_div_iff₀ (by linarith)]; nlinarith
  have s2 : ∀ z : ℂ, ‖z‖ < 1 → ‖(s : ℂ) * z‖ < s := fun z hz => by rw [norm_mul, norm_real, Real.norm_of_nonneg s0.le]; nlinarith
  have s3 : ∀ z : ℂ, ‖z‖ < 1 → dd a (mob a (s * z)) < D + ε := fun z hz => by
    have h1 := s2 z hz
    have h2 : ‖(s : ℂ) * z‖ < 1 := h1.trans s1
    have h3 : dd a (mob a (s * z)) = dd 0 (s * z) := by
      have := dd_mob_mob ha (x := 0) (y := s * z) (by simp) h2
      rwa [mob_zero] at this
    rw [h3, ← Real.exp_lt_exp, exp_dd_zero h2, Pick.E, div_lt_iff₀ (by linarith)]
    have h4 := h1
    rw [hs, lt_div_iff₀ (by linarith)] at h4
    change 1 + ‖(s : ℂ) * z‖ < E' * (1 - ‖(s : ℂ) * z‖)
    rw [← hs] at h4; nlinarith
  have mm : Self fun z => A (mob a (s * z)) := by
    have h1 : Self fun z : ℂ => (s : ℂ) * z := ⟨by fun_prop, fun z hz => mem_ball1.2 ((s2 z (mem_ball1.1 hz)).trans s1)⟩
    have h2 : Self (mob a) := ⟨differentiableOn_mob ha, fun z hz => mem_ball1.2 (norm_mob_lt ha (mem_ball1.1 hz))⟩
    exact ⟨hA.1.comp (h2.1.comp h1.1 h1.2) (h2.2.comp h1.2),hA.2.comp (h2.2.comp h1.2)⟩
  have nb : ‖b' / s‖ ≤ r / s := by rw [norm_div, norm_real, Real.norm_of_nonneg s0.le]; exact div_le_div_of_nonneg_right b2 s0.le
  have nb1 : ‖b' / s‖ < 1 := nb.trans_lt q1
  obtain ⟨g, gc, gm, g0, g1⟩ := seg_path nb1
  have sc : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 s0.ne'
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun z => A (mob a (s * z)) := ⟨_, rfl⟩
  rw [← hF] at mm
  have F0 : F 0 = A a := by rw [hF]; simp only [mul_zero, mob_zero]
  have F1 : F (b' / s) = A b := by
    rw [hF]; beta_reduce; rw [mul_div_cancel₀ _ sc, hb', mob_neg_mob ha hb]
  have F2 : ∀ z ∈ ball (0 : ℂ) 1, Φ (F z) ∈ O := fun z hz' => by
    rw [hF]; exact hz _ (norm_mob_lt ha ((s2 z (mem_ball1.1 hz')).trans s1)) (s3 z (mem_ball1.1 hz'))
  refine ⟨F ∘ g, ⟨mm.1.continuousOn.comp gc.continuousOn gm, mm.2.comp gm, by rw [Function.comp_apply, g0, F0], by rw [Function.comp_apply, g1, F1]⟩, ?_⟩
  · refine bp_map (G := Φ ∘ F) (g := g) (hΦ.comp mm.1 mm.2) F2 gc.continuousOn gm ?_
    rw [g0, g1, ← Real.exp_le_exp, exp_dd_zero nb1, Pick.E, Real.exp_log (div_pos (by linarith) (by linarith)), div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- a chain of short steps. `R x x'` = `x'` is a position to which the point `x` is moved -/
theorem br_chain (C : ℝ) {c₀ : ℝ} (hc : 0 < c₀) : ∃ k : ℕ, ∀ (Φ : ℂ → ℂ) (O : Set ℂ) (R : ℂ → ℂ → Prop) (L : ℝ), 0 ≤ L → (∀ x, ‖x‖ < 1 → ∃ x', R x x') →
    (∀ x y x' y', ‖x‖ < 1 → ‖y‖ < 1 → dd 0 x ≤ C → dd 0 y ≤ C → dd x y ≤ c₀ → R x x' → R y y' → Br Φ O L x' y') →
    ∀ a b a' b', ‖a‖ < 1 → ‖b‖ < 1 → dd 0 a ≤ C → dd 0 b ≤ C → R a a' → R b b' → Br Φ O (k * L) a' b' := by
  obtain ⟨r, r1, hr⟩ := norm_le_of_dd (R := 0) (S := C) one_pos
  -- short steps
  obtain ⟨T, T0, hT⟩ : ∃ T > 0, ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 → ‖x‖ ≤ max r 0 → ‖y‖ ≤ max r 0 → ‖x - y‖ ≤ T → dd x y ≤ c₀ := by
    set r' := max r 0
    have r1' : r' < 1 := max_lt r1 one_pos
    have hK : IsCompact (closedBall (0 : ℂ) r' ×ˢ closedBall (0 : ℂ) r') := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hsub : closedBall (0 : ℂ) r' ⊆ ball 0 1 := closedBall_subset_ball r1'
    have := hK.uniformContinuousOn_of_continuous (dd_continuousOn.mono (prod_mono hsub hsub))
    obtain ⟨δ, d0, hd⟩ := Metric.uniformContinuousOn_iff.1 this c₀ hc
    refine ⟨δ / 2, by positivity, fun x y _ _ hx hy hxy => ?_⟩
    have mx : x ∈ closedBall (0 : ℂ) r' := mem_closedBall_zero_iff.2 hx
    have my : y ∈ closedBall (0 : ℂ) r' := mem_closedBall_zero_iff.2 hy
    have := hd (x, y) ⟨mx, my⟩ (x, x) ⟨mx, mx⟩ (by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm, dist_eq_norm]; linarith)
    rw [Real.dist_eq, dd_self, sub_zero] at this
    exact (le_abs_self _).trans this.le
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / T)
  have k0 : (0 : ℝ) < k := (by positivity : 0 < 2 / T).trans hk
  refine ⟨k, fun Φ O R L hL hR step a b a' b' ha hb hac hbc haa hbb => ?_⟩
  set x : ℕ → ℂ := fun i => a + ((i / k : ℝ) : ℂ) * (b - a) with hx
  have mi : ∀ i ≤ k, ((i / k : ℝ)) ∈ Icc (0 : ℝ) 1 := fun i hi => ⟨by positivity, (div_le_one k0).2 (by exact_mod_cast hi)⟩
  have xl : ∀ i ≤ k, ‖x i‖ < 1 := fun i hi => mem_ball1.1 (segment_maps (mem_ball1.2 ha) (mem_ball1.2 hb) (mi i hi))
  have nle : ∀ {z : ℂ}, ‖z‖ < 1 → dd 0 z ≤ C → ‖z‖ ≤ r := fun {z} h1 h2 => hr 0 z (by simp) h1 h2
  have xr : ∀ i ≤ k, ‖x i‖ ≤ max ‖a‖ ‖b‖ := fun i hi => by
    have h := (convex_closedBall (0 : ℂ) (max ‖a‖ ‖b‖)) (mem_closedBall_zero_iff.2 (le_max_left _ _)) (mem_closedBall_zero_iff.2 (le_max_right _ _)) (sub_nonneg.2 (mi i hi).2) (mi i hi).1 (by ring)
    rw [mem_closedBall_zero_iff] at h
    convert h using 2
    simp only [x, Complex.real_smul]; push_cast; ring
  have mono0 : ∀ {z w : ℂ}, ‖z‖ < 1 → ‖w‖ < 1 → ‖z‖ ≤ ‖w‖ → dd 0 z ≤ dd 0 w := fun {z w} h1 h2 h => by
    rw [← Real.exp_le_exp, exp_dd_zero h1, exp_dd_zero h2, Pick.E, Pick.E, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have xc : ∀ i ≤ k, dd 0 (x i) ≤ C := fun i hi => by
    rcases le_max_iff.1 (xr i hi) with h | h
    · exact (mono0 (xl i hi) ha h).trans hac
    · exact (mono0 (xl i hi) hb h).trans hbc
  have x0 : x 0 = a := by simp [x]
  have xk : x k = b := by simp only [x]; rw [div_self k0.ne']; simp
  have key : ∀ i ≤ k, 1 ≤ i → ∀ y, R (x i) y → Br Φ O (i * L) a' y := fun i => by
    have close : ∀ i, i + 1 ≤ k → dd (x i) (x (i + 1)) ≤ c₀ := fun i hi => by
      have hi' : i ≤ k := by omega
      refine hT _ _ (xl _ hi') (xl _ hi) ((nle (xl _ hi') (xc _ hi')).trans (le_max_left _ _)) ((nle (xl _ hi) (xc _ hi)).trans (le_max_left _ _)) ?_
      have e : x i - x (i + 1) = -((1 / k : ℝ) : ℂ) * (b - a) := by simp only [x]; push_cast; field_simp; ring
      rw [e, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg (by positivity)]
      have h2 : ‖b - a‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
      have h3 := (div_lt_iff₀ T0).1 hk
      calc 1 / (k : ℝ) * ‖b - a‖ ≤ 1 / k * 2 := by gcongr
        _ ≤ T := by rw [one_div, inv_mul_le_iff₀ k0]; linarith
    induction i with
    | zero => intro _ h; omega
    | succ i ih =>
      intro hi _ y hy
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · have := step _ _ _ _ (xl 0 (by omega)) (xl 1 hi) (xc 0 (by omega)) (xc 1 hi) (close 0 hi) (by rw [x0]; exact haa) hy
        exact this.le (by simp)
      · obtain ⟨z, hz⟩ := hR (x i) (xl i (by omega))
        refine ((ih (by omega) h0 z hz).trans (step _ _ _ _ (xl i (by omega)) (xl (i + 1) hi) (xc i (by omega)) (xc _ hi) (close i hi) hz hy)).le ?_
        push_cast; linarith
  exact key k le_rfl (by exact_mod_cast k0) b' (by rw [xk]; exact hbb)

end GeneralMultibrot.ActualB10BoundedPathClass
