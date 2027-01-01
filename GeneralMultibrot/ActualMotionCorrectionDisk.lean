/- Degree-neutral actual correction disk, adapted from Kurik
MLC/Centers.lean, Apache-2.0, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
No polynomial-specific or abstract motion hypotheses. -/
module
public import GeneralMultibrot.ActualMotionClosedDiscUniform
public import GeneralMultibrot.MotionPhysicalPolygon
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal NNReal unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2500000
variable {x y z x' : ℂ} {U V : Set ℂ} {ρ : ℂ → ℝ}
lemma ll_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E}
    (hg : LocallyLipschitz g) {φ : E → F} (hφ : ∀ t, ContDiffAt ℝ 1 φ (g t)) : LocallyLipschitz fun t => φ (g t) := by
  intro t
  obtain ⟨K, s, hs, hK⟩ := (hφ t).exists_lipschitzOnWith
  obtain ⟨K', s', hs', hK'⟩ := hg t
  exact ⟨K * K', s' ∩ g ⁻¹' s, inter_mem hs' (hg.continuous.continuousAt.preimage_mem_nhds hs),
    hK.comp (hK'.mono inter_subset_left) fun x hx => hx.2⟩

/-- the image of a path in `U` under a map that is continuous on `U` -/
def mapOn (γ : Path x y) {g : ℂ → ℂ} (hg : ContinuousOn g U) (h : ∀ t, γ t ∈ U) : Path (g x) (g y) :=
  ⟨⟨fun t => g (γ t), hg.comp_continuous γ.continuous h⟩, by simp, by simp⟩

lemma mapOn_extend (γ : Path x y) {g : ℂ → ℂ} (hg : ContinuousOn g U) (h : ∀ t, γ t ∈ U) (s : ℝ) :
    (mapOn γ hg h).extend s = g (γ.extend s) := rfl

lemma extend_mem {γ : Path x y} (h : ∀ t, γ t ∈ U) (s : ℝ) : γ.extend s ∈ U := h _

/-- the point of modulus `ρ` on the radius of `b` -/
noncomputable def rad' (ρ : ℝ) (b : ℂ) : ℂ := ((ρ / ‖b‖ : ℝ) : ℂ) * b

lemma norm_rad' {ρ : ℝ} (hρ : 0 ≤ ρ) {b : ℂ} (hb : b ≠ 0) : ‖rad' ρ b‖ = ρ := by
  have := norm_pos_iff.2 hb
  rw [rad', norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]; field_simp

lemma rad'_sub {ρ : ℝ} (hρ : 0 ≤ ρ) {b b' : ℂ} (hb : b ≠ 0) (hb' : b' ≠ 0) : ‖rad' ρ b - rad' ρ b'‖ ≤ 2 * ρ / ‖b‖ * ‖b - b'‖ := by
  have h1 := norm_pos_iff.2 hb
  have h2 := norm_pos_iff.2 hb'
  have h3 : rad' ρ b - rad' ρ b' = ((ρ / ‖b‖ : ℝ) : ℂ) * (b - b') + ((ρ * (‖b'‖ - ‖b‖) / (‖b‖ * ‖b'‖) : ℝ) : ℂ) * b' := by
    have h1' : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
    have h2' : (‖b'‖ : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    rw [rad', rad']; push_cast; field_simp; ring
  rw [h3]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_div, abs_mul,
    abs_of_nonneg hρ, abs_of_pos (mul_pos h1 h2)]
  have h4 := abs_norm_sub_norm_le b' b
  rw [norm_sub_rev] at h4
  have h5 : ρ * |‖b'‖ - ‖b‖| / (‖b‖ * ‖b'‖) * ‖b'‖ = ρ / ‖b‖ * |‖b'‖ - ‖b‖| := by field_simp
  rw [h5]
  have h6 : ρ / ‖b‖ * |‖b'‖ - ‖b‖| ≤ ρ / ‖b‖ * ‖b - b'‖ := by gcongr
  calc _ ≤ ρ / ‖b‖ * ‖b - b'‖ + ρ / ‖b‖ * ‖b - b'‖ := by linarith
    _ = _ := by ring

/-- a path in `U`, as a path in the subspace `U` -/
def res (γ : Path x y) (h : ∀ t, γ t ∈ U) : Path (⟨x, γ.source ▸ h 0⟩ : U) ⟨y, γ.target ▸ h 1⟩ :=
  ⟨⟨fun t => ⟨γ t, h t⟩, by fun_prop⟩, by simp, by simp⟩

lemma homIn_of_sub {x y : U} {α β : Path x y} (h : α.Homotopic β) :
    HomIn U (α.map continuous_subtype_val) (β.map continuous_subtype_val) := by
  obtain ⟨F⟩ := h
  exact ⟨F.map ⟨_, continuous_subtype_val⟩, fun p => (F p).2⟩

/-- `(α κ) (κ⁻¹ β) ~ α β` in `U` -/
lemma homIn_insert {α : Path x y} {β : Path y z} {κ : Path y x'} (h₁ : ∀ t, α t ∈ U) (h₂ : ∀ t, β t ∈ U) (h₃ : ∀ t, κ t ∈ U) :
    HomIn U (α.trans β) ((α.trans κ).trans (κ.symm.trans β)) := by
  have h : ((res α h₁).trans (res β h₂)).Homotopic (((res α h₁).trans (res κ h₃)).trans ((res κ h₃).symm.trans (res β h₂))) := by
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (res κ h₃)),
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have h3 := homIn_of_sub h
  simp only [Path.map_trans] at h3
  exact h3

lemma len_neg (ρ : ℂ → ℝ) (γ : ℝ → ℂ) : len ρ (fun t => γ (1 - t)) 0 1 = len ρ γ 0 1 := by
  unfold len
  have himg : (fun t : ℝ => 1 - t) '' Icc 0 1 = Icc 0 1 := by simp
  conv_rhs => rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc (f' := fun _ => -1)
    (fun t _ => by simpa using ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt) (fun s _ t _ h => by simpa using h)]
  refine lintegral_congr fun t => ?_
  rw [deriv_comp_const_sub, eNorm_neg]; simp

lemma Short.symm {γ : Path x y} {ℓ : ℝ} (h : Short U ρ γ ℓ) : Short U ρ γ.symm ℓ := by
  obtain ⟨δ, h1, ⟨F, hF⟩, h3⟩ := h
  refine ⟨δ.symm, ?_, ⟨F.symm₂, fun p => hF (p.1, σ p.2)⟩, ?_⟩
  · rw [Path.extend_symm]
    exact h1.comp ((contDiff_const.sub contDiff_id : ContDiff ℝ 1 fun t : ℝ => 1 - t).locallyLipschitz)
  · rw [Path.extend_symm, len_neg]; exact h3

lemma Short.mem {γ : Path x y} {ℓ : ℝ} (h : Short U ρ γ ℓ) (t : I) : γ t ∈ U := by
  obtain ⟨δ, -, h2, -⟩ := h; exact h2.left t

/-- the image under a holomorphic map -/
lemma Short.image {γ : Path x y} {ℓ : ℝ} {Ω : Set ℂ} (h : Short U ρ γ ℓ) (hΩ : IsOpen Ω) (hU : U ⊆ Ω) {Ψ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ Ψ Ω) (hV : MapsTo Ψ U V) {ρ' : ℂ → ℝ} (hρ' : ∀ z, 0 ≤ ρ' z) (hρ : ∀ b ∈ U, ρ' (Ψ b) * ‖deriv Ψ b‖ ≤ ρ b) :
    Short V ρ' (mapOn γ (hd.continuousOn.mono hU) h.mem) ℓ := by
  obtain ⟨δ, h1, h2, h3⟩ := h
  have h5 : ∀ t, δ t ∈ U := h2.right
  refine ⟨mapOn δ (hd.continuousOn.mono hU) h5, ?_, h2.image (hd.continuousOn.mono hU) hV (fun t => rfl) (fun t => rfl), le_trans ?_ h3⟩
  · exact ll_comp (φ := Ψ) h1 fun t => ((hd.analyticAt (hΩ.mem_nhds (hU (extend_mem h5 t)))).contDiffAt.restrict_scalars ℝ)
  · unfold len
    refine setLIntegral_mono_ae' measurableSet_Icc ?_
    filter_upwards [ae_diff h1] with t ht _
    have h6 := extend_mem h5 t
    have h7 : HasDerivAt (mapOn δ (hd.continuousOn.mono hU) h5).extend (deriv δ.extend t • deriv Ψ (δ.extend t)) t :=
      (hd.differentiableAt (hΩ.mem_nhds (hU h6))).hasDerivAt.scomp t ht.hasDerivAt
    rw [mapOn_extend, h7.deriv, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (hρ' _),
      ← ENNReal.ofReal_mul ((mul_nonneg (hρ' _) (norm_nonneg _)).trans (hρ _ h6)), norm_smul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ = ρ' (Ψ (δ.extend t)) * ‖deriv Ψ (δ.extend t)‖ * ‖deriv δ.extend t‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hρ _ h6) (norm_nonneg _)

/-- the initial part of a path can be changed: `α β` against `α' β` -/
lemma homIn_change {α : Path x y} {α' : Path x' y} {β : Path y z} (h₁ : ∀ t, α t ∈ U) (h₂ : ∀ t, α' t ∈ U) (h₃ : ∀ t, β t ∈ U) :
    HomIn U (α.trans β) ((α.trans α'.symm).trans (α'.trans β)) := by
  have := homIn_insert (α := α) (β := β) (κ := α'.symm) h₁ h₃ fun t => h₂ _
  rwa [Path.symm_symm] at this

lemma Short.change {α : Path x y} {α' : Path x' y} {β : Path y z} {a b : ℝ} (h : Short U ρ (α.trans α'.symm) a) (h' : Short U ρ (α'.trans β) b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : ∀ t, α t ∈ U) (h₂ : ∀ t, α' t ∈ U) (h₃ : ∀ t, β t ∈ U) : Short U ρ (α.trans β) (a + b) :=
  (h.trans h' ha hb).congr (homIn_change h₁ h₂ h₃)

/-- Koebe: if `Ψ` is univalent on `D(b, r)` and its image contains no point of `E`, the length element `|dz|/dist(z, E)` at the center
is at most `4 |db| / r`. -/
lemma dens {Ψ : ℂ → ℂ} {E : Set ℂ} (hE : E.Nonempty) {b : ℂ} {r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ Ψ (ball b r))
    (hi : InjOn Ψ (ball b r)) (hav : ∀ w ∈ ball b r, Ψ w ∉ E) : ed E (Ψ b) * ‖deriv Ψ b‖ ≤ 4 / r := by
  have h0 := norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hd hi (mem_ball_self hr))
  have h1 : r * ‖deriv Ψ b‖ / 4 ≤ infDist (Ψ b) E := by
    rw [le_infDist hE]
    intro e he
    by_contra! h
    obtain ⟨w, hw, rfl⟩ := KoebeQuarter.quarter' hr hd hi (mem_ball.2 (by rwa [dist_comm]))
    exact hav w hw he
  have h2 : 0 < infDist (Ψ b) E := lt_of_lt_of_le (by positivity) h1
  rw [ed, ← div_eq_inv_mul, div_le_div_iff₀ h2 hr]
  linarith

open Classical in
/-- radial projection to the disk of radius `ρ` -/
noncomputable def cin (ρ : ℝ) (b : ℂ) : ℂ := if ρ < ‖b‖ then rad' ρ b else b

lemma cin_eq {ρ : ℝ} (hρ : 0 < ρ) (b : ℂ) : cin ρ b = ((ρ / max ρ ‖b‖ : ℝ) : ℂ) * b := by
  unfold cin rad'
  split_ifs with h
  · rw [max_eq_right h.le]
  · rw [max_eq_left (not_lt.1 h), div_self hρ.ne']; simp

lemma continuous_cin {ρ : ℝ} (hρ : 0 < ρ) : Continuous (cin ρ) := by
  have : cin ρ = fun b => ((ρ / max ρ ‖b‖ : ℝ) : ℂ) * b := funext (cin_eq hρ)
  rw [this]
  have h1 : ∀ b : ℂ, max ρ ‖b‖ ≠ 0 := fun b => (lt_of_lt_of_le hρ (le_max_left _ _)).ne'
  exact (continuous_ofReal.comp (continuous_const.div (continuous_const.max continuous_norm) h1)).mul continuous_id

lemma cin_norm {ρ : ℝ} (hρ : 0 < ρ) (b : ℂ) : ‖cin ρ b‖ ≤ ρ := by
  unfold cin
  split_ifs with h
  · rw [norm_rad' hρ.le (norm_pos_iff.1 (hρ.trans h))]
  · exact not_lt.1 h

lemma cin_sub {ρ : ℝ} (hρ : 0 < ρ) {b : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) (hb : ‖b‖ ≤ ρ + δ) : ‖cin ρ b - b‖ ≤ δ := by
  unfold cin
  split_ifs with h
  · have hb0 : 0 < ‖b‖ := hρ.trans h
    have h11 : rad' ρ b - b = (((ρ - ‖b‖) / ‖b‖ : ℝ) : ℂ) * b := by
      have : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
      rw [rad']; push_cast; field_simp
    rw [h11, norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hb0, div_mul_cancel₀ _ hb0.ne', abs_le]
    constructor <;> linarith
  · simpa using hδ

/-- **Bounded correction** (proofs of Lemma 10.6 and of Section 10.5). A path in the closed coordinate disk that stays at distance `η` from
the marks `P`, has its ends in `|b| ≤ 1 - η`, and consists of `N` arcs of diameter at most `η/64`, costs at most `16 N`. -/
theorem disk_short {Ψ : ℂ → ℂ} (hc : ContinuousOn Ψ (closedBall 0 1)) (hd : DifferentiableOn ℂ Ψ (ball 0 1)) (hi : InjOn Ψ (ball 0 1))
    {E : Set ℂ} (hE : E.Nonempty) {P : Set ℂ} (hp : ∀ b ∈ closedBall (0 : ℂ) 1, b ∉ P → Ψ b ∉ E) {a b : ℂ} (κ : Path a b)
    (hκ : ∀ t, κ t ∈ closedBall (0 : ℂ) 1 \ P) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hκη : ∀ t, ∀ p ∈ P, η ≤ ‖κ t - p‖) (ha : ‖a‖ ≤ 1 - η / 2)
    (hb : ‖b‖ ≤ 1 - η / 2) {t : ℕ → ℝ} {N : ℕ} (ht : Monotone t) (h0 : t 0 = 0) (h1 : t N = 1)
    (hs : ∀ i < N, ∀ s ∈ Icc (t i) (t (i + 1)), ‖κ.extend s - κ.extend (t i)‖ ≤ η / 64) :
    Short Eᶜ (ed E) (mapOn κ (hc.mono sdiff_subset) hκ) (16 * N) := by
  set ρ := 1 - η / 2 with hρ
  have hρ0 : 0 < ρ := by linarith
  have e1 : cin ρ a = a := by unfold cin; rw [ite_eq_right (not_lt.2 ha)]
  have e2 : cin ρ b = b := by unfold cin; rw [ite_eq_right (not_lt.2 hb)]
  let κ' : Path a b := (κ.map (continuous_cin hρ0)).cast e1.symm e2.symm
  have hκ' : ∀ s : ℝ, κ'.extend s = cin ρ (κ.extend s) := fun s => rfl
  have hκ1 : ∀ t : I, ‖κ t‖ ≤ 1 := fun t => mem_closedBall_zero_iff.1 (hκ t).1
  have hκs : ∀ s : ℝ, ‖κ.extend s‖ ≤ 1 := fun s => hκ1 _
  have hκp : ∀ s : ℝ, ∀ p ∈ P, η ≤ ‖κ.extend s - p‖ := fun s => hκη _
  have hmv : ∀ s : ℝ, ‖κ'.extend s - κ.extend s‖ ≤ η / 2 := fun s => by
    rw [hκ']; exact cin_sub hρ0 (by linarith) (by have := hκs s; linarith)
  have hV : MapsTo Ψ (closedBall 0 1 \ P) Eᶜ := fun w hw => hp w hw.1 hw.2
  have hh : HomIn (closedBall (0 : ℂ) 1 \ P) κ κ' := by
    refine HomIn.of_segment fun s w hw => ⟨?_, ?_⟩
    · refine (convex_closedBall (0 : ℂ) 1).segment_subset (hκ s).1 ?_ hw
      rw [mem_closedBall_zero_iff]; exact (cin_norm hρ0 _).trans (by linarith)
    · intro hwP
      have h2 : ‖w - κ s‖ ≤ ‖κ' s - κ s‖ := by
        obtain ⟨u, v, hu, hv, huv, rfl⟩ := hw
        have : u • κ s + v • κ' s - κ s = v • (κ' s - κ s) := by rw [smul_sub, show u = 1 - v by linarith, sub_smul, one_smul]; ring
        rw [this, norm_smul, Real.norm_of_nonneg hv]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      have h3 := hκη s w hwP
      have h4 := hmv s
      rw [Path.extend_apply _ s.2, Path.extend_apply _ s.2] at h4
      rw [norm_sub_rev] at h2
      change η ≤ _ at h3
      have h5 : ‖κ' s - κ s‖ ≤ η / 2 := h4
      linarith
  -- the pushed path runs through `N` disks of radius `η/8`
  have hdist : ∀ s : ℝ, ∀ w, ‖w - κ'.extend s‖ < η / 4 → w ∈ ball (0 : ℂ) 1 \ P := fun s w hw => by
    constructor
    · rw [mem_ball_zero_iff]
      have h2 := norm_add_le (w - κ'.extend s) (κ'.extend s)
      rw [sub_add_cancel] at h2
      have h3 : ‖κ'.extend s‖ ≤ ρ := cin_norm hρ0 _
      linarith
    · intro hwP
      have h2 := hκp s w hwP
      have h3 := norm_sub_le_norm_sub_add_norm_sub (κ.extend s) (κ'.extend s) w
      have h4 := hmv s
      rw [norm_sub_rev] at h4 hw
      linarith
  have hlip : ∀ u v : ℂ, ‖v‖ ≤ 1 → ‖u‖ ≤ 1 → ‖cin ρ u - cin ρ v‖ ≤ 4 * ‖u - v‖ := by
    intro u v hv hu
    have hn := norm_nonneg (u - v)
    have key : ∀ u v : ℂ, ‖u‖ ≤ ρ → ρ < ‖v‖ → ‖v‖ ≤ 1 → ‖u - rad' ρ v‖ ≤ 4 * ‖u - v‖ := fun u v h2 h3 h4 => by
      have h5 := cin_sub hρ0 (b := v) (δ := ‖v‖ - ρ) (by linarith) (by linarith)
      unfold cin at h5; rw [ite_eq_left h3] at h5
      have h6 := norm_sub_le_norm_sub_add_norm_sub u v (rad' ρ v)
      have h7 := norm_sub_norm_le v u
      rw [norm_sub_rev] at h5; rw [norm_sub_rev v u] at h7
      linarith [norm_nonneg (u - v)]
    unfold cin
    split_ifs with h2 h3 h3
    · refine (rad'_sub hρ0.le (norm_pos_iff.1 (hρ0.trans h2)) (norm_pos_iff.1 (hρ0.trans h3))).trans ?_
      have : 2 * ρ / ‖u‖ ≤ 4 := by rw [div_le_iff₀ (hρ0.trans h2)]; linarith
      gcongr
    · rw [norm_sub_rev, norm_sub_rev u]; exact key v u (not_lt.1 h3) h2 hu
    · exact key u v (not_lt.1 h2) h3 hv
    · linarith
  have hS : Short (ball (0 : ℂ) 1 \ P) (fun b => ed E (Ψ b) * ‖deriv Ψ b‖) κ' (2 * 8 * N) := by
    -- the density is only used on the balls
    refine short_of_balls κ' ht h0 h1 (c := fun i => κ'.extend (t i)) (r := fun _ => η / 8) (by norm_num) (fun i _ w hw => ?_)
      (fun i _ w hw => ?_) fun i hi' s hs' => ?_
    · exact hdist (t i) w (by rw [mem_ball_iff_norm] at hw; linarith)
    · have hsub : ball w (η / 8) ⊆ ball (0 : ℂ) 1 \ P := fun v hv => hdist (t i) v (by
        rw [mem_ball_iff_norm] at hw hv
        have := norm_sub_le_norm_sub_add_norm_sub v w (κ'.extend (t i))
        linarith)
      refine (dens hE (by linarith) (hd.mono fun v hv => (hsub hv).1) (hi.mono fun v hv => (hsub hv).1) fun v hv =>
        hV ⟨ball_subset_closedBall (hsub hv).1, (hsub hv).2⟩).trans ?_
      gcongr; norm_num
    · rw [mem_ball_iff_norm, hκ', hκ']
      refine (hlip _ _ (hκs _) (hκs _)).trans_lt ?_
      have := hs i hi' s hs'
      linarith
  have h9 := hS.image (V := Eᶜ) (ρ' := ed E) isOpen_ball sdiff_subset hd (fun w hw => hV ⟨ball_subset_closedBall hw.1, hw.2⟩)
    (ed_nonneg E) fun b _ => le_rfl
  have h10 : HomIn Eᶜ (mapOn κ (hc.mono sdiff_subset) hκ) (mapOn κ' (hd.continuousOn.mono sdiff_subset) hS.mem) :=
    hh.image (hc.mono sdiff_subset) hV (fun t => rfl) fun t => rfl
  exact (h9.congr h10).mono (by linarith)


end GeneralMultibrot.ActualMotionQuasisymmetry
