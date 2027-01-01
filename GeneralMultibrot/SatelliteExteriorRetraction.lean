/-
Actual Stage F: final exterior radial retraction with a uniform
physical length bound, valid for every compact full connected Julia set.
Degree-neutral estimates adapted from Kurik MLC/Centers.lean §10.5,
Apache-2.0 pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
-/
module
public import GeneralMultibrot.ActualMotionBasinRetraction
public import GeneralMultibrot.ActualCanonicalExteriorPair
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real ENNReal NNReal
open GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ExteriorWinding
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCanonicalExteriorPair
namespace GeneralMultibrot.SatelliteExteriorRetraction
set_option maxHeartbeats 3500000
open Classical in
/-- radial retraction to the disk of radius `ρ` -/
noncomputable def cinn (ρ : ℝ) (b : ℂ) : ℂ := if ρ < ‖b‖ then rad' ρ b else b

lemma norm_cinn {ρ : ℝ} (h0 : 0 < ρ) {b : ℂ} (hb : ρ ≤ ‖b‖) : ‖cinn ρ b‖ = ρ := by
  unfold cinn
  split_ifs with h
  · exact norm_rad' h0.le (norm_pos_iff.1 (h0.trans h))
  · exact le_antisymm (not_lt.1 h) hb

lemma cinn_lip {ρ : ℝ} (h0 : 0 < ρ) {b : ℂ} (hb : ρ ≤ ‖b‖) : ∃ s ∈ 𝓝 b, LipschitzOnWith (4 * ρ.toNNReal / ‖b‖₊) (cinn ρ) s := by
  have hp : 0 < ‖b‖ := h0.trans_le hb
  have key : ∀ b1 b2 : ℂ, ‖b‖ / 2 < ‖b1‖ → ‖b1‖ < 2 * ρ + ‖b‖ → ‖b‖ / 2 < ‖b2‖ → ‖b2‖ ≤ ‖b1‖ → ‖cinn ρ b1 - cinn ρ b2‖ ≤ 4 * ρ / ‖b‖ * ‖b1 - b2‖ ∨
      ‖b2‖ ≤ ρ := by
    intro b1 b2 h2 _ h3 h4
    by_cases h5 : ‖b2‖ ≤ ρ
    · exact Or.inr h5
    · left
      have h5 := not_le.1 h5
      rw [cinn, cinn, ite_eq_left (h5.trans_le h4), ite_eq_left h5]
      refine (rad'_sub h0.le (norm_pos_iff.1 (by linarith)) (norm_pos_iff.1 (by linarith))).trans ?_
      gcongr ?_ * _
      rw [div_le_div_iff₀ (by linarith) hp]; nlinarith
  have key2 : ∀ b1 b2 : ℂ, ‖b‖ / 2 < ‖b1‖ → ‖b‖ / 2 < ‖b2‖ → ‖b2‖ ≤ ‖b1‖ → ‖cinn ρ b1 - cinn ρ b2‖ ≤ 4 * ρ / ‖b‖ * ‖b1 - b2‖ := by
    intro b1 b2 h2 h3 h4
    by_cases h5 : ‖b2‖ ≤ ρ
    · have h6 : (2 : ℝ) ≤ 4 * ρ / ‖b‖ := by rw [le_div_iff₀ hp]; linarith
      have hn := norm_nonneg (b1 - b2)
      have e2 : cinn ρ b2 = b2 := ite_eq_right (not_lt.2 h5)
      rw [e2, cinn]
      split_ifs with h7
      · have h1 : b1 ≠ 0 := norm_pos_iff.1 (by linarith)
        have h10 : ‖rad' ρ b1 - b1‖ = ‖b1‖ - ρ := by
          have h11 : rad' ρ b1 - b1 = (((ρ - ‖b1‖) / ‖b1‖ : ℝ) : ℂ) * b1 := by
            have : (‖b1‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 h1).ne'
            rw [rad']; push_cast; field_simp
          have := norm_pos_iff.2 h1
          rw [h11, norm_mul, norm_real, Real.norm_eq_abs, abs_div, abs_of_neg (by linarith), abs_norm, div_mul_cancel₀ _ this.ne']; ring
        have h12 := norm_add_le (rad' ρ b1 - b1) (b1 - b2)
        rw [sub_add_sub_cancel, h10] at h12
        have h13 := norm_sub_norm_le b1 b2
        nlinarith
      · nlinarith
    · have h5 := not_le.1 h5
      rw [cinn, cinn, ite_eq_left (h5.trans_le h4), ite_eq_left h5]
      refine (rad'_sub h0.le (norm_pos_iff.1 (by linarith)) (norm_pos_iff.1 (by linarith))).trans ?_
      gcongr ?_ * _
      rw [div_le_div_iff₀ (by linarith) hp]; nlinarith
  clear key
  refine ⟨{b' | ‖b‖ / 2 < ‖b'‖}, (isOpen_lt continuous_const continuous_norm).mem_nhds (by simp only [mem_ofPred_eq]; linarith),
    LipschitzOnWith.of_dist_le_mul fun b1 h2 b2 h3 => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]; push_cast; rw [Real.coe_toNNReal _ h0.le]
  rcases le_total ‖b2‖ ‖b1‖ with h | h
  · exact key2 b1 b2 h2 h3 h
  · rw [norm_sub_rev, norm_sub_rev b1]; exact key2 b2 b1 h3 h2 h


section
variable {K:Set ℂ} {Y X:ℂ→ℂ}
/-- the reciprocal of the inverse of the Böttcher coordinate at `∞` -/
noncomputable def gi (Y : ℂ → ℂ) (ζ : ℂ) : ℂ := if ζ = 0 then 0 else (Y ζ⁻¹)⁻¹

lemma one_lt_inv' {ζ : ℂ} (h : ζ ≠ 0) (h1 : ‖ζ‖ < 1) : 1 < ‖ζ⁻¹‖ := by
  rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 h)).2 h1

lemma Y_ne (hY : ExteriorPair K Y X) (h0 : (0:ℂ)∈K) {w : ℂ} (hw : 1 < ‖w‖) : Y w ≠ 0 :=
  fun h=> hY.phi_maps hw (h.symm ▸ h0)

lemma Y_inj (hY : ExteriorPair K Y X) : InjOn Y exterior := fun w hw w' hw' h=>
  (hY.left w hw).symm.trans (congrArg X h |>.trans (hY.left w' hw'))

lemma Y_diff (hY : ExteriorPair K Y X) {w:ℂ} (hw:1<‖w‖):DifferentiableAt ℂ Y w:=
  hY.phi_diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hw)

lemma gi_inj (hY : ExteriorPair K Y X) (h0 : (0:ℂ)∈K) : InjOn (gi Y) (ball 0 1) := by
  intro ζ hζ ζ' hζ' h
  rw [mem_ball_zero_iff] at hζ hζ'
  unfold gi at h
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact absurd h.symm (inv_ne_zero (Y_ne hY h0 (one_lt_inv' h2 hζ')))
  · exact absurd h (inv_ne_zero (Y_ne hY h0 (one_lt_inv' h1 hζ)))
  · have g1 := one_lt_inv' h1 hζ
    have g2 := one_lt_inv' h2 hζ'
    exact inv_injective (Y_inj hY g1 g2 (inv_injective h))

lemma gi_diff (hY : ExteriorPair K Y X) (h0 : (0:ℂ)∈K) : DifferentiableOn ℂ (gi Y) (ball 0 1) := by
  have h1 : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ < 1 → DifferentiableAt ℂ (gi Y) ζ := fun ζ hζ hζ1 => by
    have g1 := one_lt_inv' hζ hζ1
    have h2 : DifferentiableAt ℂ (fun ζ : ℂ => (Y ζ⁻¹)⁻¹) ζ :=
      (DifferentiableAt.comp (g := Y) ζ (Y_diff hY g1) (differentiableAt_inv hζ)).inv (Y_ne hY h0 g1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hζ] with ζ' h3
    exact ite_eq_right h3
  have hc : ContinuousAt (gi Y) 0 := by
    rw [ContinuousAt, show gi Y 0 = 0 from ite_eq_left rfl]
    obtain ⟨l,hl,hn⟩:=hY.phi_norm
    have h2 : Tendsto (fun ζ : ℂ => (Y ζ⁻¹ / ζ⁻¹)⁻¹ * ζ) (𝓝[≠] 0) (𝓝 (l⁻¹ * 0)) :=
      ((hn.comp tendsto_inv₀_nhdsNE_zero).inv₀ hl).mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    rw [mul_zero] at h2
    have h3 : Tendsto (gi Y) (𝓝[≠] 0) (𝓝 0) := by
      refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ hζ
      have hζ : ζ ≠ 0 := hζ
      rw [gi, ite_eq_right hζ, inv_div, div_mul_eq_mul_div, inv_mul_cancel₀ hζ, one_div]
    have h4 : ContinuousWithinAt (gi Y) {0}ᶜ 0 := by rw [ContinuousWithinAt, show gi Y 0 = 0 from ite_eq_left rfl]; exact h3
    have h5 := h4.insert
    have h6 : insert (0 : ℂ) {0}ᶜ = univ := by ext z; simp [em]
    rw [h6, continuousWithinAt_univ] at h5
    have h7 := h5.tendsto; rwa [show gi Y 0 = 0 from ite_eq_left rfl] at h7
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (isOpen_ball.mem_nhds (mem_ball_self one_pos))).1 ⟨fun ζ hζ => ?_, hc⟩
  exact (h1 ζ hζ.2 (mem_ball_zero_iff.1 hζ.1)).differentiableWithinAt

/-- "on `|Ξ| ≥ e` distortion gives `|dz|/|z| ≥ |dΞ|/(C|Ξ|)`" (Section 10.5) -/
lemma ext_log (hY : ExteriorPair K Y X) (h0 : (0:ℂ)∈K) {w : ℂ} (hw : Real.exp 1 ≤ ‖w‖) : ‖Y w‖ ≤ 20 * ‖w‖ * ‖deriv (Y) w‖ := by
  have he := Real.exp_one_gt_d9
  have hw1 : 1 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  set ζ := w⁻¹ with hζ
  have hζ0 : ζ ≠ 0 := inv_ne_zero hw0
  have hζn : ‖ζ‖ ≤ 37 / 100 := by
    rw [hζ, norm_inv]
    calc ‖w‖⁻¹ ≤ (2.71 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ ≤ _ := by norm_num
  have hζ1 : ‖ζ‖ < 1 := by linarith
  have hd := gi_diff hY h0
  have hi := gi_inj hY h0
  have h1 := UnboundedKoebeGrowth.growth hd hi hζ1
  have h2 := (UnboundedKoebeGrowth.distortion hd hi hζ1).2
  have hr : 0 < ‖deriv (gi Y) 0‖ := norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hd hi (mem_ball_self one_pos))
  set r := ‖deriv (gi Y) 0‖
  have e0 : gi Y 0 = 0 := ite_eq_left rfl
  have e1 : gi Y ζ = (Y w)⁻¹ := by rw [gi, ite_eq_right hζ0, hζ, inv_inv]
  have hYn := Y_ne hY h0 hw1
  have e2 : deriv (gi Y) ζ = deriv (Y) w * w ^ 2 / (Y w) ^ 2 := by
    have h3 : HasDerivAt (Y) (deriv (Y) w) ζ⁻¹ := by
      rw [hζ, inv_inv]; exact (Y_diff hY hw1).hasDerivAt
    have h4 := (h3.comp ζ (hasDerivAt_inv hζ0)).inv (by simp only [Function.comp]; rw [hζ, inv_inv]; exact hYn)
    have h5 : HasDerivAt (gi Y) (-(deriv (Y) w * -(ζ ^ 2)⁻¹) / (((Y) ∘ Inv.inv) ζ) ^ 2) ζ := by
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hζ0] with ζ' h3
      exact ite_eq_right h3
    rw [h5.deriv]; simp only [Function.comp]; rw [hζ, inv_inv]; field_simp
  rw [e0, sub_zero, e1, norm_inv] at h1
  rw [e2, norm_div, norm_mul, norm_pow, norm_pow] at h2
  have hy : 0 < ‖Y w‖ := norm_pos_iff.2 hYn
  have hwp : 0 < ‖w‖ := by linarith
  have h3 : ‖ζ‖ = ‖w‖⁻¹ := by rw [hζ, norm_inv]
  -- numerical bounds
  have h4 : r * ‖ζ‖ / (1 - ‖ζ‖) ^ 2 ≤ r * ‖ζ‖ * 3 := by
    rw [div_le_iff₀ (by nlinarith)]
    have : 1 ≤ 3 * (1 - ‖ζ‖) ^ 2 := by nlinarith
    calc r * ‖ζ‖ = r * ‖ζ‖ * 1 := by ring
      _ ≤ r * ‖ζ‖ * (3 * (1 - ‖ζ‖) ^ 2) := by gcongr
      _ = _ := by ring
  have h5 : r * (3 / 20) ≤ r * (1 - ‖ζ‖) / (1 + ‖ζ‖) ^ 3 := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have : (1 + ‖ζ‖) ^ 3 ≤ (137 / 100) ^ 3 := by gcongr; linarith
    nlinarith
  have h6 : r * (3 / 20) * ‖Y w‖ ^ 2 ≤ ‖deriv (Y) w‖ * ‖w‖ ^ 2 := by
    rw [← le_div_iff₀ (by positivity)]; exact h5.trans h2
  have h7 : ‖w‖ ≤ r * 3 * ‖Y w‖ := by
    have h8 := h1.trans h4
    rw [h3, inv_le_comm₀ hy (by positivity), mul_assoc, mul_inv, mul_inv, inv_inv] at h8
    have h9 : r⁻¹ * (‖w‖ * 3⁻¹) * (r * 3) ≤ ‖Y w‖ * (r * 3) := by gcongr
    have h10 : r⁻¹ * (‖w‖ * 3⁻¹) * (r * 3) = ‖w‖ := by field_simp
    linarith
  have h8 : ‖w‖ * ‖Y w‖ ≤ 20 * (‖deriv (Y) w‖ * ‖w‖ ^ 2) := by
    calc ‖w‖ * ‖Y w‖ ≤ r * 3 * ‖Y w‖ * ‖Y w‖ := by gcongr
      _ = 20 * (r * (3 / 20) * ‖Y w‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  refine le_of_mul_le_mul_left ?_ hwp
  calc _ ≤ _ := h8
    _ = _ := by ring
end


section
variable {K:Set ℂ} {Y X:ℂ→ℂ} {Γ:ℂ→ℝ}
open Classical in
/-- the retraction to heights at most `1` -/
noncomputable def Ro (Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  if h : ∃ w : ℂ, Real.exp 1 < ‖w‖ ∧ Y w = z then Y (rad' (Real.exp 1) h.choose) else z

lemma Ro_chart (hY : ExteriorPair K Y X) (h0 : (0:ℂ)∈K) (hΓ : ∀ w∈exterior, Γ (Y w)=Real.log ‖w‖) (hpos : ∀ z, 0<Γ z→z∉K) {w : ℂ} (hw : 1 < ‖w‖) : Ro Y (Y w) = Y (cinn (Real.exp 1) w) := by
  have he := Real.exp_one_gt_d9
  unfold Ro cinn
  split_ifs with h h' h'
  · obtain ⟨h1, h2⟩ := h.choose_spec
    have g1 : 1 < ‖h.choose‖ := by linarith
    rw [Y_inj hY g1 hw h2]
  · obtain ⟨h1, h2⟩ := h.choose_spec
    have g1 : 1 < ‖h.choose‖ := by linarith
    rw [Y_inj hY g1 hw h2] at h1
    exact absurd h1 h'
  · exact absurd ⟨w, h', rfl⟩ h
  · rfl

lemma Ro_id (hY : ExteriorPair K Y X) (h0 : (0:ℂ)∈K) (hΓ : ∀ w∈exterior, Γ (Y w)=Real.log ‖w‖) (hpos : ∀ z, 0<Γ z→z∉K) {z : ℂ} (hz : Γ z ≤ 1) : Ro Y z = z := by
  unfold Ro
  rw [dite_eq_right]
  rintro ⟨w, h1, rfl⟩
  have he := Real.exp_one_gt_d9
  have g1 : 1 < ‖w‖ := by linarith
  rw [hΓ _ g1] at hz
  have := (Real.lt_log_iff_exp_lt (by linarith)).2 h1
  linarith

/-- the value of `Ro` at heights at least `1` -/
lemma Ro_high (hY : ExteriorPair K Y X) (h0 : (0:ℂ)∈K) (hΓ : ∀ w∈exterior, Γ (Y w)=Real.log ‖w‖) (hpos : ∀ z, 0<Γ z→z∉K) {z : ℂ} (hz : 1 ≤ Γ z) : ∃ w : ℂ, Real.exp 1 ≤ ‖w‖ ∧ Y w = z ∧ Ro Y z = Y (cinn (Real.exp 1) w) ∧
    Γ (Ro Y z) = 1 := by
  have he := Real.exp_one_gt_d9
  obtain ⟨w, hw, rfl⟩ : ∃ w∈exterior,Y w=z := ⟨X z,hY.theta_maps (hpos z (by linarith)),hY.right z (hpos z (by linarith))⟩
  change 1<‖w‖ at hw
  rw [hΓ _ hw, Real.le_log_iff_exp_le (by linarith)] at hz
  have h2 := norm_cinn (Real.exp_pos 1) hz
  refine ⟨w, hz, rfl, Ro_chart hY h0 hΓ hpos hw, ?_⟩
  have h3 : 1 < ‖cinn (Real.exp 1) w‖ := by rw [h2]; linarith
  rw [Ro_chart hY h0 hΓ hpos hw, hΓ _ h3, h2, Real.log_exp]

/-- the retraction to heights at most `1` increases lengths at most by a constant factor -/
lemma Ro_local (hY : ExteriorPair K Y X) (h0 : (0:ℂ)∈K) (hΓ : ∀ w∈exterior, Γ (Y w)=Real.log ‖w‖) (hpos : ∀ z, 0<Γ z→z∉K) {W : Set ℂ} (hW : W.Finite) (hW0 : (0 : ℂ) ∈ W) (hWK : ∀ e ∈ W, Γ e = 0) (hΓc:Continuous Γ) {z : ℂ} (hz : z ∉ W) :
    ∃ M : ℝ≥0, (∃ s ∈ 𝓝 z, LipschitzOnWith M (Ro Y) s) ∧ M * ed W (Ro Y z) ≤ 4000 * ed W z := by
  have he := Real.exp_one_gt_d9
  have he' := Real.exp_one_lt_d9
  have hed := ed_nonneg W z
  rcases lt_or_ge (Γ z) 1 with h1 | h1
  · refine ⟨1, ⟨{z | Γ z < 1}, (isOpen_lt (hΓc) continuous_const).mem_nhds h1, fun a ha b hb => ?_⟩, ?_⟩
    · rw [Ro_id hY h0 hΓ hpos (le_of_lt ha), Ro_id hY h0 hΓ hpos (le_of_lt hb), ENNReal.coe_one, one_mul]
    · rw [Ro_id hY h0 hΓ hpos h1.le, NNReal.coe_one, one_mul]; linarith
  · obtain ⟨w, hw, rfl, hR, -⟩ := Ro_high hY h0 hΓ hpos h1
    have hw1 : 1 < ‖w‖ := by linarith
    have hop : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hd : DifferentiableOn ℂ Y {w : ℂ | 1 < ‖w‖} := hY.phi_diff
    have hi : InjOn Y {w : ℂ | 1 < ‖w‖} := Y_inj hY
    have hn := norm_cinn (Real.exp_pos 1) hw
    set w' := cinn (Real.exp 1) w with hw'
    have hw'1 : w' ∈ {w : ℂ | 1 < ‖w‖} := by show 1 < ‖w'‖; rw [hn]; linarith
    have hL := chart_lip hop hd hi (show w ∈ {w : ℂ | 1 < ‖w‖} from hw1) hw'1 (cinn_lip (Real.exp_pos 1) hw) (R := Ro Y) (by
      filter_upwards [hop.mem_nhds hw1] with b hb
      exact Ro_chart hY h0 hΓ hpos hb)
    refine ⟨_, hL, ?_⟩
    have hd1 := norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn hop hd hi hw1)
    have hd2 := norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn hop hd hi hw'1)
    have hwp : 0 < ‖w‖ := by linarith
    have hYp : 0 < ‖Y w‖ := norm_pos_iff.2 (Y_ne hY h0 hw1)
    have hlog := ext_log hY h0 hw
    have hWn : W.Nonempty := ⟨0, hW0⟩
    have hz' : 0 < infDist (Y w) W := (hW.isClosed.notMem_iff_infDist_pos hWn).1 hz
    have h2 : ‖Y w‖⁻¹ ≤ ed W (Y w) := by
      refine inv_anti₀ hz' ((infDist_le_dist_of_mem hW0).trans ?_)
      rw [dist_zero_right]
    have hsub : ball w' 1 ⊆ {w : ℂ | 1 < ‖w‖} := fun b hb => by
      have h3 := norm_sub_norm_le w' b
      rw [mem_ball_iff_norm, norm_sub_rev] at hb
      show 1 < ‖b‖
      rw [hn] at h3; linarith
    have h3 : ed W (Y w') ≤ 4 / ‖deriv (Y) w'‖ := by
      have h4 : ‖deriv (Y) w'‖ / 4 ≤ infDist (Y w') W := by
        rw [le_infDist hWn]
        intro e hew
        by_contra! h5
        have h50 : e ∈ ball ((Y) w') (1 * ‖deriv (Y) w'‖ / 4) := by rw [mem_ball, dist_comm, one_mul]; exact h5
        obtain ⟨b, hb, h6⟩ := KoebeQuarter.quarter' one_pos (hd.mono hsub) (hi.mono hsub) h50
        have h7 := hWK e hew
        have h8 : 1 < ‖b‖ := hsub hb
        rw [← h6] at h7
        rw [hΓ _ h8] at h7
        linarith [Real.log_pos h8]
      rw [ed, inv_le_comm₀ (lt_of_lt_of_le (by positivity) h4) (by positivity), inv_div]; exact h4
    rw [hR]
    push_cast
    rw [Real.coe_toNNReal _ (Real.exp_pos 1).le]
    set D := ‖deriv (Y) w‖
    set D' := ‖deriv (Y) w'‖
    calc 2 * D' * (4 * Real.exp 1 / ‖w‖ * (2 * D⁻¹)) * ed W (Y w') ≤ 2 * D' * (4 * Real.exp 1 / ‖w‖ * (2 * D⁻¹)) * (4 / D') := by gcongr
      _ = 64 * Real.exp 1 * (‖w‖ * D)⁻¹ := by field_simp; ring
      _ ≤ 64 * Real.exp 1 * (20 * ‖Y w‖⁻¹) := by
        gcongr
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have : ‖Y w‖⁻¹ * ‖Y w‖ = 1 := inv_mul_cancel₀ hYp.ne'
        calc (1 : ℝ) = ‖Y w‖⁻¹ * ‖Y w‖ := this.symm
          _ ≤ ‖Y w‖⁻¹ * (20 * ‖w‖ * D) := by gcongr
          _ = _ := by ring
      _ ≤ 4000 * ‖Y w‖⁻¹ := by
        have := inv_pos.2 hYp
        nlinarith
      _ ≤ _ := by gcongr
end
end GeneralMultibrot.SatelliteExteriorRetraction
