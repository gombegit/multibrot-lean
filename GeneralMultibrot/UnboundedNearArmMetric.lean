/- Copyright (c) 2026 Kaarel Kurik and contributors, Apache-2.0.
Degree-independent disk localization and inward radial clip, from
MLC/ArmLoop.lean §11. A genuine lift with bounded cone and radial
depth lies near its physical radial arm, no model substitution. -/
module
public import GeneralMultibrot.UnboundedDiskMetric
public import GeneralMultibrot.UnboundedCenterPick
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.UnboundedNearArmMetric
set_option maxHeartbeats 2000000
/-- bounded distance from bounded comparison with the deficits -/
lemma dd_bound {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) {T : ℝ} (hT : 0 ≤ T) (h1 : ‖u - v‖ ≤ T * (1 - ‖u‖)) (h2 : ‖u - v‖ ≤ T * (1 - ‖v‖)) :
    dd u v ≤ Real.log (4 * (1 + T ^ 2)) := by
  have a1 := norm_nonneg u
  have a2 := norm_nonneg v
  have h3 : ‖u - v‖ ^ 2 ≤ T ^ 2 * ((1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)) := by
    calc ‖u - v‖ ^ 2 = ‖u - v‖ * ‖u - v‖ := sq _
      _ ≤ T * (1 - ‖u‖) * (T * (1 - ‖v‖)) := mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hT (by linarith))
      _ = T ^ 2 * ((1 - ‖u‖) * (1 - ‖v‖)) := by ring
      _ ≤ _ := by gcongr <;> nlinarith
  have h4 := UnboundedCenterPick.φ_bound hu hv (sq_nonneg T) (by simpa using h3)
  change 1/(2*(1+T^2))≤1-‖UnboundedDiskMetric.Pick.φ v u‖ at h4
  rw [pd_eq_φ,pd_comm] at h4
  have h5 := pd_nonneg u v
  have h6 := pd_lt_one hu hv
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_iff₀ (by linarith)]
  rw [div_le_iff₀ (by positivity)] at h4
  nlinarith

/-- moving radially inwards to the deficit `1/k` -/
lemma exists_radial {k X : ℝ} (hk : 2 ≤ k) {u : ℂ} (hu : ‖u‖ < 1) (hX : 0 ≤ X) (hd : dd 0 u ≤ Real.log k + X) :
    ∃ u' : ℂ, ‖u'‖ < 1 ∧ dd u u' ≤ X ∧ 1 / k ≤ 1 - ‖u'‖ ∧ (u' = u ∨ (1 - ‖u‖ ≤ 1 / k ∧ 1 - ‖u'‖ = 1 / k ∧ ‖u - u'‖ ≤ 1 / k)) := by
  rcases le_or_gt (1 / k) (1 - ‖u‖) with h | h
  · exact ⟨u, hu, by rw [dd_self]; exact hX, h, Or.inl rfl⟩
  · have hk0 : 0 < k := by linarith
    have h1k : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
    set r := 1 - 1 / k with hr
    have hr0 : 0 < r := by linarith
    have hr1 : r < 1 := by
      have : 0 < 1 / k := by positivity
      linarith
    have hn : 0 < ‖u‖ := by linarith
    have hnc : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    set ζ := u / ‖u‖ with hζ
    have hζ1 : ‖ζ‖ = 1 := by rw [hζ, norm_div, norm_real, norm_norm, div_self hn.ne']
    have hζu : ζ * (‖u‖ : ℝ) = u := div_mul_cancel₀ _ hnc
    have e : ∀ t : ℝ, 0 ≤ t → ‖ζ * t‖ = t := fun t ht => by rw [norm_mul, hζ1, one_mul, norm_real, Real.norm_of_nonneg ht]
    have hiso : dd u (ζ * r) = dd ((‖u‖ : ℝ) : ℂ) (r : ℂ) := by
      rw [← hζu, dd, dd]
      have : pd (ζ * (‖u‖ : ℝ)) (ζ * r) = pd ((‖u‖ : ℝ) : ℂ) (r : ℂ) := by
        have hz : conj ζ * ζ = 1 := by rw [conj_mul', hζ1]; simp
        rw [pd, pd, ← mul_sub, norm_mul, hζ1, one_mul, map_mul,
          show conj ζ * conj ((‖u‖ : ℝ) : ℂ) * (ζ * r) = conj ζ * ζ * (conj ((‖u‖ : ℝ) : ℂ) * r) by ring, hz, one_mul]
      rw [hζu] at this ⊢; rw [this]
    have hadd := dd_real hr0.le (show r ≤ ‖u‖ by linarith) hu
    have h0u : dd 0 ((‖u‖ : ℝ) : ℂ) = dd 0 u := by rw [dd, dd, pd_zero, pd_zero, norm_real, norm_norm]
    have h0r : Real.log k ≤ dd 0 (r : ℂ) := by
      rw [dd, pd_zero, norm_real, Real.norm_of_nonneg hr0.le]
      refine Real.log_le_log hk0 ?_
      rw [show 1 - r = 1 / k by rw [hr]; ring, div_div_eq_mul_div, div_one]; nlinarith
    refine ⟨ζ * r, by rw [e r hr0.le]; exact hr1, ?_, ?_, Or.inr ⟨h.le, ?_, ?_⟩⟩
    · rw [hiso, dd_comm]; linarith
    · rw [e r hr0.le, hr]; linarith
    · rw [e r hr0.le, hr]; ring
    · have : u - ζ * r = ζ * ((‖u‖ - r : ℝ) : ℂ) := by
        have h9 : ζ * (‖u‖ : ℂ) = u := hζu
        push_cast; rw [mul_sub, h9]
      rw [this, e _ (by linarith), hr]; linarith


/-- Physical arm from 0 to the half-modulus point x, with actual
parameter t in [0,log 2]. A uniform end cone and deficit suffice. -/
theorem near_arm_metric {C C₉ K:ℝ} (hC:1≤C) (hC₉:1≤C₉) (hK:1≤K):
  ∃ B:ℝ,1≤B∧∀ {k:ℝ},2≤k→∀ {η u:ℂ},‖η‖=1→‖u‖<1→∀ {X:ℝ},0≤X→
    dd 0 u≤Real.log k+X→‖u-η‖≤C*(1/k+(1-‖u‖))→
    ∀ (A:ℝ→ℂ),ContinuousOn A (Icc 0 (Real.log 2))→A 0=0→
      (∀t∈Icc 0 (Real.log 2),‖A t‖<1∧‖A t-η‖≤K*(1-‖A t‖))→
      1/(C₉*k)≤1-‖A (Real.log 2)‖→1-‖A (Real.log 2)‖≤C₉/k→
      ‖A (Real.log 2)-η‖≤C₉/k→∃ t∈Icc 0 (Real.log 2),dd u (A t)≤X+B:=by
  let C₂:=2*C+1
  let T:=C₂+K+(C₂+1)*C₉^2
  have hT:1≤T:=by dsimp [T,C₂];nlinarith [show 0≤(2*C+1+1)*C₉^2 by positivity]
  refine ⟨Real.log (4*(1+T^2))+1,by linarith [Real.log_nonneg (show 1≤4*(1+T^2) by nlinarith)],?_⟩
  intro k hk2 η u hη hu X hX hd h91 A hAc hA0 hA hdefL hdefU hdist
  have hk0:0<k:=by linarith
  obtain ⟨u',hu',h1,h2,h3⟩:=exists_radial hk2 hu hX hd
  have h4:‖u'-η‖≤C₂*(1-‖u'‖):=by
    rcases h3 with rfl|⟨h8,h3,h5⟩
    · exact h91.trans (by dsimp [C₂];nlinarith [mul_le_mul_of_nonneg_left h2 (show 0≤C by linarith)])
    · have h6:‖u'-η‖≤‖u-u'‖+‖u-η‖:=by rw [norm_sub_rev u u'];exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h7:C*(1/k+(1-‖u‖))≤C*(1/k+1/k):=by gcongr
      rw [h3]
      dsimp [C₂];linarith
  suffices h:∃ t∈Icc 0 (Real.log 2),dd u' (A t)≤Real.log (4*(1+T^2)) by
    obtain ⟨t,ht,hn⟩:=h
    exact ⟨t,ht,(dd_tri hu hu' (hA t ht).1).trans (by linarith)⟩
  let x:=A (Real.log 2)
  have htL:0≤Real.log 2:=Real.log_nonneg one_le_two
  rcases le_or_gt ‖u'‖ ‖x‖ with h5|h5
  · obtain ⟨t,ht,h6⟩:=intermediate_value_Icc htL hAc.norm (show ‖u'‖∈Icc ‖A 0‖ ‖x‖ from ⟨by rw [hA0,norm_zero];exact norm_nonneg _,h5⟩)
    simp only at h6
    have h7:‖A t-η‖≤K*(1-‖A t‖):=(hA t ht).2
    rw [h6] at h7
    have h8:‖u'-A t‖≤T*(1-‖u'‖):=by
      have hh:=norm_sub_le_norm_sub_add_norm_sub u' η (A t)
      rw [norm_sub_rev η] at hh
      have hT':C₂+K≤T:=by dsimp [T];linarith [show 0≤(C₂+1)*C₉^2 by dsimp [C₂];positivity]
      exact hh.trans ((add_le_add h4 h7).trans (by rw [←add_mul];exact mul_le_mul_of_nonneg_right hT' (by linarith)))
    exact ⟨t,ht,dd_bound hu' (hA t ht).1 (by linarith) h8 (by rw [h6];exact h8)⟩
  · have hx:‖x‖<1:=(hA _ ⟨htL,le_rfl⟩).1
    have h6:‖u'-x‖≤(C₂+1)*C₉/k:=by
      have hh:=norm_sub_le_norm_sub_add_norm_sub u' η x
      rw [norm_sub_rev η] at hh
      have h7:C₂*(1-‖u'‖)≤C₂*(C₉/k):=by gcongr;linarith
      calc ‖u'-x‖≤C₂*(C₉/k)+C₉/k:=hh.trans (add_le_add (h4.trans h7) hdist)
        _=(C₂+1)*C₉/k:=by ring
    have h8:(C₂+1)*C₉≤T:=by
      have hh:(C₂+1)*C₉≤(C₂+1)*C₉^2:=by gcongr;nlinarith
      dsimp [T];linarith
    refine ⟨Real.log 2,⟨htL,le_rfl⟩,dd_bound hu' hx (by linarith) (h6.trans ?_) (h6.trans ?_)⟩
    · calc (C₂+1)*C₉/k=(C₂+1)*C₉*(1/k):=by ring
        _≤T*(1-‖u'‖):=mul_le_mul h8 h2 (by positivity) (by linarith)
    · calc (C₂+1)*C₉/k=(C₂+1)*C₉^2*(1/(C₉*k)):=by field_simp
        _≤T*(1-‖x‖):=mul_le_mul (by dsimp [T];linarith) hdefL (by positivity) (by linarith)

end GeneralMultibrot.UnboundedNearArmMetric
