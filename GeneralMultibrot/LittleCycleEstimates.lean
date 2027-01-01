/-
Actual all-degree finite-prefix inverse estimates and a local
omitted-value relative-motion bound obtained solely from Koebe's quarter
theorem. The latter replaces the full growth theorem in PbG.not_to.
-/
module

public import GeneralMultibrot.LittleCycleDynamics
public import GeneralMultibrot.KoebeQuarter

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.LittleCycleDynamics

namespace GeneralMultibrot.LittleCycleEstimates

/-- A root close to the old marked root, with a genuine degree-dependent
    power of the old radius. The numerical constant is uniform in d≥2. -/
theorem root_near {d : ℕ} (hd : 2 ≤ d) {v a : ℂ} (hv : v ≠ 0) :
    ∃ b : ℂ, b^d = a ∧ ‖b-v‖*‖v‖^(d-1) ≤ 6*‖a-v^d‖ := by
  let δ := ‖a-v^d‖
  let R := ‖v‖
  have hR : 0 < R := norm_pos_iff.2 hv
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hdR0 : 0 < (d:ℝ) := by linarith
  have hdC : (d:ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hpow : R^d = R^(d-1)*R := by
    rw [← pow_succ]
    congr 1
    omega
  by_cases hδ : δ ≤ R^d/2
  · let u : ℂ := (a-v^d)/(v^d)
    have hu : ‖u‖ = δ/R^d := by rw [show u = _ from rfl,norm_div,norm_pow]
    have hu2 : ‖u‖ ≤ 1/2 := by
      rw [hu,div_le_iff₀ (pow_pos hR _)]
      linarith
    have hu1 : 1+u ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one (hu2.trans_lt (by norm_num)))
    let L := Complex.log (1+u)/(d:ℂ)
    have hL : ‖L‖ ≤ 1 := by
      have hlog := Complex.norm_log_one_add_half_le_self hu2
      rw [show L = _ from rfl,norm_div,Complex.norm_natCast,div_le_iff₀ hdR0]
      nlinarith
    let b := v*Complex.exp L
    have hb : b^d = a := by
      rw [show b = _ from rfl,mul_pow,← Complex.exp_nat_mul,show (d:ℂ)*L = Complex.log (1+u) by dsimp [L]; field_simp,Complex.exp_log hu1]
      dsimp [u]
      field_simp [hv]
      ring
    refine ⟨b,hb,?_⟩
    have he : b-v = v*(Complex.exp L-1) := by dsimp [b]; ring
    have hlog := Complex.norm_log_one_add_half_le_self hu2
    have hL' : ‖L‖ ≤ (3/2:ℝ)*‖u‖/(d:ℝ) := by
      rw [show L = _ from rfl,norm_div,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hlog hdR0.le
    rw [he,norm_mul]
    calc
      _ ≤ R*(2*‖L‖)*R^(d-1) := by
        gcongr
        exact Complex.norm_exp_sub_one_le hL
      _ ≤ R*(2*((3/2:ℝ)*‖u‖/(d:ℝ)))*R^(d-1) := by gcongr
      _ = 3*δ/(d:ℝ) := by
        rw [hu,hpow]
        field_simp
        <;> ring
      _ ≤ 6*δ := by
        rw [div_le_iff₀ hdR0]
        nlinarith [norm_nonneg (a-v^d)]
  · obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a (by omega : 0 < d)
    refine ⟨b,hb,?_⟩
    have hba : ‖b‖^d = ‖a‖ := by rw [← norm_pow,hb]
    have hA : ‖a‖ ≤ δ+R^d := by
      calc
        ‖a‖ = ‖(a-v^d)+v^d‖ := by rw [sub_add_cancel]
        _ ≤ _ := by rw [← norm_pow]; exact norm_add_le _ _
    have hlarge : R^d < 2*δ := by push Not at hδ; linarith
    by_cases hbr : ‖b‖ ≤ R
    · calc
        ‖b-v‖*‖v‖^(d-1) ≤ (2*R)*R^(d-1) := by
          gcongr
          exact (norm_sub_le _ _).trans (by linarith)
        _ = 2*R^d := by rw [hpow]; ring
        _ ≤ 6*δ := by linarith [norm_nonneg (a-v^d)]
    · have hvb : R ≤ ‖b‖ := le_of_not_ge hbr
      have he : ‖b‖*R^(d-1) ≤ ‖b‖^d := by
        rw [show ‖b‖^d = ‖b‖*‖b‖^(d-1) by rw [← pow_succ'] ; congr 1; omega]
        gcongr
      calc
        ‖b-v‖*‖v‖^(d-1) ≤ (2*‖b‖)*R^(d-1) := by
          gcongr
          exact (norm_sub_le _ _).trans (by linarith)
        _ ≤ 2*‖b‖^d := by nlinarith
        _ ≤ 6*δ := by rw [hba]; linarith

/-- Pull a target back through any finite prefix uniformly separated from
    the actual critical point. The uniform lower rate λ=κ^(d−1)/6
    works for every finite prefix, rather than assuming a degree-two sign. -/
theorem back_near {d : ℕ} (hd : 2 ≤ d) (c : ℂ) {κ : ℝ} (hκ : 0 < κ)
    (y : ℂ) : ∀ (N : ℕ) (x : ℂ), (∀ j < N, κ ≤ ‖(criticalIter d c)^[j] x‖) →
      ∃ w, (criticalIter d c)^[N] w = y ∧
        ‖w-x‖*(κ^(d-1)/6)^N ≤ ‖y-(criticalIter d c)^[N] x‖
  | 0,x,_ => ⟨y,rfl,by simp⟩
  | N+1,x,h => by
    obtain ⟨w,h1,h2⟩ := back_near hd c hκ y N (criticalIter d c x)
      (fun j hj => by rw [← iterate_succ_apply]; exact h (j+1) (by omega))
    have hx : x ≠ 0 := norm_pos_iff.1 (hκ.trans_le (h 0 (by omega)))
    obtain ⟨b,h3,h4⟩ := root_near hd (v := x) (a := w-c) hx
    refine ⟨b,?_,?_⟩
    · rw [iterate_succ_apply,show criticalIter d c b = w by unfold criticalIter; rw [h3]; ring,h1]
    · rw [iterate_succ_apply,pow_succ',← mul_assoc]
      apply le_trans ?_ h2
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have he : ‖b-x‖*κ^(d-1) ≤ 6*‖w-criticalIter d c x‖ := by
        have hp := pow_le_pow_left₀ hκ.le (h 0 (by omega)) (d-1)
        have hh := (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans h4
        have hEq : w-c-x^d = w-criticalIter d c x := by unfold criticalIter; ring
        simpa only [hEq] using hh
      rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ)<6)]
      linarith

/-- Difference of two degree-d iterates on a bounded orbit segment. -/
theorem iter_lip {d : ℕ} (hd : 2 ≤ d) (c : ℂ) {R : ℝ} {x b : ℂ}
    (hR : 1 ≤ R) (hx : ∀ j, ‖(criticalIter d c)^[j] x‖ ≤ R)
    (hb : ∀ j, ‖(criticalIter d c)^[j] b‖ ≤ R) :
    ∀ N : ℕ, ‖(criticalIter d c)^[N] x-(criticalIter d c)^[N] b‖ ≤
      ((d:ℝ)*R^(d-1))^N*‖x-b‖ := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc]
    let u := (criticalIter d c)^[N] x
    let v := (criticalIter d c)^[N] b
    have hdif : ∀ w ∈ closedBall (0:ℂ) R, DifferentiableAt ℂ (criticalIter d c) w :=
      fun w _ => (hasDerivAt_criticalIter d c w).differentiableAt
    have hD : ∀ w ∈ closedBall (0:ℂ) R, ‖fderiv ℂ (criticalIter d c) w‖ ≤ (d:ℝ)*R^(d-1) := by
      intro w hw
      rw [← norm_deriv_eq_norm_fderiv,(hasDerivAt_criticalIter d c w).deriv,norm_mul,Complex.norm_natCast,norm_pow]
      rw [mem_closedBall_zero_iff] at hw
      gcongr
    have h := (convex_closedBall (0:ℂ) R).norm_image_sub_le_of_norm_fderiv_le hdif hD
      (show v ∈ closedBall 0 R by exact mem_closedBall_zero_iff.2 (hb N))
      (show u ∈ closedBall 0 R by exact mem_closedBall_zero_iff.2 (hx N))
    exact h.trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-- Quantitative local relative movement of a univalent inverse branch
    omitting a point. Quarter theorem at each nearby point plus the mean
    value estimate gives the required linear bound; no full Koebe growth
    theorem is needed. -/
theorem omitted_relative_motion {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 1)) (hi : InjOn G (ball 0 1))
    {b : ℂ} (hb : ∀ z ∈ ball (0:ℂ) 1, G z ≠ b)
    {t : ℂ} (ht : ‖t‖ ≤ 1/16) :
    ‖G t-G 0‖ ≤ 16*‖G 0-b‖*‖t‖ := by
  let s := ‖t‖
  let D := closedBall (0:ℂ) s
  have hs : 0 ≤ s := norm_nonneg _
  have hD : IsCompact D := isCompact_closedBall _ _
  have hDsub : D ⊆ ball 0 1 := closedBall_subset_ball (ht.trans_lt (by norm_num))
  obtain ⟨a,ha,hmax⟩ := hD.exists_isMaxOn ⟨0,mem_closedBall_self hs⟩
    ((hG.continuousOn.mono hDsub).sub continuousOn_const).norm
  let M := ‖G a-b‖
  have hM : 0 ≤ M := norm_nonneg _
  have hDbound : ∀ w ∈ D, ‖fderiv ℂ G w‖ ≤ 8*M := by
    intro w hw
    have hw' : ‖w‖ ≤ s := mem_closedBall_zero_iff.1 hw
    have hsub : ball w (1/2) ⊆ ball (0:ℂ) 1 := by
      intro z hz
      rw [mem_ball_zero_iff]
      have hz' := (mem_ball_iff_norm.mp hz)
      have hh := norm_add_le (z-w) w
      rw [sub_add_cancel] at hh
      linarith
    have hquarter := KoebeQuarter.quarter' (by norm_num : 0 < (1/2:ℝ)) (hG.mono hsub) (hi.mono hsub)
    have hD1 : ‖deriv G w‖/8 ≤ ‖G w-b‖ := by
      by_contra! h
      have hbmem : b ∈ ball (G w) ((1/2:ℝ)*‖deriv G w‖/4) := by
        rw [mem_ball,dist_eq_norm,norm_sub_rev]
        linarith
      obtain ⟨z,hz,he⟩ := hquarter hbmem
      exact hb z (hsub hz) he
    have hM' : ‖G w-b‖ ≤ M := hmax hw
    rw [← norm_deriv_eq_norm_fderiv]
    linarith
  have hdiff : ∀ w ∈ D, DifferentiableAt ℂ G w := fun w hw =>
    hG.differentiableAt (isOpen_ball.mem_nhds (hDsub hw))
  have hMbound : M ≤ 2*‖G 0-b‖ := by
    have ha' : ‖a‖ ≤ s := mem_closedBall_zero_iff.1 ha
    have h := (convex_closedBall (0:ℂ) s).norm_image_sub_le_of_norm_fderiv_le
      hdiff hDbound (show (0:ℂ) ∈ D from mem_closedBall_self hs) ha
    have h1 : ‖G a-b‖ ≤ ‖G a-G 0‖+‖G 0-b‖ := by
      calc ‖G a-b‖ = ‖(G a-G 0)+(G 0-b)‖ := by congr 1; ring
           _ ≤ _ := norm_add_le _ _
    have h2 : 8*M*‖a‖ ≤ M/2 := by
      have ht' : ‖a‖ ≤ 1/16 := ha'.trans ht
      nlinarith
    change M ≤ ‖G a-G 0‖+‖G 0-b‖ at h1
    simp only [sub_zero] at h
    linarith
  have htD : t ∈ D := mem_closedBall_zero_iff.2 le_rfl
  have he := (convex_closedBall (0:ℂ) s).norm_image_sub_le_of_norm_fderiv_le
    hdiff hDbound (show (0:ℂ) ∈ D from mem_closedBall_self hs) htD
  simp only [sub_zero] at he
  calc
    _ ≤ 8*M*‖t‖ := he
    _ ≤ 16*‖G 0-b‖*‖t‖ := by
      have hh := mul_le_mul_of_nonneg_right hMbound (norm_nonneg t)
      nlinarith

end GeneralMultibrot.LittleCycleEstimates
