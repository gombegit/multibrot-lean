/- General-degree actual branched pullback hyperbolic diameter bound, adapted from Kaarel Kurik,
MLC/TwoCoords.lean, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
The degree-dependent branch cost and actual centered ball are explicit. -/
module
public import GeneralMultibrot.SatelliteTwoCoordsMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real UpperHalfPlane
namespace GeneralMultibrot.SatelliteTwoCoords
noncomputable def branchCost (d:ℕ) : ℝ := Real.log (2*(d:ℝ))
noncomputable def landingCost (η:ℝ) : ℝ := Real.log ((1+η)/(1-η))
noncomputable def interiorCost (d:ℕ) (η:ℝ) : ℝ := branchCost d+landingCost η
noncomputable def COm (d:ℕ) (η:ℝ) (CB:ℕ) : ℝ := 2^(2*CB+1)*(8+4*interiorCost d η+3*branchCost d)
lemma branchCost_pos {d:ℕ}(hd:2≤d) : 0<branchCost d := by
  unfold branchCost
  apply Real.log_pos
  have : (2:ℝ)≤d := by exact_mod_cast hd
  linarith
lemma landingCost_nonneg {η:ℝ}(hη:0≤η)(hη1:η<1) : 0≤landingCost η := by
  unfold landingCost
  apply Real.log_nonneg
  rw [le_div_iff₀ (by linarith)]
  linarith
lemma interiorCost_pos {d:ℕ}(hd:2≤d){η:ℝ}(hη:0≤η)(hη1:η<1) : 0 < interiorCost d η :=
  add_pos_of_pos_of_nonneg (branchCost_pos hd) (landingCost_nonneg hη hη1)

theorem inverse_diameter {d:ℕ} (hd:2≤d) {ρ η:ℝ} (hρ:0<ρ) (hρ1:ρ<1) (hη:0≤η) (hη1:η<1) (Q : Polynomial ℂ) (hQ : Q.natDegree ≠ 0) {F : ℂ → ℂ} (hFQ : ∀ z, F z = Q.eval (z ^ d))
    {D : Set ℂ} {ϕ Φ : ℂ → ℂ} (hΦ : Conf Φ D) (hΦI : Φ I = 0) (hΦη : Φ (cay ((ρ:ℂ)*(η:ℂ))) = F 0) (hFD : MapsTo F D D)
    (hcrit : ∀ z, Q.derivative.eval (z ^ d) = 0 → ∀ i, F^[i + 1] z ∉ D)
    (hϕ : ∀ z ∈ D, ϕ (F z) = ϕ z + 1) (hϕ0 : ϕ 0 = 0) {CB : ℕ}
    (hCB : ∀ w∈ball (0:ℂ) 1, ‖ϕ (Φ (cay ((ρ:ℂ)*w)))‖ < CB)
    {a m : ℕ} (hma : m < a) {Ω : Set ℂ}
    (hΩ : Ω = connectedComponentIn {z | z ∈ D ∧ ϕ z ∈ ball (a : ℂ) (m + 1 / 2)} (F^[a] 0))
    (hu : ∀ j : ℕ, ‖(j : ℂ) - a‖ < m + 1 / 2 → F^[j] 0 ∈ Ω)
    {φ₀ : ℂ → ℂ} (hφ₀ : Conf φ₀ Ω) (hφ₀ϕ : ∀ w ∈ Hp, ϕ (φ₀ w) = a + (m + 1 / 2) * chi w)
    (L : ℕ) {p : ℂ} (hp : F^[L] p ∈ Ω) :
    (∃ φ, Conf φ (connectedComponentIn (F^[L] ⁻¹' Ω) p)) ∧
      ∀ z ∈ connectedComponentIn (F^[L] ⁻¹' Ω) p, ∀ w ∈ connectedComponentIn (F^[L] ⁻¹' Ω) p,
        ‖ϕ (F^[L] z) - a‖ ≤ m → ‖ϕ (F^[L] w) - a‖ ≤ m →
          hypDist (connectedComponentIn (F^[L] ⁻¹' Ω) p) z w ≤ COm d η CB * (m + 1) := by
  have hFc : Continuous F := by
    have : F = fun z => Q.eval (z ^ d) := funext hFQ
    rw [this]; exact Q.continuous.comp (continuous_pow d)
  have hΩs : Ω ⊆ {z | z ∈ D ∧ ϕ z ∈ ball (a : ℂ) (m + 1 / 2)} := hΩ ▸ connectedComponentIn_subset _ _
  have h0D : (0 : ℂ) ∈ D := hΦI ▸ hΦ.mem I_mem
  have hiD : ∀ z ∈ D, ∀ j, F^[j] z ∈ D ∧ ϕ (F^[j] z) = ϕ z + j := fun z hz j => by
    induction j with
    | zero => simp [hz]
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hFD ih.1, by rw [hϕ _ ih.1, ih.2]; push_cast; ring⟩
  have hϕu : ∀ j, ϕ (F^[j] 0) = j := fun j => by rw [(hiD 0 h0D j).2, hϕ0, zero_add]
  have hint : ∀ j : ℕ, ‖(j : ℂ) - a‖ < m + 1 / 2 → a ≤ j + m ∧ j ≤ a + m := fun j hj => by
    have e : (j : ℂ) - a = ((j - a : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hj
    have h1 : (a : ℝ) < j + m + 1 := by linarith [hj.1]
    have h2 : (j : ℝ) < a + m + 1 := by linarith [hj.2]
    have h1' : a < j + m + 1 := by exact_mod_cast h1
    have h2' : j < a + m + 1 := by exact_mod_cast h2
    omega
  have hint' : ∀ j : ℕ, a ≤ j + m → j ≤ a + m → ‖(j : ℂ) - a‖ ≤ m := fun j h1 h2 => by
    have e : (j : ℂ) - a = ((j - a : ℝ) : ℂ) := by push_cast; ring
    have h1' : (a : ℝ) ≤ j + m := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ a + m := by exact_mod_cast h2
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  -- the chain of components
  set x : ℕ → ℂ := fun j => F^[L - j] p with hx
  have hxj : ∀ j ≤ L, F^[j] (x j) ∈ Ω := fun j hj => by
    rw [hx]; dsimp only
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj]; exact hp
  have hxs : ∀ j < L, x j = F (x (j + 1)) := fun j hj => by
    have e : L - j = (L - (j + 1)) + 1 := by omega
    change F^[L - j] p = F (F^[L - (j + 1)] p)
    rw [e, Function.iterate_succ_apply']
  set V : ℕ → Set ℂ := fun j => connectedComponentIn (F^[j] ⁻¹' Ω) (x j) with hV
  have hVs : ∀ j, V j ⊆ F^[j] ⁻¹' Ω := fun j => connectedComponentIn_subset _ _
  have hVsucc : ∀ j < L, V (j + 1) = connectedComponentIn (F ⁻¹' V j) (x (j + 1)) := fun j hj => by
    rw [hV]; dsimp only
    rw [comp_succ hFc j (hxj _ hj), ← hxs j hj]
  have hVF : ∀ j < L, ∀ z ∈ V (j + 1), F z ∈ V j := fun j hj z hz => by
    rw [hVsucc j hj] at hz; exact of_mem_comp hz
  -- one step
  have stepc : ∀ j < L, ∀ φ, Conf φ (V j) → (0 : ℂ) ∉ V (j + 1) →
      ∃ ψ, Conf ψ (V (j + 1)) ∧ ∀ w ∈ Hp, F (ψ w) = φ w := by
    intro j hj φ hφ h0
    set P := Q.comp (Polynomial.X ^ d) with hP
    have hPF : ∀ z, P.eval z = F z := fun z => by rw [hP, hFQ]; simp
    have hPF' : (fun z => P.eval z) = F := funext hPF
    have hPd : P.natDegree ≠ 0 := by
      rw [hP, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
      exact Nat.mul_ne_zero hQ (by omega)
    have hpV : P.eval (x (j + 1)) ∈ V j := by
      rw [hPF, ← hxs j hj]; exact mem_connectedComponentIn (hxj j hj.le)
    have hVe : connectedComponentIn (P.eval ⁻¹' V j) (x (j + 1)) = V (j + 1) := by
      rw [hVsucc j hj, ← hPF']
    obtain ⟨ψ, h1, h2, -⟩ := lift_component P hPd hφ hpV (by
      rw [hVe]
      intro y hy hy0
      have h3 : P.derivative.eval y = (d:ℂ) * y^(d-1) * Q.derivative.eval (y ^ d) := by
        rw [hP, Polynomial.derivative_comp]
        simp [Polynomial.derivative_X_pow]
      rw [h3] at hy0
      rcases mul_eq_zero.1 hy0 with h4 | h4
      · have hdC : (d:ℂ)≠0 := by exact_mod_cast (show d≠0 by omega)
        have hp := (mul_eq_zero.1 h4).resolve_left hdC
        have : y = 0 := by by_contra hny; exact pow_ne_zero _ hny hp
        exact h0 (this ▸ hy)
      · exact hcrit y h4 j (hΩs (hVs _ hy)).1)
    exact ⟨ψ, hVe ▸ h1, fun w hw => by rw [← hPF]; exact h2 w hw⟩
  have stepb : ∀ j < L, ∀ φ, Conf φ (V j) → (0 : ℂ) ∈ V (j + 1) → φ I = F 0 →
      ∃ ψ, Conf ψ (V (j + 1)) ∧ ψ I = 0 ∧ ∀ w ∈ Hp, F (ψ w) = φ (cay (chi w ^ d)) := by
    intro j hj φ hφ h0 hφI
    have hVe : connectedComponentIn ((fun z => Q.eval (z ^ d)) ⁻¹' V j) 0 = V (j + 1) := by
      rw [← (funext hFQ : F = fun z => Q.eval (z ^ d)), hVsucc j hj]
      rw [hVsucc j hj] at h0
      exact (connectedComponentIn_eq h0).symm
    obtain ⟨ψ, h1, h2, h3⟩ := lift_branch (by omega : 0<d) Q hQ hφ (by rw [hφI,hFQ,zero_pow (by omega : d≠0)]) (by
      intro y hy hy0
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq y (by omega : 0<d)
      rw [← hz] at hy0
      have h4 : F z ∈ V j := by rw [hFQ, hz]; exact of_mem_comp hy
      have h5 := hVs j h4
      rw [mem_preimage, ← Function.iterate_succ_apply] at h5
      exact hcrit z hy0 j (hΩs h5).1)
    exact ⟨ψ, hVe ▸ h1, h2, fun w hw => by rw [hFQ]; exact h3 w hw⟩
  have hV0 : V 0 = Ω := by
    have h1 : x 0 ∈ Ω := hxj 0 (Nat.zero_le _)
    have h2 : IsPreconnected Ω := hφ₀.isPreconnected
    rw [hV]; dsimp only
    rw [Function.iterate_zero, preimage_id]
    exact Subset.antisymm (connectedComponentIn_subset _ _) (h2.subset_connectedComponentIn h1 subset_rfl)
  have hconf : ∀ j ≤ L, ∃ φ, Conf φ (V j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨φ₀, hV0.symm ▸ hφ₀⟩
    | succ j ih =>
      intro hj
      obtain ⟨φ, hφ⟩ := ih (by omega)
      by_cases h0 : (0 : ℂ) ∈ V (j + 1)
      · obtain ⟨φ', h1, h2⟩ := hφ.exists_center (hVF j hj 0 h0)
        obtain ⟨ψ, h3, -⟩ := stepb j hj φ' h1 h0 h2
        exact ⟨ψ, h3⟩
      · obtain ⟨ψ, h3, -⟩ := stepc j hj φ hφ h0
        exact ⟨ψ, h3⟩
  -- the diameters
  set K : ℕ → Set ℂ := fun j => {z | z ∈ V j ∧ ‖ϕ (F^[j] z) - a‖ ≤ m} with hK
  have hKF : ∀ j < L, ∀ z ∈ K (j + 1), F z ∈ K j := fun j hj z hz =>
    ⟨hVF j hj z hz.1, by have := hz.2; rwa [Function.iterate_succ_apply] at this⟩
  have hbr : ∀ j < L, (0 : ℂ) ∈ V (j + 1) → (a ≤ j + 1 + m ∧ j + 1 ≤ a + m) ∧ F 0 ∈ K j := by
    intro j hj h0
    have h1 := (hΩs (hVs _ h0)).2
    rw [hϕu, mem_ball, dist_eq_norm] at h1
    have h2 := hint _ h1
    have h3 := hint' _ h2.1 h2.2
    refine ⟨h2, hVF j hj 0 h0, ?_⟩
    rw [← Function.iterate_succ_apply, hϕu]; exact h3
  have tri : ∀ j ≤ L, ∀ x ∈ V j, ∀ y ∈ V j, ∀ z ∈ V j,
      hypDist (V j) x z ≤ hypDist (V j) x y + hypDist (V j) y z ∧ hypDist (V j) x y = hypDist (V j) y x := by
    intro j hj x hx y hy z hz
    obtain ⟨φ, hφ⟩ := hconf j hj
    have e1 : φ (⟨_, hφ.inv_mem hx⟩ : ℍ) = x := hφ.map_inv hx
    have e2 : φ (⟨_, hφ.inv_mem hy⟩ : ℍ) = y := hφ.map_inv hy
    have e3 : φ (⟨_, hφ.inv_mem hz⟩ : ℍ) = z := hφ.map_inv hz
    rw [← e1, ← e2, ← e3, hφ.hypDist_eq, hφ.hypDist_eq, hφ.hypDist_eq, hφ.hypDist_eq]
    exact ⟨dist_triangle _ _ _, dist_comm _ _⟩
  -- (18.2)
  have h182 : ∀ j < L, (0 : ℂ) ∈ V (j + 1) → ∀ z ∈ V (j + 1),
      hypDist (V (j + 1)) 0 z ≤ hypDist (V j) (F 0) (F z) + branchCost d := by
    intro j hj h0 z hz
    obtain ⟨φ, hφ⟩ := hconf j hj.le
    obtain ⟨φ', h1, h2⟩ := hφ.exists_center (hVF j hj 0 h0)
    obtain ⟨ψ, h3, h4, h5⟩ := stepb j hj φ' h1 h0 h2
    set w : ℍ := ⟨_, h3.inv_mem hz⟩ with hw
    have e1 : ψ w = z := h3.map_inv hz
    have hs : chi w ^ d ∈ ball (0 : ℂ) 1 := by
      have := chi_mem (coe_mem w)
      rw [mem_ball_zero_iff] at this ⊢; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) this (by omega : d≠0)
    set b : ℍ := ⟨_, cay_mem hs⟩ with hb
    have e2 : φ' b = F z := by rw [← e1]; exact (h5 w (coe_mem w)).symm
    have e3 : ψ (UpperHalfPlane.I : ℍ) = 0 := by rw [UpperHalfPlane.coe_I, h4]
    have e4 : φ' (UpperHalfPlane.I : ℍ) = F 0 := by rw [UpperHalfPlane.coe_I, h2]
    calc hypDist (V (j + 1)) 0 z = dist UpperHalfPlane.I w := by rw [← e1, ← e3, h3.hypDist_eq]
      _ = dist w UpperHalfPlane.I := dist_comm _ _
      _ ≤ dist b UpperHalfPlane.I + branchCost d := dist_pow_le (by omega : 0<d) w b rfl
      _ = dist UpperHalfPlane.I b + branchCost d := by rw [dist_comm]
      _ = _ := by rw [← e2, ← e4, h1.hypDist_eq]
  -- the ball `B`
  have hBcay : ∀ w∈ball (0:ℂ) 1,(ρ:ℂ)*w∈ball (0:ℂ) 1 := fun w hw=>by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ.le]
    nlinarith [norm_nonneg w]
  set ιB : ℂ→ℂ := fun w=>Φ (cay ((ρ:ℂ)*w)) with hιB
  have hιd : DifferentiableOn ℂ ιB (ball 0 1) :=
    hΦ.diff.comp (cay_diff.comp (by fun_prop) hBcay) fun w hw=>cay_mem (hBcay w hw)
  have hιϕ : ∀ w∈ball (0:ℂ) 1,ιB w∈D ∧ ‖ϕ (ιB w)‖<CB := fun w hw=>
    ⟨hΦ.mem (cay_mem (hBcay w hw)),hCB w hw⟩
  have hηb : (η:ℂ)∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonneg hη]
    exact hη1
  have hιη : ιB (η:ℂ)=F 0 := hΦη
  have hin : ∀ j ≤ L, 1 ≤ j → a + CB ≤ j + m → j + CB ≤ a + m → F 0 ∈ V j →
      (0 : ℂ) ∈ V j ∧ hypDist (V j) (F 0) 0 ≤ landingCost η := by
    intro j hj hj1 h1 h2 h0
    have hB : ιB '' ball 0 1 ⊆ V j := by
      have hc : IsPreconnected (ιB '' ball 0 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image _ hιd.continuousOn
      refine comp_mem_eq hc ?_ ⟨(η:ℂ), hηb, hιη⟩ h0
      · rw [← image_subset_iff, hΩ]
        have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
        refine comp_mem_eq (hc.image _ (hFc.iterate j).continuousOn) ?_
          ⟨0, ⟨0, h00, by rw [hιB]; simp [cay_zero, hΦI]⟩, rfl⟩ ?_
        · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          obtain ⟨h3, h4⟩ := hιϕ w hw
          refine ⟨(hiD _ h3 j).1, ?_⟩
          rw [(hiD _ h3 j).2, mem_ball, dist_eq_norm]
          have e : ϕ (ιB w) + j - a = ϕ (ιB w) + ((j - a : ℝ) : ℂ) := by push_cast; ring
          have h5 : |(j - a : ℝ)| ≤ m - CB := by
            have h1' : (a : ℝ) + CB ≤ j + m := by exact_mod_cast h1
            have h2' : (j : ℝ) + CB ≤ a + m := by exact_mod_cast h2
            rw [abs_le]; constructor <;> linarith
          rw [e]
          refine (norm_add_le _ _).trans_lt ?_
          rw [Complex.norm_real, Real.norm_eq_abs]; linarith
        · rw [← hΩ]
          exact hu j ((hint' j (by omega) (by omega)).trans_lt (by linarith))
    have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hι0 : ιB 0 = 0 := by rw [hιB]; simp [cay_zero, hΦI]
    have h0V : (0 : ℂ) ∈ V j := hB ⟨0, h00, hι0⟩
    refine ⟨h0V, ?_⟩
    obtain ⟨φ, hφ⟩ := hconf j hj
    obtain ⟨ψ, h3, h4⟩ := hφ.exists_center h0V
    -- Schwarz' lemma for the inclusion of `B`
    set q : ℂ → ℂ := fun w => chi (Conf.inv ψ (ιB w)) with hq
    have hqd : DifferentiableOn ℂ q (ball 0 1) :=
      chi_diff.comp (h3.inv_diff.comp hιd fun w hw => hB (mem_image_of_mem _ hw)) fun w hw =>
        h3.inv_mem (hB (mem_image_of_mem _ hw))
    have hqm : MapsTo q (ball 0 1) (closedBall 0 1) := fun w hw =>
      ball_subset_closedBall (chi_mem (h3.inv_mem (hB (mem_image_of_mem _ hw))))
    have hq0 : q 0 = 0 := by
      rw [hq]; dsimp only
      have h6 := h3.inv_map I_mem
      rw [h4] at h6
      rw [hι0, h6, chi_I]
    have h5 := Complex.norm_le_norm_of_mapsTo_ball hqd hqm hq0 (z := (η:ℂ)) (mem_ball_zero_iff.1 hηb)
    set w : ℍ := ⟨_,h3.inv_mem h0⟩ with hw
    have h7 : ‖chi w‖≤η := by
      have e : q (η:ℂ)=chi w := by rw [hq]; dsimp only; rw [hιη]
      rw [e] at h5
      simpa [Complex.norm_real,Real.norm_of_nonneg hη] using h5
    have e1 : ψ w = F 0 := h3.map_inv h0
    have e3 : ψ (UpperHalfPlane.I : ℍ) = 0 := by rw [UpperHalfPlane.coe_I, h4]
    calc hypDist (V j) (F 0) 0 = dist w UpperHalfPlane.I := by rw [← e1, ← e3, h3.hypDist_eq]
      _ ≤ _ := by
        rw [dist_I,landingCost]
        have hnn := norm_nonneg (chi w)
        refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
  -- assemble
  refine ⟨by have := hconf L le_rfl; simpa [hV, hx] using this, ?_⟩
  have main := recursion (CB := CB) (L := L) hma (branchCost_pos hd) (interiorCost_pos hd hη hη1) (D := fun j X => ∀ z ∈ K j, ∀ w ∈ K j, hypDist (V j) z w ≤ X)
    (R := fun j X => ∀ z ∈ K j, hypDist (V j) 0 z ≤ X) (br := fun j => (0 : ℂ) ∈ V j)
    (fun j X Y h hXY z hz w hw => (h z hz w hw).trans hXY) (fun j X Y h hXY z hz => (h z hz).trans hXY)
    ?_ ?_ ?_ ?_ ?_ L le_rfl
  · intro z hz w hw hz' hw'
    have h1 : V L = connectedComponentIn (F^[L] ⁻¹' Ω) p := by simp [hV, hx]
    rw [← h1] at hz hw ⊢
    refine (main z ⟨hz, hz'⟩ w ⟨hw, hw'⟩).trans ?_
    have e : COm d η CB * (m + 1) = 2 ^ (2 * CB + 1) * ((8 + 4 * interiorCost d η + 3 * branchCost d) * (m + 1)) := by
      rw [COm]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * m + 1 by linarith)
    have l2 : 0 < branchCost d := branchCost_pos hd
    have l7 : 0 < interiorCost d η := interiorCost_pos hd hη hη1
    nlinarith [mul_nonneg hm0 l2.le]
  · -- the diameter of `K_a(m)` in `Ω`
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have key : ∀ z ∈ K 0, ∃ w : ℍ, φ₀ w = z ∧ dist w UpperHalfPlane.I ≤ Real.log (4 * m + 1) := by
      intro z hz
      have hzΩ : z ∈ Ω := by have := hz.1; rwa [hV0] at this
      refine ⟨⟨_, hφ₀.inv_mem hzΩ⟩, hφ₀.map_inv hzΩ, ?_⟩
      set w : ℍ := ⟨_, hφ₀.inv_mem hzΩ⟩
      have h1 := hz.2
      rw [Function.iterate_zero, id, ← hφ₀.map_inv hzΩ, hφ₀ϕ _ (hφ₀.inv_mem hzΩ), add_sub_cancel_left, norm_mul] at h1
      have e : ‖(m + 1 / 2 : ℂ)‖ = m + 1 / 2 := by
        have : (m + 1 / 2 : ℂ) = ((m + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [e] at h1
      change (m + 1 / 2) * ‖chi w‖ ≤ m at h1
      have h2 := norm_nonneg (chi w)
      have h3 : ‖chi w‖ < 1 := by simpa using chi_mem (coe_mem w)
      rw [dist_I]
      refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
      rw [div_le_iff₀ (by linarith)]; nlinarith
    intro z hz w hw
    obtain ⟨z', rfl, h1⟩ := key z hz
    obtain ⟨w', rfl, h2⟩ := key w hw
    have := dist_triangle_right z' w' UpperHalfPlane.I
    rw [hV0, hφ₀.hypDist_eq]; linarith
  · intro j hj h0 X hX z hz w hw
    obtain ⟨φ, hφ⟩ := hconf j hj.le
    obtain ⟨ψ, h1, h2⟩ := stepc j hj φ hφ h0
    have e1 : ψ (⟨_, h1.inv_mem hz.1⟩ : ℍ) = z := h1.map_inv hz.1
    have e2 : ψ (⟨_, h1.inv_mem hw.1⟩ : ℍ) = w := h1.map_inv hw.1
    have h3 := hX _ (hKF j hj z hz) _ (hKF j hj w hw)
    rw [← e1, ← e2, h2 _ (coe_mem _), h2 _ (coe_mem _), hφ.hypDist_eq] at h3
    rw [← e1, ← e2, h1.hypDist_eq]; exact h3
  · intro j hj h0
    refine ⟨(hbr j hj h0).1, fun X hX z hz => (h182 j hj h0 z hz.1).trans ?_⟩
    linarith [hX _ (hbr j hj h0).2 _ (hKF j hj z hz)]
  · intro j hj h0 X hX z hz w hw
    have h1 := (tri j hj z hz.1 0 h0 w hw.1)
    have h2 := (tri j hj z hz.1 0 h0 z hz.1).2
    have h3 := hX z hz
    have h4 := hX w hw
    linarith [h1.1]
  · intro j hj hj1 h1 h2 h0
    obtain ⟨h3, h4⟩ := hin j hj.le hj1 h1 h2 (hbr j hj h0).2.1
    refine ⟨h3, fun X hX z hz => (h182 j hj h0 z hz.1).trans ?_⟩
    have h5 := (tri j hj.le _ (hbr j hj h0).2.1 0 h3 _ (hVF j hj z hz.1)).1
    have h6 := hX _ (hKF j hj z hz)
    have h7 : interiorCost d η = landingCost η + branchCost d := by simp [interiorCost,add_comm]
    linarith

end GeneralMultibrot.SatelliteTwoCoords
