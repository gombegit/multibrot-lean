/-
Private GeneralMultibrot research development.
Actual d-degree large-isolation geometric transport (Prop.2.6).
Adapted from Kurik MLC/Cusps.lean, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0. Correct d-degree cusp lift radius T/L^d and cost
amplification L^(d−1) yield O(T/L) cusp scale uniformly in
the period. The output is the genuine postcritical polynomial
univalence and actual prefix separation needed downstream.
-/
module
public import GeneralMultibrot.UnboundedCuspCosts

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedCuspTheory
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
variable {c : ℂ} {n : ℕ} {b : ℕ→ℂ}

lemma Cycle.ne_zero_idx (hC : Cycle c n b) : ∀ i, 1 ≤ i → i < n → b 0 ≠ b i := fun i h1 h2 h=>by
  have := hC.inj (show 0∈Iio n by simp;omega) (show i∈Iio n from h2) h
  omega

lemma spacing_b1 (hC : Cycle c n b) (hn : 2 ≤ n) {r' L : ℝ} (hr : Moduli n b r') (hL : 2 ≤ L) (hrL : r' = L * ‖b 0‖) :
    L ^ Deg.d * ‖b 0‖ ^ Deg.d / 2 ≤ spacing (orb n b) (b 1) := by
  rw [spacing, le_infDist (diff_nonempty (orb_nontrivial hC hn) _)]
  rintro x ⟨hx, hx1⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  have hi := Finset.mem_range.1 hi
  have hi1 : i ≠ 1 := fun h => hx1 (by rw [h]; rfl)
  obtain ⟨j, hj0, hjn, hj⟩ : ∃ j, 0 < j ∧ j < n ∧ b (j + 1) = b i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · exact ⟨n - 1, by omega, by omega, by rw [show n - 1 + 1 = 0 + n by omega, hC.per, h]⟩
    · exact ⟨i - 1, by omega, by omega, by rw [show i - 1 + 1 = i by omega]⟩
  have h1 := hr.second j hj0 hjn
  rw [← hj, dist_comm, dist_eq_norm, hC.step, show b 1 = b 0 ^ Deg.d + c from hC.step 0, add_sub_add_right_eq_sub]
  have h2 := norm_sub_norm_le (b j ^ Deg.d) (b 0 ^ Deg.d)
  rw [norm_pow, norm_pow] at h2
  rw [hrL] at h1
  have h3 : (L * ‖b 0‖) ^ Deg.d ≤ ‖b j‖ ^ Deg.d := by gcongr
  rw [mul_pow] at h3
  have h4 : 2 * ‖b 0‖ ^ Deg.d ≤ L ^ Deg.d * ‖b 0‖ ^ Deg.d := by
    gcongr
    have hD : 1 ≤ Deg.d := by have := Deg.hd;omega
    calc
      2≤L := hL
      _=L^1 := by simp
      _≤_ := pow_le_pow_right₀ (by linarith) hD
  nlinarith

set_option maxHeartbeats 1000000 in
/-- The part of Proposition 2.6 before the limit, with a bound `L₀` on `L` that depends on `T` only. -/
theorem prop_2_6_quant (hU : Uniformization) {T : ℝ} (hT : 1 ≤ T) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ (c : ℂ) (n : ℕ) (b : ℕ → ℂ) (r' : ℝ), Cycle c n b → 2 ≤ n → Moduli n b r' → ‖mult n b‖ ≤ 2 →
      L₀ ≤ r' / ‖b 0‖ →
      InjOn (fun z => z ^ Deg.d + c)^[n - 1] (ball (b 1) (T * ‖b 0‖ ^ Deg.d)) ∧
      ∀ l, l + 2 ≤ n →
        MapsTo (fun z => z ^ Deg.d + c)^[l] (ball (b 1) (T * ‖b 0‖ ^ Deg.d))
          (ball (b (l + 1)) (spacing (orb n b) (b (l + 1)) / 3)) ∧
        Disjoint ((fun z => z ^ Deg.d + c)^[l] '' ball (b 1) (T * ‖b 0‖ ^ Deg.d)) (ball 0 (T * ‖b 0‖)) := by
  obtain ⟨C₂, hC2, H⟩ := lemma_2_4_b hU
  have hu := u₀_pos hU
  have hu1 := u₀_le hU
  have hT0 : 0 < T := by linarith
  set Q := 8 * T * Real.exp (2 * C₂) with hQ
  have hQ0 : 0 < Q := by positivity
  -- the choice of `L₀`
  have hev : ∀ᶠ L : ℝ in atTop, Q / L ≤ u₀ / 2 ∧ 8 * (Q / L) * (Real.log 2 + (2*(Deg.d:ℝ)-1) * Real.log L + 3 * C₂) ≤ 1 / 8 ∧
      2 * T + 2 ≤ L := by
    have c1 : Tendsto (fun L : ℝ => Q / L) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have c2 : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have c3 : Tendsto (fun L : ℝ => 8 * (Q / L) * (Real.log 2 + 3 * C₂) + 8 * (2*(Deg.d:ℝ)-1) * Q * (Real.log L / L)) atTop (𝓝 0) := by
      have := ((c1.const_mul 8).mul_const (Real.log 2 + 3 * C₂)).add (c2.const_mul (8 * (2*(Deg.d:ℝ)-1) * Q))
      simpa using this
    filter_upwards [c1.eventually_lt_const (half_pos hu), c3.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 8),
      eventually_ge_atTop (2 * T + 2)] with L h1 h2 h3
    refine ⟨h1.le, le_trans (le_of_eq ?_) h2.le, h3⟩
    ring
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hev
  refine ⟨max 1 L₀, le_max_left _ _, fun c n b r' hC hn hr hμ hL => ?_⟩
  obtain ⟨hc, -, -, -⟩ := lemma_2_4_b_sets hC hr
  have hAd := added_orb hC hn hc
  obtain ⟨k1, -, k3⟩ := H c n b r' hC hn hr
  have hr0 : 0 < ‖b 0‖ := norm_pos_iff.2 hr.pos
  set L := r' / ‖b 0‖ with hLd
  obtain ⟨l1, l2, l3⟩ := hL₀ L ((le_max_right _ _).trans hL)
  have hrL : r' = L * ‖b 0‖ := by rw [hLd]; field_simp
  have hL0 : 0 < L := by linarith
  have hb := hr.ne
  have hmult : mult n b≠0 := Finset.prod_ne_zero_iff.2 (fun i _=>GeneralMultibrot.Levin.factor_ne_zero Deg.hd (hb i))
  have hlogμ : Real.log ‖mult n b‖ ≤ Real.log 2 := Real.log_le_log (norm_pos_iff.2 hmult) hμ
  set B : Set ℂ := (orb n b : Set ℂ) with hB
  have hBf : B.Finite := (orb n b).finite_toSet
  have hBn : B.Nontrivial := orb_nontrivial hC hn
  have hchart : ∀ x ∈ B, ∃ p, CuspChart B x p := fun x hx => hU.chart B hBf hBn x hx
  choose! pr hpr using hchart
  have hpr' : ∀ i, CuspChart B (b i) (pr (b i)) := fun i => hpr _ (hAd.cycle i)
  -- costs
  set κs : ℕ → ℝ := fun i => cost B (pre c (B ∪ {c})) (b i) with hκs
  set κ : ℕ → ℝ := fun i => cost B (B ∪ {c}) (b i) with hκ
  have s0 : ∀ i, 0 ≤ κs i ∧ 0 ≤ κ i := fun i => ⟨cost_nonneg hU hBf hBn (pre_finite c hAd.fin') hAd.subset_pre (hAd.cycle i),
    cost_nonneg hU hBf hBn hAd.fin' subset_union_left (hAd.cycle i)⟩
  set K := Real.log 2 + ((Deg.d:ℝ)-1) * Real.log L + 2 * C₂ with hK
  have hsS : ∀ m, m + 1 ≤ n → ∑ j ∈ Finset.range m, κs (1 + j) ≤ K := fun m hm => by
    have h1 : ∑ j ∈ Finset.range m, κs (1 + j) = ∑ i ∈ Finset.Ico 1 (m + 1), κs i := by
      rw [Finset.sum_Ico_eq_sum_range]; rfl
    rw [h1]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hm) fun i _ _ => (s0 i).1).trans ?_
    refine k3.trans ?_
    rw [hK]; linarith
  have hsκ : ∀ m, m ≤ n → ∑ j ∈ Finset.range m, κ (1 + j + 1) ≤ (Deg.d:ℝ) * Real.log L + C₂ := fun m hm => by
    have h1 := sum_window (n := n) (f := κ) (fun i => by simp only [hκ, hC.per]) (fun i => (s0 i).2) 2 hm
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (h1.trans k1)
    congr 1; ring
  set W := Real.log 2 + (2*(Deg.d:ℝ)-1) * Real.log L + 3 * C₂ with hW
  have hWK : W = K + ((Deg.d:ℝ) * Real.log L + C₂) := by rw [hW, hK]; ring
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set ρ := Q / L with hρd
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by linarith
  have hA0 := A₁_nonneg hρ
  have hA8 : A₁ ρ ≤ 8 * ρ := by
    rw [A₁, div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg hρ.le (by nlinarith : 0 ≤ (1 - ρ) ^ 2 - 1 / 4)]
  have hDeg : (2:ℝ)≤Deg.d := by exact_mod_cast Deg.hd
  have hDeg1 : 0≤(Deg.d:ℝ)-1 := by linarith
  have hDeg2 : 0≤2*(Deg.d:ℝ)-1 := by linarith
  have hW0 : 0 ≤ W := by unfold W;positivity
  have hAW : A₁ ρ * W ≤ 1 / 8 := (mul_le_mul_of_nonneg_right hA8 hW0).trans l2
  set rc := 2 * T / L ^ Deg.d with hrc
  have hrc0 : 0 < rc := by positivity
  have hrcρ : rc * Real.exp (K + 1 / 8) ≤ ρ := by
    have hExp : Real.exp (((Deg.d:ℝ)-1)*Real.log L)=L^(Deg.d-1) := by
      rw [←show ((Deg.d-1:ℕ):ℝ)=(Deg.d:ℝ)-1 by exact_mod_cast (Nat.cast_sub (by have := Deg.hd;omega : 1 ≤ Deg.d)),
        Real.exp_nat_mul,Real.exp_log hL0]
    have h1 : Real.exp (K + 1 / 8) = 2 * L^(Deg.d-1) * Real.exp (2*C₂) * Real.exp (1/8) := by
      rw [hK,Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log two_pos,hExp]
    have h2 : Real.exp (1 / 8) ≤ 2 := by
      have h3 : Real.exp (1 / 8) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by have := Real.log_two_gt_d9; norm_num at *; linarith)
      rwa [Real.exp_log two_pos] at h3
    rw [h1,hrc,hρd,hQ]
    have hLpow : L^Deg.d=L^(Deg.d-1)*L := by
      nth_rw 1 [show Deg.d=Deg.d-1+1 by have := Deg.hd;omega]
      rw [pow_succ]
    rw [hLpow]
    calc
      _=4*T*Real.exp (2*C₂)/L*Real.exp (1/8) := by field_simp;ring
      _≤4*T*Real.exp (2*C₂)/L*2 := by gcongr
      _=_ := by ring
  have hrc1 : rc ≤ 1 := by
    have : 1 ≤ Real.exp (K + 1 / 8) := Real.one_le_exp (by positivity)
    nlinarith
  -- the steps
  have hsteps : ∀ l, l + 1 ≤ n → ∃ ζ Er, Steps c (pr (b 1)) (pr (b (1 + l))) l rc
      (∑ j ∈ Finset.range l, (κs (1 + j) - κ (1 + j + 1))) (A₁ ρ * ∑ j ∈ Finset.range l, (κs (1 + j) + κ (1 + j + 1))) ζ Er := by
    intro l hl
    refine chain hU hC hb hAd hpr' 1 hρ hρ1 hrc1 l (fun m hm => ?_) fun m hm => ?_
    · have h1 : κs (1 + m) ≤ K := (Finset.single_le_sum (f := fun j => κs (1 + j)) (fun j _ => (s0 _).1)
        (Finset.self_mem_range_succ m)).trans (hsS (m + 1) (by omega))
      have h2 : κ (1 + m + 1) ≤ (Deg.d:ℝ) * Real.log L + C₂ := (Finset.single_le_sum (f := fun j => κ (1 + j + 1))
        (fun j _ => (s0 _).2) (Finset.self_mem_range_succ m)).trans (hsκ (m + 1) (by omega))
      refine le_trans ?_ hAW
      gcongr
      change κs (1 + m) + κ (1 + m + 1) ≤ W
      linarith
    · refine le_trans ?_ hrcρ
      change rc * Real.exp (∑ j ∈ Finset.range m, (κs (1 + j) - κ (1 + j + 1)) + A₁ ρ * ∑ j ∈ Finset.range m,
        (κs (1 + j) + κ (1 + j + 1)) + (1 + A₁ ρ) * κs (1 + m)) ≤ _
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hrc0.le
      have h1 := hsS (m + 1) (by omega)
      rw [Finset.sum_range_succ] at h1
      have h2 := hsκ m (by omega)
      have h3 : 0 ≤ ∑ j ∈ Finset.range m, κ (1 + j + 1) := Finset.sum_nonneg fun j _ => (s0 _).2
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h4 : A₁ ρ * (∑ j ∈ Finset.range m, κs (1 + j) + κs (1 + m) + ∑ j ∈ Finset.range m, κ (1 + j + 1)) ≤ A₁ ρ * W := by
        gcongr; linarith
      nlinarith
  -- the modulus of the images in the charts
  have himg : ∀ l, l + 1 ≤ n → ∀ ζ Er, Steps c (pr (b 1)) (pr (b (1 + l))) l rc
      (∑ j ∈ Finset.range l, (κs (1 + j) - κ (1 + j + 1))) (A₁ ρ * ∑ j ∈ Finset.range l, (κs (1 + j) + κ (1 + j + 1))) ζ Er →
      ∀ x ∈ ball (0 : ℂ) rc, ζ * x * Complex.exp (Er x) ∈ ball (0 : ℂ) u₀ := by
    intro l hl ζ Er HS x hx
    rw [mem_ball_zero_iff, HS.norm_eq]
    have h1 := (HS.re_bound hx).2
    have h2 := hsS l hl
    have h3 := hsκ l (by omega)
    have h4 : 0 ≤ ∑ j ∈ Finset.range l, κ (1 + j + 1) := Finset.sum_nonneg fun j _ => (s0 _).2
    have h5 : A₁ ρ * (∑ j ∈ Finset.range l, κs (1 + j) + ∑ j ∈ Finset.range l, κ (1 + j + 1)) ≤ A₁ ρ * W := by
      gcongr; linarith
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h1
    have h6 := mem_ball_zero_iff.1 hx
    calc ‖x‖ * Real.exp (Er x).re ≤ rc * Real.exp (K + 1 / 8) := by gcongr; linarith
      _ ≤ ρ := hrcρ
      _ < u₀ := by linarith
  have hne := hC.ne_zero_idx
  have hs1 : L ^ Deg.d * ‖b 0‖ ^ Deg.d / 2 ≤ spacing B (b 1) := spacing_b1 hC hn hr (by linarith) hrL
  have hTL : T * ‖b 0‖ ^ Deg.d ≤ L ^ Deg.d * ‖b 0‖ ^ Deg.d / 2 := by
    have hpow : L^2≤L^Deg.d := pow_le_pow_right₀ (by linarith) Deg.hd
    have : T ≤ L ^ Deg.d / 2 := by nlinarith
    calc _ ≤ L ^ Deg.d / 2 * ‖b 0‖ ^ Deg.d := by gcongr
      _ = _ := by ring
  have hs0 : 0 < spacing B (b 1) := lt_of_lt_of_le (by positivity) hs1
  obtain ⟨φ, hφd, -, -, hφ1, -, hφ2⟩ := (hpr' 1).exists_inverse (hAd.cycle 1) hs0
  have hsub : ball (b 1) (T * ‖b 0‖ ^ Deg.d) ⊆ ball (b 1) (spacing B (b 1)) := ball_subset_ball (hTL.trans hs1)
  have hφm : ∀ z ∈ ball (b 1) (T * ‖b 0‖ ^ Deg.d), φ z ∈ ball (0 : ℂ) rc := fun z hz => by
    rw [mem_ball_zero_iff]
    refine (hφ2 z (hsub hz)).trans_lt ?_
    rw [mem_ball, dist_eq_norm] at hz
    calc _ < T * ‖b 0‖ ^ Deg.d / spacing B (b 1) := by gcongr
      _ ≤ T * ‖b 0‖ ^ Deg.d / (L ^ Deg.d * ‖b 0‖ ^ Deg.d / 2) := by gcongr
      _ = rc := by rw [hrc]; field_simp
  have hub : ∀ i, InjOn (pr (b i)) (ball 0 u₀) ∧ MapsTo (pr (b i)) (ball 0 u₀) (ball (b i) (spacing B (b i) / 3)) := fun i =>
    (hpr' i).lemma_2_1_b hU hBf hBn (hAd.cycle i)
  refine ⟨?_, fun l hl => ?_⟩
  · obtain ⟨ζ, Er, HS⟩ := hsteps (n - 1) (by omega)
    intro z hz w hw hzw
    have h1 := HS.semi _ (hφm z hz)
    have h2 := HS.semi _ (hφm w hw)
    rw [hφ1 z (hsub hz)] at h1
    rw [hφ1 w (hsub hw)] at h2
    rw [h1, h2] at hzw
    have h3 := HS.inj (hφm z hz) (hφm w hw)
      ((hub _).1 (himg _ (by omega) ζ Er HS _ (hφm z hz)) (himg _ (by omega) ζ Er HS _ (hφm w hw)) hzw)
    rw [← hφ1 z (hsub hz), h3, hφ1 w (hsub hw)]
  · obtain ⟨ζ, Er, HS⟩ := hsteps l (by omega)
    have hmaps : MapsTo (fun z => z ^ Deg.d + c)^[l] (ball (b 1) (T * ‖b 0‖ ^ Deg.d))
        (ball (b (l + 1)) (spacing B (b (l + 1)) / 3)) := fun z hz => by
      have h1 := HS.semi _ (hφm z hz)
      rw [hφ1 z (hsub hz)] at h1
      rw [h1, add_comm l 1]
      exact (hub _).2 (himg _ (by omega) ζ Er HS _ (hφm z hz))
    refine ⟨hmaps, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hw
    have h1 := hmaps hz
    set w := (fun z => z ^ Deg.d + c)^[l] z
    rw [mem_ball, dist_eq_norm] at h1
    rw [mem_ball_zero_iff] at hw
    have h2 := hr.second (l + 1) (by omega) (by omega)
    rw [hrL] at h2
    have h3 := spacing_le (e := b (l + 1)) (hAd.cycle 0) (hne (l + 1) (by omega) (by omega))
    have h4 := norm_sub_le (b 0) (b (l + 1))
    have h5 := norm_sub_norm_le (b (l + 1)) (b (l + 1) - w)
    rw [sub_sub_cancel, norm_sub_rev (b (l + 1)) w] at h5
    have h6 : (3 * T + 1) * ‖b 0‖ ≤ 2 * L * ‖b 0‖ := by gcongr; linarith
    nlinarith


end GeneralMultibrot.UnboundedCuspTheory
