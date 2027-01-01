/- Degree-independent actual relative path length and subdivisions,
adapted from Kaarel Kurik, MLC/Centers.lean, pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). -/
module
public import GeneralMultibrot.ActualMotionFinitePassage
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal NNReal unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000
/-- The length of `γ` between the times `a` and `b` for the length element `ρ |dz|`. It is used for locally Lipschitz `γ`: a
rectifiable path has such a parametrization, by arc length. -/
noncomputable def len (ρ : ℂ → ℝ) (γ : ℝ → ℂ) (a b : ℝ) : ℝ≥0∞ := ∫⁻ t in Icc a b, ENNReal.ofReal (ρ (γ t)) * ‖deriv γ t‖ₑ

/-- `1 / dist (z, E)`, the length element of Section 10.4 -/
noncomputable def ed (E : Set ℂ) (z : ℂ) : ℝ := (infDist z E)⁻¹

lemma ed_nonneg (E : Set ℂ) (z : ℂ) : 0 ≤ ed E z := inv_nonneg.2 infDist_nonneg

lemma measurable_ed (E : Set ℂ) : Measurable (ed E) := (continuous_infDist_pt E).measurable.inv

lemma len_split (ρ : ℂ → ℝ) (γ : ℝ → ℂ) {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) : len ρ γ a c ≤ len ρ γ a b + len ρ γ b c := by
  unfold len
  rw [← Icc_union_Icc_eq_Icc h1 h2]
  exact lintegral_union_le _ _ _

lemma len_sub (ρ : ℂ → ℝ) (γ : ℝ → ℂ) {a b c d : ℝ} (h1 : a ≤ c) (h2 : d ≤ b) : len ρ γ c d ≤ len ρ γ a b :=
  lintegral_mono_set (Icc_subset_Icc h1 h2)

lemma len_mono {ρ ρ' : ℂ → ℝ} {γ : ℝ → ℂ} {a b C : ℝ} (hC : 0 ≤ C) (h : ∀ t ∈ Icc a b, ρ' (γ t) ≤ C * ρ (γ t)) :
    len ρ' γ a b ≤ ENNReal.ofReal C * len ρ γ a b := by
  unfold len
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun t ht => ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hC]
  gcongr
  exact h t ht

lemma ae_diff {γ : ℝ → ℂ} (h : LocallyLipschitz γ) : ∀ᵐ t, DifferentiableAt ℝ γ t := by
  have h1 : ∀ n : ℕ, ∀ᵐ t, t ∈ Ioo (-(n : ℝ)) n → DifferentiableAt ℝ γ t := fun n => by
    obtain ⟨K, hK⟩ := (h.locallyLipschitzOn (s := Icc (-(n : ℝ)) n)).exists_lipschitzOnWith_of_compact isCompact_Icc
    filter_upwards [(hK.mono Ioo_subset_Icc_self).ae_differentiableWithinAt_of_mem_real] with t ht hm
    exact (ht hm).differentiableAt (isOpen_Ioo.mem_nhds hm)
  filter_upwards [ae_all_iff.2 h1] with t ht
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  exact ht n (abs_lt.1 hn)

/-- the fundamental theorem of calculus as an inequality -/
lemma ftc {u : ℝ → ℝ} (h : LocallyLipschitz u) {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ≥0∞}
    (hu : ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ u t → ENNReal.ofReal (deriv u t) ≤ g t) :
    ENNReal.ofReal (u b - u a) ≤ ∫⁻ t in Icc a b, g t := by
  obtain ⟨K, hK⟩ := (h.locallyLipschitzOn (s := uIcc a b)).exists_lipschitzOnWith_of_compact isCompact_uIcc
  have hac := hK.absolutelyContinuousOnInterval
  rw [← hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab]
  have hi : IntegrableOn (deriv u) (Ioc a b) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hac.intervalIntegrable_deriv
  calc ENNReal.ofReal (∫ t in Ioc a b, deriv u t) ≤ ENNReal.ofReal (∫ t in Ioc a b, max (deriv u t) 0) :=
        ENNReal.ofReal_le_ofReal (integral_mono hi hi.pos_part fun t => le_max_left _ _)
    _ = ∫⁻ t in Ioc a b, ENNReal.ofReal (max (deriv u t) 0) :=
        ofReal_integral_eq_lintegral_ofReal hi.pos_part (Eventually.of_forall fun t => le_max_right _ _)
    _ = ∫⁻ t in Ioo a b, ENNReal.ofReal (max (deriv u t) 0) := setLIntegral_congr Ioo_ae_eq_Ioc.symm
    _ ≤ ∫⁻ t in Ioo a b, g t := by
        refine setLIntegral_mono_ae' measurableSet_Ioo ?_
        filter_upwards [hac.ae_differentiableAt, hu] with t ht1 hut ht
        have := hut ht (ht1 (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self ht))
        rwa [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
    _ ≤ _ := lintegral_mono_set Ioo_subset_Icc_self

lemma norm_sub_le_len {γ : ℝ → ℂ} (h : LocallyLipschitz γ) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal ‖γ b - γ a‖ ≤ ∫⁻ t in Icc a b, ‖deriv γ t‖ₑ := by
  set w := γ b - γ a with hw
  rcases eq_or_ne w 0 with h0 | h0
  · simp [h0]
  set v := (starRingEnd ℂ) w / ‖w‖ with hv
  have hw0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
  have hv1 : ‖v‖ = 1 := by rw [hv, norm_div, RCLike.norm_conj, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
  let φ : ℂ →L[ℝ] ℝ := reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) v)
  have hφ : ∀ z, φ z = (v * z).re := fun z => rfl
  have h1 : ‖w‖ = φ (γ b) - φ (γ a) := by
    rw [← map_sub, ← hw, hφ, hv, div_mul_eq_mul_div, mul_comm, mul_conj, normSq_eq_norm_sq]
    have : ((‖w‖ ^ 2 : ℝ) : ℂ) / ‖w‖ = (‖w‖ : ℂ) := by push_cast; field_simp
    rw [this, ofReal_re]
  rw [h1]
  refine ftc (u := fun t => φ (γ t)) (φ.lipschitzWith.locallyLipschitz.comp h) hab ?_
  filter_upwards [ae_diff h] with t hγ _ _
  · have h2 : deriv (fun t => φ (γ t)) t = φ (deriv γ t) := (φ.hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv
    rw [h2, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hφ]
    refine (re_le_norm _).trans ?_
    rw [norm_mul, hv1, one_mul]

/-- a path that is short relative to a ball stays in the ball -/
lemma stay {ρ : ℂ → ℝ} {γ : ℝ → ℂ} (h : LocallyLipschitz γ) {a b d m : ℝ} (hm : 0 < m)
    (hρ : ∀ z ∈ ball (γ a) d, m ≤ ρ z) (hl : len ρ γ a b < ENNReal.ofReal (m * d)) : ∀ t ∈ Icc a b, γ t ∈ ball (γ a) d := by
  by_contra! hcon
  obtain ⟨t, ht, htd⟩ := hcon
  have hcl : IsCompact {s | s ∈ Icc a b ∧ γ s ∉ ball (γ a) d} :=
    isCompact_Icc.inter_right (isOpen_ball.preimage h.continuous).isClosed_compl
  obtain ⟨s, ⟨hs, hsd⟩, hmin⟩ := hcl.exists_isMinOn ⟨t, ht, htd⟩ continuousOn_id
  have h1 : ∀ r ∈ Ioo a s, γ r ∈ ball (γ a) d := fun r hr => by
    by_contra h2
    have := hmin (show r ∈ _ from ⟨⟨hr.1.le, hr.2.le.trans hs.2⟩, h2⟩)
    simp only [id] at this
    exact absurd hr.2 (not_lt.2 this)
  have h2 := norm_sub_le_len h hs.1
  have h3 : ENNReal.ofReal m * ∫⁻ t in Icc a s, ‖deriv γ t‖ₑ ≤ len ρ γ a b := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_congr (Ioo_ae_eq_Icc (a := a) (b := s))]
    refine (setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun r hr => ?_)).trans
      (lintegral_mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))
    gcongr
    exact hρ _ (h1 r hr)
  have h4 : ENNReal.ofReal (m * d) ≤ ENNReal.ofReal m * ENNReal.ofReal ‖γ s - γ a‖ := by
    rw [← ENNReal.ofReal_mul hm.le]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hm.le)
    simpa [dist_eq_norm] using hsd
  exact absurd (h4.trans ((mul_le_mul_right h2 _).trans h3)) (not_le.2 hl)

/-- a path of length `ℓ` can be cut into `1 + ℓ/δ` pieces of length at most `δ` -/
lemma subdivide {ρ : ℂ → ℝ} (hρ : Measurable ρ) {γ : ℝ → ℂ} (h : LocallyLipschitz γ) {ℓ δ : ℝ} (hℓ : 0 ≤ ℓ) (hδ : 0 < δ)
    (hl : len ρ γ 0 1 ≤ ENNReal.ofReal ℓ) : ∃ N : ℕ, (N : ℝ) ≤ ℓ / δ + 1 ∧ ∃ t : ℕ → ℝ, Monotone t ∧ t 0 = 0 ∧ t N = 1 ∧
      ∀ i, len ρ γ (t i) (t (i + 1)) ≤ ENNReal.ofReal δ := by
  set F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (ρ (γ t)) * ‖deriv γ t‖ₑ with hF
  have hFm : Measurable F := ((hρ.comp h.continuous.measurable).ennreal_ofReal).mul (measurable_deriv γ).eNorm
  have hfin : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 → len ρ γ a b ≠ ⊤ := fun a b ha hb =>
    ((len_sub ρ γ ha hb).trans hl).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hint : IntegrableOn (fun t => (F t).toReal) (Icc 0 1) :=
    integrable_toReal_of_lintegral_ne_top hFm.aemeasurable (hfin 0 1 le_rfl le_rfl)
  have hval : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (len ρ γ a b).toReal = ∫ t in a..b, (F t).toReal := fun a b ha hab hb => by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, integral_toReal hFm.aemeasurable]
    · rfl
    · refine ae_lt_top hFm ?_
      exact hfin a b ha hb
  have hcont : ContinuousOn (fun s => ∫ t in (0:ℝ)..s, (F t).toReal) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := fun t => (F t).toReal) (a := 0) (b := 1)
      (by rwa [uIcc_of_le zero_le_one])
    rwa [uIcc_of_le zero_le_one] at this
  set Φ : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..s, (F t).toReal with hΦ
  have hii : ∀ a b : ℝ, a ∈ Icc (0:ℝ) 1 → b ∈ Icc (0:ℝ) 1 → IntervalIntegrable (fun t => (F t).toReal) volume a b :=
    fun a b ha hb => by
      rw [intervalIntegrable_iff]
      refine hint.mono_set (uIoc_subset_uIcc.trans ?_)
      exact uIcc_subset_Icc ha hb
  have hdiff : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (len ρ γ a b).toReal = Φ b - Φ a := fun a b ha hab hb => by
    rw [hval a b ha hab hb, hΦ]
    have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
    exact (intervalIntegral.integral_interval_sub_left (hii 0 b h0 ⟨ha.trans hab, hb⟩) (hii 0 a h0 ⟨ha, hab.trans hb⟩)).symm
  have hnext : ∀ a : ℝ, a ∈ Icc (0:ℝ) 1 → ∃ b ∈ Icc a 1, Φ b - Φ a ≤ δ ∧ (b = 1 ∨ Φ b - Φ a = δ) := fun a ha => by
    rcases le_or_gt (Φ 1 - Φ a) δ with h1 | h1
    · exact ⟨1, ⟨ha.2, le_rfl⟩, h1, .inl rfl⟩
    · obtain ⟨b, hb, hb'⟩ := intermediate_value_Icc ha.2 (hcont.mono (Icc_subset_Icc_left ha.1))
        (show Φ a + δ ∈ Icc (Φ a) (Φ 1) from ⟨by linarith, by linarith⟩)
      have hb'' : Φ b = Φ a + δ := hb'
      exact ⟨b, hb, by linarith, .inr (by linarith)⟩
  choose! nx h1 h2 h3 using hnext
  let t : ℕ → ℝ := fun i => nx^[i] 0
  have ht : ∀ i, t (i + 1) = nx (t i) := fun i => Function.iterate_succ_apply' _ _ _
  have hmem : ∀ i, t i ∈ Icc (0:ℝ) 1 := fun i => by
    induction i with
    | zero => simp [t]
    | succ i ih => rw [ht]; exact ⟨ih.1.trans (h1 _ ih).1, (h1 _ ih).2⟩
  have hΦ0 : Φ 0 = 0 := by simp [hΦ]
  have hprog : ∀ i : ℕ, t i = 1 ∨ Φ (t i) = i * δ := fun i => by
    induction i with
    | zero => right; simp [t, hΦ0]
    | succ i ih =>
      rcases ih with h4 | h4
      · left; rw [ht, h4]; have := h1 1 (by simp); exact le_antisymm this.2 this.1
      · rcases h3 _ (hmem i) with h5 | h5
        · left; rw [ht]; exact h5
        · right; rw [ht]; push_cast; linarith
  have hΦle : ∀ i, Φ (t i) ≤ ℓ := fun i => by
    have h4 := hdiff 0 (t i) le_rfl (hmem i).1 (hmem i).2
    rw [hΦ0, sub_zero] at h4
    rw [← h4]
    exact ENNReal.toReal_le_of_le_ofReal hℓ ((len_sub ρ γ le_rfl (hmem i).2).trans hl)
  refine ⟨⌊ℓ / δ⌋₊ + 1, by push_cast; linarith [Nat.floor_le (div_nonneg hℓ hδ.le)], t, monotone_nat_of_le_succ fun i => ?_, rfl, ?_,
    fun i => ?_⟩
  · rw [ht]; exact (h1 _ (hmem i)).1
  · rcases hprog (⌊ℓ / δ⌋₊ + 1) with h4 | h4
    · exact h4
    · have h5 := hΦle (⌊ℓ / δ⌋₊ + 1)
      rw [h4] at h5
      have h6 := Nat.lt_floor_add_one (ℓ / δ)
      rw [div_lt_iff₀ hδ] at h6
      push_cast at h5; linarith
  · rw [← ENNReal.ofReal_toReal (hfin _ _ (hmem i).1 (hmem (i + 1)).2)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hdiff _ _ (hmem i).1 (by rw [ht]; exact (h1 _ (hmem i)).1) (hmem (i + 1)).2, ht]
    exact h2 _ (hmem i)


/-- For a path of finite puncture-relative length, at most
1+4ℓ/δ pieces are needed so each piece stays within δ times the
initial distance to the physical puncture set. -/
theorem relative_subdivision {E:Set ℂ}(hEf:E.Finite)(hE:E.Nonempty)
    {γ:ℝ→ℂ}(hγ:LocallyLipschitz γ)
    (hAvoid:∀ t∈Icc (0:ℝ) 1,γ t∉E){ℓ δ:ℝ}(hℓ:0≤ℓ)(hδ:0<δ)(hδ1:δ≤1)
    (hLen:len (ed E) γ 0 1≤ENNReal.ofReal ℓ):
    ∃ N:ℕ,(N:ℝ)≤4*ℓ/δ+1∧∃ t:ℕ→ℝ,Monotone t∧t 0=0∧t N=1∧
      (∀ i,t i∈Icc (0:ℝ) 1)∧
      ∀ i:ℕ,∀ s∈Icc (t i) (t (i+1)),‖γ s-γ (t i)‖≤δ*infDist (γ (t i)) E:=by
  obtain ⟨N,hN,t,ht,h0,h1,hLenStep⟩:=subdivide (measurable_ed E) hγ hℓ (by positivity : 0<δ/4) hLen
  let T:ℕ→ℝ:=fun i=>t (min i N)
  have hT0:T 0=0:=by simp [T,h0]
  have hTN:T N=1:=by simp [T,h1]
  have hTm:Monotone T:=fun i j hij=>ht (min_le_min_right _ hij)
  have hTB:∀ i,T i∈Icc (0:ℝ) 1:=fun i=>⟨by rw [←hT0];exact hTm (Nat.zero_le i),by
    change t (min i N)≤1
    rw [←h1];exact ht (min_le_right _ _)⟩
  refine ⟨N,by convert hN using 1 <;> ring,T,hTm,hT0,hTN,hTB,?_⟩
  intro i s hs
  by_cases hi:i<N
  · have hTi:T i=t i:=by simp [T,min_eq_left hi.le]
    have hTi':T (i+1)=t (i+1):=by simp [T,min_eq_left (show i+1≤N by omega)]
    have hLen':len (ed E) γ (T i) (T (i+1))≤ENNReal.ofReal (δ/4):=by rw [hTi,hTi'];exact hLenStep i
    let D:=infDist (γ (T i)) E
    have hD:0<D:=(hEf.isClosed.notMem_iff_infDist_pos hE).1 (hAvoid _ (hTB i))
    have hR:∀ z∈ball (γ (T i)) (δ*D),1/(2*D)≤ed E z:=by
      intro z hz
      have hI:=infDist_le_infDist_add_dist (s:=E) (x:=z) (y:=γ (T i))
      have hn:dist z (γ (T i))<δ*D:=hz
      have hz0:z∉E:=by
        intro he
        have hh:=infDist_le_dist_of_mem he (x:=γ (T i))
        rw [dist_comm] at hh
        exact (not_lt_of_ge hh) (hn.trans_le (mul_le_mul_of_nonneg_right hδ1 hD.le |>.trans_eq (one_mul D)))
      have hpos:0 < infDist z E:=(hEf.isClosed.notMem_iff_infDist_pos hE).1 hz0
      unfold ed
      rw [←one_div]
      refine one_div_le_one_div_of_le hpos ?_
      dsimp [D] at *
      nlinarith
    have hn:ENNReal.ofReal (δ/4)<ENNReal.ofReal ((1/(2*D))*(δ*D)):=by
      apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
      have he:(1/(2*D))*(δ*D)=δ/2:=by field_simp
      rw [he];linarith
    have hstay:=stay hγ (a:=T i) (b:=T (i+1)) (d:=δ*D) (m:=1/(2*D)) (by positivity) hR
      (hLen'.trans_lt hn) s hs
    exact (mem_ball_iff_norm.1 hstay).le
  · have ht1:T i=1:=by simp [T,min_eq_right (show N ≤ i by omega),h1]
    have ht2:T (i+1)=1:=by simp [T,min_eq_right (show N ≤ i+1 by omega),h1]
    rw [ht1,ht2,mem_Icc] at hs
    have he:s=1:=le_antisymm hs.2 hs.1
    rw [ht1,he,sub_self,norm_zero]
    exact mul_nonneg hδ.le infDist_nonneg
end GeneralMultibrot.ActualMotionQuasisymmetry
