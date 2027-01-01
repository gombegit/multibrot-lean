/-
SPDX-License-Identifier: Apache-2.0
Additive full-global-monodromy variant of the existing independently
checked PrimitiveWalkLoss source. Original files and theorem API remain
unchanged. Only the global subgroup premise is corrected: local marked
loop generators belong to the full genuine transitive monodromy group.
Degree-independent primitive retained mass lower-loss calculation,
adapted from Kaarel Kurik mandelbrot-mlc (pinned 1927e00ddc59),
CtA/CtB/CtC; geometry fields explicitly retain their hypotheses.
-/
module
public import GeneralMultibrot.PrimitiveWalkLossFullB

@[expose] public section
open Set MeasureTheory ENNReal
open scoped Classical Finset
open GeneralMultibrot.PrimitiveQuantitative
noncomputable section
namespace GeneralMultibrot.PrimitiveWalkLossFull
set_option maxHeartbeats 5000000
/-- The additive constant of Proposition 3.10. It depends on `m`, `d`, `τ`, the last cutoff and
on the universal function `T` of surface topology, and on nothing else. -/
def C310 (d τ : ℕ) (T : ℕ → ℕ → ℕ → ℕ) (m : ℕ) (a : ℝ) : ℝ := 20 * bundleBound d τ T m a + 40 * d

namespace Cover
variable {p : ℕ} [NeZero p] {τ d : ℕ} {κ w Wout Cerr : ℝ} {B : Base p τ d κ w Wout Cerr} {T : ℕ → ℕ → ℕ → ℕ}
  (C : Cover B T)

lemma measurableSet_bundle (m : ℕ) (a : ℕ → ℝ) (b : C.Label m) :
    MeasurableSet {ℓ | ℓ ∈ C.LongU m a ∧ C.label m ℓ = b} := by
  have h := C.meas_label m a b.1 b.2.1 b.2.2.1 b.2.2.2
  refine (congrArg MeasurableSet (Set.ext fun ℓ => ?_)).mp h
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [Set.mem_ofPred_eq, label, Prod.mk.injEq, funext_iff, LongU]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun j => (h3 j).1, fun j => (h3 j).2.1, fun j => (h3 j).2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, fun j => ⟨h3 j, h4 j, h5 j⟩⟩

lemma μu_singleton (ℓ : C.Up) : C.μu {ℓ} = 0 := by
  have : ({ℓ} : Set C.Up) = {ℓ.1} ×ˢ {ℓ.2} := by
    ext x; simp [Prod.ext_iff]
  rw [this, μu, Measure.prod_prod, B.noatom, zero_mul]

/-- The flanked paths. The others that reach `m` islands have mass at most `20` per bundle. -/
theorem exists_flanked {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    ∃ F : Set C.Up, MeasurableSet F ∧ (∀ f ∈ F, C.Flanked m a f) ∧
      C.μu (C.LongU m a \ F) ≤ (20 * (p * C.e * bundleBound d τ T m (a m)) : ℕ) := by
  obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 (C.encard_label_all_le ha hanti)
  have h := fun b : C.Label m => exists_buffers C.μu C.μu_singleton (C.measurableSet_bundle m a b)
    C.coord_meas (fun ℓ hℓ ℓ' hℓ' he => by
      have h1 := C.same_of_label (hℓ.2.trans hℓ'.2.symm)
      exact C.coord_inj m a ℓ ℓ' hℓ.1 hℓ'.1 hm h1.1 (h1.2 1 le_rfl hm).2.1 he)
  choose F hFs hFm hFμ hF using h
  refine ⟨⋃ b ∈ hfin.toFinset, F b, Finset.measurableSet_biUnion _ fun b _ => hFm b, ?_, ?_⟩
  · intro f hf
    obtain ⟨b, -, hfb⟩ := mem_iUnion₂.1 hf
    obtain ⟨h1, h2⟩ := hFs b hfb
    obtain ⟨L₁, L₂, s1, s2, r⟩ := hF b f hfb
    subst h2
    exact ⟨h1, L₁, L₂, s1, s2, r⟩
  · have hsub : C.LongU m a \ (⋃ b ∈ hfin.toFinset, F b) ⊆
        ⋃ b ∈ hfin.toFinset, ({ℓ | ℓ ∈ C.LongU m a ∧ C.label m ℓ = b} \ F b) := by
      rintro ℓ ⟨hℓ, hn⟩
      have hb : C.label m ℓ ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨ℓ, hℓ, rfl⟩
      exact mem_iUnion₂.2 ⟨_, hb, ⟨hℓ, rfl⟩, fun hf => hn (mem_iUnion₂.2 ⟨_, hb, hf⟩)⟩
    refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ 20 fun b _ => hFμ b).trans ?_
    rw [← Set.ncard_eq_toFinset_card _ hfin, nsmul_eq_mul]
    push_cast
    rw [mul_comm (20 : ℝ≥0∞)]
    gcongr
    exact_mod_cast hcard

/-- Area of the pullback of a metric to a set that meets every fibre at most `n` times. -/
lemma area_pullback_le {n : ℕ} {S : Set C.Sg} (hS : MeasurableSet S)
    (hn : ∀ y, (S ∩ C.G ⁻¹' {y}).encard ≤ n) {ρ : C.Us → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ z in S, ρ (C.G z) ^ 2 ∂C.AS ≤ n * ∫⁻ y, ρ y ^ 2 ∂C.AU := by
  have h1 : Measure.map C.G (C.AS.restrict S) ≤ (n : ℝ≥0∞) • C.AU := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply C.G_meas hA, Measure.restrict_apply (C.G_meas hA),
      C.area_eq _ ((C.G_meas hA).inter hS), smul_apply, smul_eq_mul, ← setLIntegral_const,
      ← lintegral_indicator hA]
    refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      have h2 := (encard_le_encard (show C.G ⁻¹' A ∩ S ∩ C.G ⁻¹' {y} ⊆ S ∩ C.G ⁻¹' {y} from
        fun z hz => ⟨hz.1.2, hz.2⟩)).trans (hn y)
      have h3 := ENat.toENNReal_le.2 h2
      simpa using h3
    · have : C.G ⁻¹' A ∩ S ∩ C.G ⁻¹' {y} = ∅ := eq_empty_of_forall_notMem fun z hz =>
        hy (by have := hz.2; rw [mem_preimage, mem_singleton_iff] at this; rw [← this]; exact hz.1.1)
      rw [this]; simp
  calc _ = ∫⁻ y, ρ y ^ 2 ∂(Measure.map C.G (C.AS.restrict S)) := by
        rw [lintegral_map (hρ.pow_const 2) C.G_meas]
    _ ≤ ∫⁻ y, ρ y ^ 2 ∂((n : ℝ≥0∞) • C.AU) := lintegral_mono' h1 le_rfl
    _ = _ := by rw [lintegral_smul_measure, smul_eq_mul]

/-- The metric on the base: area at most `2 ‖X^h‖ + 18 p`. -/
lemma exists_base_metric : ∃ ρ : C.Us → ℝ≥0∞, Measurable ρ ∧
    ∫⁻ y, ρ y ^ 2 ∂C.AU ≤ ENNReal.ofReal (p * κ * w + 18 * p) ∧
    ∀ ℓ n α, n < B.slen ℓ.1 → B.proj (B.seg ℓ.1 n) = some α →
      1 ≤ C.uflow.len (ρ ∘ C.G) ℓ (B.piece ℓ.1 n) := by
  choose r hr hA hl using C.utest
  refine ⟨fun y => ⨆ α, r α y, Measurable.iSup hr, ?_, fun ℓ n α hn hα => (hl α ℓ n hn hα).trans ?_⟩
  · calc _ ≤ ∫⁻ y, ∑ α, r α y ^ 2 ∂C.AU := by
          refine lintegral_mono fun y => ?_
          rcases isEmpty_or_nonempty B.Arc with h | h
          · simp
          · obtain ⟨α, h1⟩ := exists_eq_ciSup_of_finite (f := fun α => r α y)
            dsimp only
            rw [← h1]
            exact Finset.single_le_sum (f := fun α => r α y ^ 2) (fun _ _ => bot_le) (Finset.mem_univ α)
      _ = ∑ α, ∫⁻ y, r α y ^ 2 ∂C.AU := lintegral_finsetSum _ fun α _ => (hr α).pow_const 2
      _ ≤ ∑ α, ENNReal.ofReal (B.X α + 3) := Finset.sum_le_sum fun α _ => hA α
      _ = ENNReal.ofReal (∑ α, (B.X α + 3)) :=
          (ENNReal.ofReal_sum_of_nonneg fun α _ => by linarith [B.X_nonneg α]).symm
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := B.horiz_le
          have h2 : (Fintype.card B.Arc : ℝ) ≤ 6 * p := by exact_mod_cast B.card_arc
          rw [Arcs.horiz] at h1
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          linarith
  · exact C.uflow.len_mono fun z => le_iSup (fun α => r α (C.G z)) α

/-- The flanked paths have mass at most `2 κ d e (p κ w + 18 p) / m` upstairs. -/
theorem mass_flanked_le {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} (hanti : Antitone a)
    {F : Set C.Up} (hFm : MeasurableSet F) (hF : ∀ f ∈ F, C.Flanked m a f) :
    C.μu F ≤ ENNReal.ofReal (2 * κ * d * C.e * (p * κ * w + 18 * p) / m) := by
  have hκ : 0 ≤ κ := zero_le_one.trans B.κ_ge
  obtain ⟨ρ, hρ, hA, hl⟩ := C.exists_base_metric
  let E : ℕ → Set (C.Up × ℝ) := fun k => {z | z.1 ∈ F ∧ z.2 ∈ B.piece z.1.1 (C.term k z.1)}
  have hterm : ∀ {f}, f ∈ F → ∀ k, 1 ≤ k → k ≤ m → C.term k f < hit (C.uvis f) m := fun hf k h1 h2 => by
    have hr := C.reach_up (hF _ hf).1
    have h3 := hit_pos h1 (hr.imp fun n (hn : m + 1 ≤ _) => (show k + 1 ≤ m + 1 by omega).trans hn)
    have h4 : hit (C.uvis _) k ≤ hit (C.uvis _) m :=
      hit_le ((show k + 1 ≤ m + 1 by omega).trans (le_card_hit hr))
    unfold term; omega
  have hlen : ∀ {f}, f ∈ F → ∀ k, 1 ≤ k → k ≤ m → C.term k f < B.slen f.1 := fun hf k h1 h2 =>
    (hterm hf k h1 h2).trans_le (C.hit_up_le_len (hF _ hf).1)
  have hE : ∀ k, 1 ≤ k → k ≤ m → MeasurableSet (C.uflow.pos '' E k) := by
    intro k h1 h2
    have := C.borelLeaf
    refine MeasurableSet.image_of_measurable_injOn ?_ C.uflow.pos_meas (C.uinj.mono ?_)
    · refine (congrArg MeasurableSet (Set.ext fun z => ?_)).mp
        ((C.meas_term m a k h1 h2).inter (hFm.preimage measurable_fst))
      constructor
      · rintro ⟨h3, h4⟩; exact ⟨h4, h3.2⟩
      · rintro ⟨h3, h4⟩; exact ⟨⟨(hF _ h3).1, h4⟩, h3⟩
    · rintro z ⟨h3, h4⟩; exact C.piece_udom _ _ (hlen h3 k h1 h2) h4
  set U := ⋃ k ∈ Finset.Icc 1 m, C.uflow.pos '' E k
  have hU : MeasurableSet U := Finset.measurableSet_biUnion _ fun k hk =>
    hE k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
  let ρs : C.Sg → ℝ≥0∞ := U.indicator (ρ ∘ C.G)
  have hρs : Measurable ρs := (hρ.comp C.G_meas).indicator hU
  have harea : ∫⁻ z, ρs z ^ 2 ∂C.AS ≤ m * ((2 * (d * C.e) : ℕ) * ENNReal.ofReal (p * κ * w + 18 * p)) := by
    calc _ = ∫⁻ z in U, ρ (C.G z) ^ 2 ∂C.AS := by
          rw [← lintegral_indicator hU]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ U <;> simp [ρs, hz]
      _ ≤ ∑ k ∈ Finset.Icc 1 m, ∫⁻ z in C.uflow.pos '' E k, ρ (C.G z) ^ 2 ∂C.AS :=
          lintegral_biUnion_le' _ _ _ _
      _ ≤ ∑ _k ∈ Finset.Icc 1 m, ((2 * (d * C.e) : ℕ) * ENNReal.ofReal (p * κ * w + 18 * p)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
          refine (C.area_pullback_le (hE k h1 h2) (fun y => ?_) hρ).trans (by gcongr)
          refine (encard_le_encard (inter_subset_inter_left _ ?_)).trans (C.multiplicity (a := a) h1 h2 y)
          rintro _ ⟨⟨f, t⟩, ⟨h3, h4⟩, rfl⟩
          exact ⟨f, hF f h3, t, h4, rfl⟩
      _ = _ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
  have hlong : ∀ f ∈ F, (m : ℝ≥0∞) ≤ C.uflow.len ρs f (Ioo 0 1) := by
    intro f hf
    have hinj : ∀ k ∈ Finset.Icc 1 m, ∀ k' ∈ Finset.Icc 1 m, k ≠ k' → C.term k f ≠ C.term k' f := by
      have hr := C.reach_up (hF _ hf).1
      have : ∀ k k', 1 ≤ k → k < k' → k' ≤ m → C.term k f ≠ C.term k' f := fun k k' h1 h2 h3 => by
        have h4 := hit_lt_hit h2 (hr.imp fun n (hn : m + 1 ≤ _) => (show k' + 1 ≤ m + 1 by omega).trans hn)
        have h5 := hit_pos h1 (hr.imp fun n (hn : m + 1 ≤ _) => (show k + 1 ≤ m + 1 by omega).trans hn)
        unfold term; omega
      intro k hk k' hk' hne
      rw [Finset.mem_Icc] at hk hk'
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact this k k' hk.1 h hk'.2
      · exact (this k' k hk'.1 h hk.2).symm
    calc (m : ℝ≥0∞) = ∑ _k ∈ Finset.Icc 1 m, 1 := by simp
      _ ≤ ∑ k ∈ Finset.Icc 1 m, C.uflow.len ρs f (B.piece f.1 (C.term k f)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
          obtain ⟨α, hα, -⟩ := C.allowed_up hanti (hF f hf).1 (hterm hf k h1 h2)
          rw [C.useg_down f _ (hlen hf k h1 h2)] at hα
          refine (hl f _ α (hlen hf k h1 h2) hα).trans (setLIntegral_mono' (B.piece_meas _ _) fun t ht => ?_)
          have : C.uflow.pos (f, t) ∈ U := mem_iUnion₂.2 ⟨k, hk, (f, t), ⟨hf, ht⟩, rfl⟩
          simp only [ρs, indicator_of_mem this]; exact le_rfl
      _ ≤ _ := C.uflow.sum_len_le _ (fun k _ => B.piece_meas _ _)
          (fun k hk k' hk' hne => B.piece_disj f.1 _ _
            (hlen hf k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2)
            (hlen hf k' (Finset.mem_Icc.1 hk').1 (Finset.mem_Icc.1 hk').2) (hinj k hk k' hk' hne))
          fun k _ => B.piece_sub _ _
  have hmain := C.uflow.length_area hρs hlong
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hw := B.w_pos
  have hX : (0:ℝ) ≤ p * κ * w + 18 * p := by positivity
  -- divide by `m ^ 2`
  have h1 : ENNReal.ofReal (m ^ 2) * C.μu F ≤
      ENNReal.ofReal (m ^ 2) * ENNReal.ofReal (2 * κ * d * C.e * (p * κ * w + 18 * p) / m) := by
    calc _ = (m : ℝ≥0∞) ^ 2 * C.μu F := by
          rw [ENNReal.ofReal_pow hm0.le, ENNReal.ofReal_natCast]
      _ ≤ _ := hmain.trans (mul_le_mul_right harea _)
      _ = ENNReal.ofReal (κ * (m * ((2 * (d * C.e) : ℕ) * (p * κ * w + 18 * p)))) := by
          rw [ENNReal.ofReal_mul hκ, ENNReal.ofReal_mul hm0.le, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; field_simp
  exact (ENNReal.mul_le_mul_iff_right (by simpa using (by omega : m ≠ 0)) ENNReal.ofReal_ne_top).1 h1

include C in
/-- **Proposition 3.10.** The leaves that are not rejected and reach `m` distinct disks other than the start
have mass at most `4 κ d p w / m + C p`, where `C = C310 d τ T m (a m)` does not depend on `p`, `w` or the map. -/
theorem mass_long_le {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    B.μ.real (B.Long m a) ≤ 4 * κ * d * (p * w) / m + C310 d τ T m (a m) * p := by
  obtain ⟨F, hFm, hF, hrest⟩ := C.exists_flanked hm ha hanti
  have h1 := C.mass_flanked_le hm hanti hFm hF
  have hκ1 := B.κ_ge
  have hκ2 := B.κ_le
  have hw := B.w_pos
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he : (0:ℝ) < C.e := by exact_mod_cast C.e_pos
  have hY : (0:ℝ) ≤ 2 * κ * d * C.e * (p * κ * w + 18 * p) / m := by positivity
  have hprod : C.μu (C.LongU m a) = B.μ (B.Long m a) * C.e := by
    have : C.LongU m a = B.Long m a ×ˢ univ := by ext z; simp [LongU]
    rw [this, μu, Measure.prod_prod, Measure.count_univ]; simp
  have h2 : C.μu (C.LongU m a) ≤ ENNReal.ofReal (20 * (p * C.e * bundleBound d τ T m (a m)) +
      2 * κ * d * C.e * (p * κ * w + 18 * p) / m) := by
    calc _ ≤ C.μu (C.LongU m a \ F) + C.μu F :=
          (measure_mono (fun z hz => by
            by_cases h : z ∈ F
            · exact Or.inr h
            · exact Or.inl ⟨hz, h⟩)).trans (measure_union_le _ _)
      _ ≤ _ := add_le_add hrest h1
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) hY, ← ENNReal.ofReal_natCast]
          push_cast; rfl
  rw [hprod] at h2
  have h3 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h3
  change B.μ.real (B.Long m a) * C.e ≤ _ at h3
  have h4 : B.μ.real (B.Long m a) ≤ 20 * p * bundleBound d τ T m (a m) + 2 * κ * d * (p * κ * w + 18 * p) / m := by
    refine le_of_mul_le_mul_right (h3.trans (le_of_eq ?_)) he
    field_simp
  refine h4.trans ?_
  have hd : (0:ℝ) < d := by exact_mod_cast B.d_pos
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
  have h5 : 2 * κ * d * (p * κ * w + 18 * p) / m =
      (2 * κ * κ) * (d * (p * w)) / m + (36 * κ) * (d * p) / m := by ring
  have h6 : (2 * κ * κ) * (d * (p * w)) / m ≤ 4 * κ * d * (p * w) / m := by
    have : (2 * κ * κ) * (d * (p * w)) ≤ 4 * κ * d * (p * w) := by
      have h7 : (0:ℝ) ≤ d * (p * w) := by positivity
      nlinarith [mul_nonneg (by nlinarith : (0:ℝ) ≤ 4 * κ - 2 * κ * κ) h7]
    gcongr
  have h7 : (36 * κ) * (d * p) / m ≤ 40 * d * p := by
    have h8 : (0:ℝ) ≤ d * p := by positivity
    calc _ ≤ (36 * κ) * (d * p) := div_le_self (by positivity) hm0
      _ ≤ _ := by nlinarith
  rw [h5, C310]; nlinarith

end Cover
end GeneralMultibrot.PrimitiveWalkLossFull
