/-
General-degree transfer of the first-entry and wandering-component
coefficient construction of Kaarel Kurik, MLC/PcB.lean, Apache-2.0 pinned
commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296. The seed is an arbitrary
bounded measurable function, not necessarily constant.
-/
module

public import GeneralMultibrot.RigidityCompactness

@[expose] public section

open Set Filter Topology Complex Function MeasureTheory
open scoped ComplexConjugate ENNReal

namespace GeneralMultibrot.RigidityCoefficientSpread

noncomputable def dd (d : ℕ) (z : ℂ) : ℂ := (d : ℂ)*z^(d-1)
noncomputable def dl (d : ℕ) (c : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => 1
  | k+1,z => dl d c k (criticalIter d c z) * dd d z

theorem dl_succ (d : ℕ) (c : ℂ) (k : ℕ) (z : ℂ) :
    dl d c (k+1) z = dd d ((criticalIter d c)^[k] z) * dl d c k z := by
  induction k generalizing z with
  | zero => simp [dl]
  | succ k ih => rw [dl, ih, iterate_succ_apply, dl]; ring

theorem dl_cont (d : ℕ) (c : ℂ) (k : ℕ) : Continuous (dl d c k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact (ih.comp (by unfold criticalIter; fun_prop)).mul (by unfold dd; fun_prop)

theorem dl_hasDerivAt (d : ℕ) (c : ℂ) (k : ℕ) (z : ℂ) :
    HasDerivAt ((criticalIter d c)^[k]) (dl d c k z) z := by
  induction k generalizing z with
  | zero => simpa [dl] using hasDerivAt_id z
  | succ k ih =>
    rw [iterate_succ]
    exact (ih (criticalIter d c z)).comp z (hasDerivAt_criticalIter d c z)

theorem turn_le (e : ℂ) {b : ℂ} {κ : ℝ} (h : ‖b‖ ≤ κ) :
    ‖b * conj e / e‖ ≤ κ := by
  by_cases he : e = 0
  · rw [he, div_zero, norm_zero]
    exact (norm_nonneg _).trans h
  · rw [norm_div,norm_mul,RCLike.norm_conj,mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 he)]
    exact h

theorem turn_le' (e : ℂ) {b : ℂ} {κ : ℝ} (h : ‖b‖ ≤ κ) :
    ‖b * e / conj e‖ ≤ κ := by
  have h' := turn_le (conj e) h
  rwa [conj_conj] at h'

/-- Exact coefficient pullback by first entry into a forward-invariant
    measurable set. The potential critical zeros are handled separately. -/
theorem entry (d : ℕ) (c : ℂ) {Ω : Set ℂ} (hΩ : MeasurableSet Ω)
    (hf : ∀ z ∈ Ω, criticalIter d c z ∈ Ω) {ν : ℂ → ℂ}
    (hν : Measurable ν) {κ : ℝ} (hκ : ∀ z, ‖ν z‖ ≤ κ)
    (h0 : ∀ z ∉ Ω, ν z = 0)
    (hinv : ∀ z ∈ Ω, ν (criticalIter d c z) * conj (dd d z) = ν z * dd d z) :
    ∃ μ : ℂ → ℂ, Measurable μ ∧ (∀ z, ‖μ z‖ ≤ κ) ∧
      (∀ z ∈ Ω, μ z = ν z) ∧
      (∀ z, (∀ m, (criticalIter d c)^[m] z ∉ Ω) → μ z = 0) ∧
      ∀ z, μ (criticalIter d c z) * conj (dd d z) = μ z * dd d z := by
  classical
  have hic : ∀ k, Measurable (criticalIter d c)^[k] := fun k =>
    (show Continuous (criticalIter d c) from by unfold criticalIter; fun_prop).iterate k |>.measurable
  let q : ℕ → ℂ → Prop := fun k z => (criticalIter d c)^[k] z ∈ Ω ∨
      ∀ m, (criticalIter d c)^[m] z ∉ Ω
  have hex : ∀ z, ∃ k, q k z := fun z => by
    by_cases h : ∃ m, (criticalIter d c)^[m] z ∈ Ω
    · exact h.imp fun _ => Or.inl
    · push_neg at h
      exact ⟨0,.inr h⟩
  let m : ℕ → ℂ → ℂ := fun k z => ν ((criticalIter d c)^[k] z) * conj (dl d c k z) / dl d c k z
  have first : ∀ z k, (criticalIter d c)^[k] z ∈ Ω →
      (∀ i < k, (criticalIter d c)^[i] z ∉ Ω) →
      m (Nat.find (hex z)) z = m k z := fun z k h1 h2 => by
    congr 1
    refine (Nat.find_eq_iff _).2 ⟨.inl h1,fun i hi h => ?_⟩
    rcases h with h | h
    · exact h2 i hi h
    · exact h k h1
  have never : ∀ z, (∀ i, (criticalIter d c)^[i] z ∉ Ω) →
      m (Nat.find (hex z)) z = 0 := fun z h => by
    simp only [m]
    rw [h0 _ (h _),zero_mul,zero_div]
  have onΩ : ∀ z ∈ Ω, m (Nat.find (hex z)) z = ν z := fun z hz => by
    rw [first z 0 hz (fun i hi => absurd hi (Nat.not_lt_zero _))]
    simp [m,dl]
  refine ⟨fun z => m (Nat.find (hex z)) z,
      Measurable.find (fun k => ?_) (fun k => ?_) hex,
      fun z => turn_le _ (hκ _),onΩ,never,fun z => ?_⟩
  · exact ((hν.comp (hic k)).mul (continuous_conj.measurable.comp (dl_cont d c k).measurable)).div
      (dl_cont d c k).measurable
  · have he : {z | q k z} = (criticalIter d c)^[k] ⁻¹' Ω ∪
        ⋂ m, ((criticalIter d c)^[m] ⁻¹' Ω)ᶜ := by ext z; simp [q]
    rw [he]
    exact (hic k hΩ).union (MeasurableSet.iInter fun m => (hic m hΩ).compl)
  · by_cases hz : z ∈ Ω
    · simp only
      rw [onΩ z hz,onΩ _ (hf z hz)]
      exact hinv z hz
    by_cases h : ∃ k, (criticalIter d c)^[k] (criticalIter d c z) ∈ Ω
    · have h1 := Nat.find_spec h
      have h2 := fun i (hi : i < Nat.find h) => Nat.find_min h hi
      let k := Nat.find h
      simp only
      rw [first (criticalIter d c z) k h1 h2,
        first z (k+1) h1 (fun i hi => by
          rcases i with _ | i
          · exact hz
          · exact h2 i (by omega))]
      simp only [m,dl,iterate_succ_apply]
      by_cases e1 : dd d z = 0
      · simp [e1]
      by_cases e2 : dl d c k (criticalIter d c z) = 0
      · simp [e2]
      simp only [map_mul]
      field_simp
    · push_neg at h
      simp only
      rw [never _ h,never z (fun i => by
        rcases i with _ | i
        · exact hz
        · exact h i)]
      simp

/-- Compact inverse branch for actual iterates. -/
theorem exists_inv_on_compact {S : Set ℂ} (hS : IsCompact S) {g : ℂ → ℂ}
    (hg : ContinuousOn g S) (hi : InjOn g S) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ (g '' S) ∧ ∀ w ∈ S, ψ (g w) = w := by
  let ψ := invFunOn g S
  have h1 : ∀ w ∈ S, ψ (g w) = w := fun w hw => hi.leftInvOn_invFunOn hw
  refine ⟨ψ,continuousOn_iff_isClosed.2 (fun t ht =>
    ⟨g '' (S ∩ t),((hS.inter_right ht).image_of_continuousOn (hg.mono inter_subset_left)).isClosed,?_⟩),h1⟩
  ext w
  constructor
  · rintro ⟨h2,⟨v,hv,rfl⟩⟩
    rw [mem_preimage,h1 v hv] at h2
    exact ⟨⟨v,⟨hv,h2⟩,rfl⟩,⟨v,hv,rfl⟩⟩
  · rintro ⟨⟨v,hv,rfl⟩,h3⟩
    exact ⟨by rw [mem_preimage,h1 v hv.1]; exact hv.2,h3⟩

/-- Actual disjoint forward wandering images carry any bounded measurable
    compactly supported seed. All-degree derivative transports and the
    first-entry pullback are explicit. No inverse outside an actual compact
    injective image is used. -/
theorem spread (d : ℕ) (hd : 2 ≤ d) (c : ℂ) {W D : Set ℂ}
    (hW : W ⊆ filledJuliaSet d c)
    (hD : IsCompact D) (hDW : D ⊆ W)
    (hwand : ∀ i j : ℕ, i ≠ j →
      Disjoint ((criticalIter d c)^[i] '' W) ((criticalIter d c)^[j] '' W))
    (hinj : ∀ j, InjOn (criticalIter d c)^[j] W)
    {ν0 : ℂ → ℂ} (hν0 : Measurable ν0) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ z, ‖ν0 z‖ ≤ κ) :
    ∃ μ : ℂ → ℂ, Measurable μ ∧ (∀ z, ‖μ z‖ ≤ κ) ∧
      (∀ z ∉ filledJuliaSet d c, μ z = 0) ∧
      (∀ z, μ (criticalIter d c z) * conj (dd d z) = μ z * dd d z) ∧
      (∀ z ∈ D, μ z = ν0 z) ∧ ∀ z ∈ W, z ∉ D → μ z = 0 := by
  classical
  let f := criticalIter d c
  have hc : Continuous f := by unfold f criticalIter; fun_prop
  have hcont : ∀ j, Continuous f^[j] := fun j => hc.iterate j
  have uniq : ∀ i j, ∀ w ∈ W, ∀ w' ∈ W, f^[i] w = f^[j] w' → i = j :=
    fun i j w hw w' hw' e => by
      by_contra hij
      exact disjoint_left.1 (hwand i j hij) (mem_image_of_mem _ hw)
        (e ▸ mem_image_of_mem _ hw')
  choose ψ hψc hψ using fun j => exists_inv_on_compact hD (hcont j).continuousOn ((hinj j).mono hDW)
  let S : ℕ → Set ℂ := fun j => f^[j] '' D
  have hSm : ∀ j, MeasurableSet (S j) := fun j => (hD.image (hcont j)).measurableSet
  let Ω : Set ℂ := ⋃ j, S j
  have hΩm : MeasurableSet Ω := MeasurableSet.iUnion hSm
  let h : ℕ → ℂ → ℂ := fun j => (S j).indicator fun w =>
    ν0 (ψ j w) * dl d c j (ψ j w) / conj (dl d c j (ψ j w))
  have hex : ∀ w, ∃ j, w ∈ S j ∨ w ∉ Ω := fun w => by
    by_cases hx : w ∈ Ω
    · obtain ⟨j,hj⟩ := mem_iUnion.1 hx
      exact ⟨j,.inl hj⟩
    · exact ⟨0,.inr hx⟩
  have hν : ∀ j, ∀ w ∈ D, h (Nat.find (hex (f^[j] w))) (f^[j] w) =
      ν0 w * dl d c j w / conj (dl d c j w) := fun j w hw => by
    have hm : f^[j] w ∈ S j := mem_image_of_mem _ hw
    have e : Nat.find (hex (f^[j] w)) = j := by
      rcases Nat.find_spec (hex (f^[j] w)) with h1 | h1
      · obtain ⟨w',hw',e'⟩ := h1
        exact uniq _ _ w' (hDW hw') w (hDW hw) e'
      · exact absurd (mem_iUnion.2 ⟨j,hm⟩) h1
    rw [e]
    simp only [h,indicator_of_mem hm,hψ j w hw]
  obtain ⟨μ,m1,m2,m3,m4,m5⟩ := entry d c (Ω := Ω) (κ := κ) hΩm
    (fun w hw => by
      obtain ⟨j,v,hv,rfl⟩ := mem_iUnion.1 hw
      exact mem_iUnion.2 ⟨j+1,v,hv,iterate_succ_apply' _ _ _⟩)
    (ν := fun w => h (Nat.find (hex w)) w)
    (Measurable.find (fun j => by
      have h2 : Measurable ((S j).indicator (ψ j)) := by
        have hh := ContinuousOn.measurable_piecewise (f := ψ j) (g := (0 : ℂ → ℂ))
          (hψc j) continuous_zero.continuousOn (hSm j)
        rwa [piecewise_eq_indicator] at hh
      have h3 : h j = (S j).indicator fun w =>
          ν0 ((S j).indicator (ψ j) w) * dl d c j ((S j).indicator (ψ j) w) /
            conj (dl d c j ((S j).indicator (ψ j) w)) := by
        funext w
        by_cases hx : w ∈ S j
        · simp only [h,indicator_of_mem hx]
        · simp only [h,indicator_of_notMem hx]
      rw [h3]
      have h4 := (dl_cont d c j).measurable.comp h2
      exact (((hν0.comp h2).mul h4).div (continuous_conj.measurable.comp h4)).indicator (hSm j))
      (fun j => (hSm j).union hΩm.compl) hex)
    (fun w => by
      simp only [h]
      by_cases hx : w ∈ S (Nat.find (hex w))
      · rw [indicator_of_mem hx]
        exact turn_le' _ (hκ _)
      · rw [indicator_of_notMem hx,norm_zero]
        exact hκ0)
    (fun w hx => indicator_of_notMem (fun h1 => hx (mem_iUnion.2 ⟨_,h1⟩)) _)
    (fun w hx => by
      obtain ⟨j,v,hv,rfl⟩ := mem_iUnion.1 hx
      have h1 := hν (j+1) v hv
      rw [iterate_succ_apply'] at h1
      change _ at h1
      rw [h1,hν j v hv,dl_succ]
      let a := f^[j] v
      change ν0 v*(dd d a*dl d c j v)/conj (dd d a*dl d c j v)*conj (dd d a) =
        ν0 v*dl d c j v/conj (dl d c j v)*dd d a
      by_cases e1 : dd d a = 0
      · simp [e1]
      by_cases e2 : dl d c j v = 0
      · simp [e2]
      have e3 : conj (dd d a) ≠ 0 := (map_ne_zero _).2 e1
      have e4 : conj (dl d c j v) ≠ 0 := (map_ne_zero _).2 e2
      simp only [map_mul]
      field_simp
      <;> ring)
  have hmem : ∀ j z, f^[j] z ∈ filledJuliaSet d c ↔ z ∈ filledJuliaSet d c := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro z
      rw [iterate_succ_apply',show f (f^[j] z) ∈ filledJuliaSet d c ↔ f^[j] z ∈ filledJuliaSet d c by
        change f^[j] z ∈ (criticalIter d c) ⁻¹' filledJuliaSet d c ↔ _
        rw [preimage_filledJuliaSet hd c],ih]
  have hΩK : Ω ⊆ filledJuliaSet d c := fun w hx => by
    obtain ⟨j,v,hv,rfl⟩ := mem_iUnion.1 hx
    exact (hmem j v).2 (hW (hDW hv))
  refine ⟨μ,m1,m2,fun z hz => m4 z fun m hm => hz ((hmem m z).1 (hΩK hm)),m5,?_,?_⟩
  · intro z hz
    rw [m3 z (mem_iUnion.2 ⟨0,z,hz,rfl⟩)]
    have he := hν 0 z hz
    simpa [dl] using he
  · intro z hz hDz
    apply m4 z
    intro m hm
    obtain ⟨j,v,hv,e⟩ := mem_iUnion.1 hm
    obtain rfl := uniq _ _ v (hDW hv) z hz e
    exact hDz (hinj _ (hDW hv) hz e ▸ hv)

end GeneralMultibrot.RigidityCoefficientSpread
