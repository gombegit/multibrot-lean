/- Degree-d adaptation of Kaarel Kurik, mandelbrot-mlc, Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; Collars.lean 3744–4469. Actual depth d^{-s} and true marked cyclic phase. -/
module
public import GeneralMultibrot.UnboundedCollarHalving

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

namespace GeneralMultibrot.UnboundedNearRoot
open Function ElementarySchottkyConsequences
open UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]
open Cyc (E)
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a b : ℝ}

/-! ## The portrait rays -/

/-- True normalized conformal disk coordinate for the real multiplier exp(-1/J). -/
noncomputable def diskRad (J : ℝ) : ℝ := Real.exp (-1 / (((Deg.d-1:ℕ):ℝ)*J))

/-- **The portrait rays** of the component, [Jas26b, Section 17.1 and 17.2]. They form one cycle of `n` rays under `f`; they are
numbered by `ℤ/n` so that `f` takes the ray `j` to the ray `j + 1` and the ray `0` lands at `α_0` (so the ray `j` lands at `α_j`).
`pt j d μ` is the point of depth `d` (potential `2^{-d}`) of the ray `j` at the parameter `ψ_H(μ)`, `μ ∈ D`. ACCEPTED: the
Böttcher coordinate at parameters of `M`, its holomorphic dependence on the parameter, the landing of the rays at the repelling
cycle and its stability on `H` (Douady-Hubbard, Milnor); `|c| ≤ 2` on `M`. -/
structure Rays (Z : Cyc C Λ) (A : Vert Z) where
  pt : ℤ → ℝ → ℂ → ℂ
  per : ∀ j, pt (j + Z.n) = pt j
  dyn : ∀ j d, ∀ s : ℂ, s.re < Λ → ‖1 + exp s‖ < 1 → f (Z.c s) (pt j d (1 + exp s)) = pt (j + 1) (d - 1) (1 + exp s)
  cont : ∀ j, ContinuousOn (fun p : ℝ × ℂ => pt j p.1 p.2) {p | ‖p.2‖ < 1}
  diff : ∀ j d, ∀ μ : ℂ, ‖μ‖ < 1 → ‖μ-1‖ < Real.exp Λ → DifferentiableAt ℂ (pt j d) μ
  /-- The genuine conformal disk ζ-coordinate, holomorphic even at the center. -/
  diskPt : ℤ → ℝ → ℂ → ℂ
  disk_diff : ∀ j d, DifferentiableOn ℂ (diskPt j d) (ball 0 1)
  disk_center : ∀ j d, diskPt j d 0=pt j d 0
  disk_radial : ∀ j d J,0<J→(sJ J).re<Λ→diskPt j d (diskRad J)=pt j d (Real.exp (-1/J))
  green : ∀ j d, ∀ s : ℂ, s.re < Λ → ‖1 + exp s‖ < 1 → HasGreen (Z.c s) (pt j d (1 + exp s)) ((Deg.d:ℝ)^(-d))
  land : ∀ j, ∀ s : ℂ, s.re < Λ → ‖1 + exp s‖ < 1 → Tendsto (fun d => pt j d (1 + exp s)) atTop (𝓝 (A.α j s))
  c_le : ∀ s : ℂ, s.re < Λ → ‖1 + exp s‖ < 1 → ‖Z.c s‖ ≤ 2

/-- a satellite component near its root, with its vertices, portrait rays and the number `U` of Section 11 -/
structure Sat (C Λ : ℝ) where
  Z : Cyc C Λ
  A : Vert Z
  R : Rays Z A
  U : ℝ
  one_le : 1 ≤ U

/-- the point `w_ρ(tJ)`, of depth `n t J`, of the ray `j`, at `μ = e^{-1/J}` -/
noncomputable def Sat.p (X : Sat C Λ) (J t : ℝ) (j : ℤ) : ℂ := X.R.pt j (X.Z.n * t * J) (Real.exp (-1 / J))

/-- The conclusion of **Proposition 17.7 (entry)** for a class `𝓒` of components; proved in `prop_17_7` from the NEW inputs Lemma 6.5 and
Proposition 11.3(b): `C_{λ,J₀}` and `k_{λ,J₀}` are the same for all
components of the class. -/
def Entry (𝓒 : Set (Sat C Λ)) : Prop := ∀ lam : ℝ, 0 < lam → ∃ J₁ : ℝ, ∀ J₀, J₁ ≤ J₀ → ∃ (K : ℝ) (N : ℕ), ∀ X ∈ 𝓒, N ≤ X.Z.k →
  ∀ J ∈ Icc J₀ (2 * J₀), ∀ j, ∀ d : ℝ, X.Z.n * K * X.U ≤ d → X.R.pt j d (Real.exp (-1 / J)) ∈ X.Z.inside j (sJ J) lam

/-- "for `k` large and `J/U` large", uniformly in the components of the class -/
noncomputable def satLim (𝓒 : Set (Sat C Λ)) : Filter (Sat C Λ × ℝ) :=
  comap (fun x => x.1.Z.k) atTop ⊓ comap (fun x => x.2 / x.1.U) atTop ⊓ 𝓟 {x | x.1 ∈ 𝓒}

lemma eventually_sat {𝓒 : Set (Sat C Λ)} {p : Sat C Λ × ℝ → Prop} : (∀ᶠ x in satLim 𝓒, p x) ↔
    ∃ (N : ℕ) (K : ℝ), ∀ X ∈ 𝓒, N ≤ X.Z.k → ∀ J, K * X.U ≤ J → p (X, J) := by
  have hU : ∀ X : Sat C Λ, 0 < X.U := fun X => by linarith [X.one_le]
  constructor
  · intro h
    rw [satLim, eventually_inf_principal, Filter.Eventually, mem_inf_iff_superset] at h
    obtain ⟨A, ⟨A', hA', hA⟩, B, ⟨B', hB', hB⟩, hAB⟩ := h
    obtain ⟨N, hN⟩ := mem_atTop_sets.1 hA'
    obtain ⟨K, hK⟩ := mem_atTop_sets.1 hB'
    exact ⟨N, K, fun X hX hk J hJ => hAB ⟨hA (hN _ hk), hB (hK _ ((le_div_iff₀ (hU X)).2 hJ))⟩ hX⟩
  · rintro ⟨N, K, h⟩
    rw [satLim, eventually_inf_principal]
    have h1 : ∀ᶠ x : Sat C Λ × ℝ in comap (fun x => x.1.Z.k) atTop ⊓ comap (fun x => x.2 / x.1.U) atTop, N ≤ x.1.Z.k :=
      (tendsto_comap.mono_left inf_le_left).eventually_ge_atTop N
    have h2 : ∀ᶠ x : Sat C Λ × ℝ in comap (fun x => x.1.Z.k) atTop ⊓ comap (fun x => x.2 / x.1.U) atTop, K ≤ x.2 / x.1.U :=
      (tendsto_comap.mono_left inf_le_right).eventually_ge_atTop K
    filter_upwards [h1, h2] with x h3 h4 h5
    exact h x.1 h5 h3 x.2 (by rwa [le_div_iff₀ (hU _)] at h4)

/-- cutoffs for `k` and `J` are cutoffs for `k` and `J/U`, as `U ≥ 1` -/
lemma sat_of_real {𝓒 : Set (Sat C Λ)} {p : Cyc C Λ → ℝ → Prop} (h : ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k →
    ∀ J, J₀ ≤ J → p Z J) : ∀ᶠ x in satLim 𝓒, p x.1.Z x.2 := by
  obtain ⟨N, J₀, h1, H⟩ := h
  refine eventually_sat.2 ⟨N, J₀, fun X _ hk J hJ => H X.Z hk J (le_trans ?_ hJ)⟩
  nlinarith [X.one_le]

lemma sat_J {𝓒 : Set (Sat C Λ)} (r : ℝ) : ∀ᶠ x in satLim 𝓒, r ≤ x.2 :=
  sat_of_real (p := fun _ J => r ≤ J) ⟨0, max 1 r, le_max_left _ _, fun _ _ _ hJ => (le_max_right _ _).trans hJ⟩

lemma sat_s {𝓒 : Set (Sat C Λ)} : ∀ᶠ x in satLim 𝓒, (sJ x.2).re < Λ := by
  obtain ⟨N, J₀, h1, H⟩ := real_cutoff (lim_s (C := C) Λ)
  exact sat_of_real (p := fun _ J => (sJ J).re < Λ) ⟨N, J₀, h1, fun Z hk J hJ => H Z hk J hJ 0⟩

namespace Rays
variable {A : Vert Z} (R : Rays Z A)

lemma iter (j : ℤ) (d : ℝ) (hs : s.re < Λ) (hs' : ‖1 + exp s‖ < 1) (l : ℕ) :
    (f (Z.c s))^[l] (R.pt j d (1 + exp s)) = R.pt (j + l) (d - l) (1 + exp s) := by
  induction l with
  | zero => simp
  | succ l ih => rw [Function.iterate_succ_apply', ih, R.dyn _ _ s hs hs']; push_cast; congr 1 <;> ring

lemma movseq (j : ℤ) (d : ℝ) : MovSeq Z fun m => R.pt j (d - Z.n * m) := by
  refine ⟨fun m => ⟨R.diff j _, fun s hs hs' hb => ?_⟩, fun m s hs hs' => ?_⟩
  · have := (R.green j (d - Z.n * m) s hs hs').eq_zero hb
    exact (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<Deg.d by have := Deg.hd; omega)) _).ne' this
  · rw [F, R.iter _ _ hs hs', R.per]; congr 1; push_cast; ring

end Rays

lemma pt_congr {A : Vert Z} (R : Rays Z A) {j j' : ℤ} (h : (Z.n : ℤ) ∣ j' - j) : R.pt j' = R.pt j := by
  obtain ⟨m, hm⟩ := h
  have key : ∀ (m : ℕ) (j : ℤ), R.pt (j + Z.n * m) = R.pt j := fun m => by
    induction m with
    | zero => intro j; simp
    | succ m ih => intro j; rw [← ih j, ← R.per (j + Z.n * m)]; congr 1; push_cast; ring
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [show j' = j + Z.n * m by linarith]; exact key m j
  · rw [show j = j' + Z.n * m by linarith]; exact (key m j').symm

/-! ## Proposition 17.9(a): the levels -/

/-- **Proposition 17.9(a), upper bound** (the depth test) -/
lemma level_upper (hC : 0 < C) (hS : Schottky) (𝓒 : Set (Sat C Λ)) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) :
    ∀ᶠ x in satLim 𝓒, ∀ j, ∀ t ≤ lam - η, x.1.p x.2 t j ∉ x.1.Z.inside j (sJ x.2) lam := by
  have h1 := sat_of_real (𝓒 := 𝓒) (lemma_17_2_d (C := C) (Λ := Λ) hC hS hl (half_pos hη))
  filter_upwards [h1, sat_s, sat_J 1] with x h2 hs hJ j t ht hin
  obtain ⟨X, J⟩ := x
  simp only at h2 hs hJ hin
  have hJ0 : 0 < J := by linarith
  have h3 := one_add_exp_sJ hJ0
  have h4 := X.R.green j (X.Z.n * t * J) _ hs h3.2
  rw [h3.1] at h4
  have h5 := h2 (X.R.c_le _ hs h3.2) j _ hin _ h4
  rw [Real.rpow_le_rpow_left_iff (by exact_mod_cast (show 1<Deg.d by have := Deg.hd; omega))] at h5
  have hn : (0 : ℝ) < X.Z.n := by exact_mod_cast X.Z.n_pos
  have h6 : X.Z.n * ((lam - η / 2) * J) - X.Z.n * t * J = X.Z.n * J * (lam - η / 2 - t) := by ring
  have h7 : 0 < X.Z.n * J * (lam - η / 2 - t) := mul_pos (mul_pos hn hJ0) (by linarith)
  linarith

/-- **Proposition 17.9(a), lower bound** -/
lemma level_lower (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Sat C Λ)} (hE : Entry 𝓒) {lam η : ℝ} (hl : 0 < lam) (hη : 0 < η) :
    ∀ᶠ x in satLim 𝓒, ∀ j, ∀ t ≥ lam + η, x.1.p x.2 t j ∈ x.1.Z.inside j (sJ x.2) lam := by
  set δ := min lam η / 20
  have hm : 0 < min lam η := lt_min hl hη
  have hδ : 0 < δ := by positivity
  have hδl : 20 * δ ≤ lam := by simp only [δ]; linarith [min_le_left lam η]
  have hδη : 20 * δ ≤ η := by simp only [δ]; linarith [min_le_right lam η]
  obtain ⟨N₁, J₁, h1, H1⟩ := lemma_17_8 (C := C) (Λ := Λ) hC hS (lam := lam) (δ := δ) hδ (by linarith)
  obtain ⟨J₂, H2⟩ := hE (lam + 2 * δ) (by linarith)
  obtain ⟨N₃, J₃, h3, H3⟩ := good_real (C := C) (Λ := Λ) hC hS (a := lam / 4) (c := lam / 2) (b := 2 * lam) (by linarith) (by linarith)
    (by linarith)
  set J₀ := max J₁ (max J₂ J₃)
  have hJ₀1 : J₁ ≤ J₀ := le_max_left _ _
  have hJ₀2 : J₂ ≤ J₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hJ₀3 : J₃ ≤ J₀ := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨K, N₂, H2⟩ := H2 J₀ hJ₀2
  have hcol := sat_of_real (𝓒 := 𝓒) (p := fun Z J => ∀ A : Vert Z, Collars A (sJ J) (lam / 4) (lam / 2) (2 * lam))
    (collars_real (C := C) (Λ := Λ) hC hS (by linarith) (by linarith) (by linarith))
  obtain ⟨N₄, K₄, H4⟩ := eventually_sat.1 (hcol.and sat_s)
  refine eventually_sat.2 ⟨max N₁ (max N₂ (max N₃ N₄)), max J₀ (max (2 * K / η) K₄), fun X hX hk J hJ j t ht => ?_⟩
  simp only [max_le_iff] at hk
  have hU := X.one_le
  have q1 : J₀ ≤ J := by nlinarith [mul_le_mul_of_nonneg_right (le_max_left J₀ (max (2 * K / η) K₄)) (by linarith : 0 ≤ X.U)]
  have q2 : 2 * K / η * X.U ≤ J :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right J₀ _)) (by linarith)).trans hJ
  have q3 : K₄ * X.U ≤ J := (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right J₀ _)) (by linarith)).trans hJ
  obtain ⟨hcol, hs⟩ := H4 X hX hk.2.2.2 J q3
  have col := hcol X.A
  simp only at hs
  have hJ0 : 0 < J := by linarith
  have hn : (0 : ℝ) < X.Z.n := by exact_mod_cast X.Z.n_pos
  have hlI : lam ∈ Icc (lam / 2) (2 * lam) := ⟨by linarith, by linarith⟩
  have hsJ := one_add_exp_sJ hJ0
  -- the part of the ray from the point to the vertex
  set S := (fun t' : ℝ => X.p J t' j) '' Ici t
  have hpc : Continuous fun t' : ℝ => X.p J t' j := by
    refine ContinuousOn.comp_continuous (X.R.cont j) (f := fun t' : ℝ => ((X.Z.n * t' * J, (Real.exp (-1 / J) : ℂ)) : ℝ × ℂ))
      (by fun_prop) (fun t' => ?_)
    have := hsJ.2; rwa [hsJ.1] at this
  have hSc : IsPreconnected S := isPreconnected_Ici.image _ hpc.continuousOn
  have hαS : X.A.α j (sJ J) ∈ closure S := by
    have h5 := X.R.land j _ hs hsJ.2
    rw [hsJ.1] at h5
    have h6 : Tendsto (fun t' : ℝ => X.Z.n * t' * J) atTop atTop :=
      (tendsto_id.const_mul_atTop hn).atTop_mul_const hJ0
    refine mem_closure_of_tendsto (h5.comp h6) ?_
    filter_upwards [eventually_ge_atTop t] with t' ht' using ⟨t', ht', rfl⟩
  have hSc' : IsPreconnected (insert (X.A.α j (sJ J)) S) :=
    hSc.subset_closure (subset_insert _ _) (insert_subset hαS subset_closure)
  refine Collars.conn_inside (i := j) (lam := lam) hSc' ?_ (mem_insert _ _) ((col.α_iff j j lam hlI (by linarith)).2 (Same.refl j))
    (mem_insert_of_mem _ ⟨t, mem_Ici.2 le_rfl, rfl⟩)
  rw [Set.disjoint_left]
  rintro z (rfl | ⟨t', ht', rfl⟩) hz
  · exact col.good.fixed_off j hlI (X.A.fixed hs j) hz
  · -- the descent
    obtain ⟨ω, hω, he⟩ := hz
    have ht'' : lam + η ≤ t' := le_trans ht ht'
    obtain ⟨L', hL', m, hm, ω', h5, h6⟩ := H1 X.Z hk.1 J₀ hJ₀1 J q1 _ (X.R.movseq j (X.Z.n * t' * J)) j ω
      (by rw [hω]; constructor <;> linarith) (by simpa [Sat.p] using he)
    have h7 : X.Z.n * K * X.U ≤ X.Z.n * t' * J - X.Z.n * m := by
      have h8 : K * X.U ≤ η / 2 * J := by
        have e : 2 * K / η * X.U = 2 * (K * X.U) / η := by ring
        rw [e, div_le_iff₀ hη] at q2; linarith
      have h9 : η / 2 * J ≤ t' * J - m := by
        have : (lam + η) * J ≤ t' * J := by gcongr
        have : 5 * δ * J ≤ η / 2 * J := by gcongr; linarith
        nlinarith
      have := mul_le_mul_of_nonneg_left (h8.trans h9) hn.le
      calc _ = X.Z.n * (K * X.U) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have h8 := H2 X hX hk.2.1 L' ⟨hL'.1, hL'.2.le⟩ j _ h7
    rw [h5] at h8
    have G := H3 X.Z hk.2.2.1 L' (hJ₀3.trans hL'.1)
    exact Set.disjoint_left.1 (G.lower j (lam := lam + 2 * δ) (lam' := ω'.im) ⟨by linarith, by linarith⟩ (by linarith [h6.2])
      (by linarith [h6.1])) ⟨ω', rfl, rfl⟩ h8

/-- **Proposition 17.9(a), the level**: `w_ρ(tJ)` has level `t + o(1)`, uniformly for `t` in a compact interval. -/
lemma level_close (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Sat C Λ)} (hE : Entry 𝓒) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ x in satLim 𝓒, ∀ t ∈ Icc a b, ∀ j, ∃ ω : ℂ, |ω.im - t| ≤ ε ∧ x.1.p x.2 t j = x.1.Z.par j (sJ x.2) ω := by
  rcases lt_or_ge b a with hba | hab
  · exact Eventually.of_forall fun x t ht => absurd (ht.1.trans ht.2) (not_le.2 hba)
  set η := min ε (a / 4) / 2
  have hη : 0 < η := by positivity
  have hη1 : 2 * η ≤ ε := by simp only [η]; linarith [min_le_left ε (a / 4)]
  have hη2 : 2 * η ≤ a / 4 := by simp only [η]; linarith [min_le_right ε (a / 4)]
  obtain ⟨M, hM⟩ := exists_nat_gt ((b + 2 * η) / η + 1)
  have hgrid : ∀ᶠ x in satLim 𝓒, ∀ r ∈ Finset.range M, 0 < r →
      (∀ j, ∀ t ≤ r * η - η, x.1.p x.2 t j ∉ x.1.Z.inside j (sJ x.2) (r * η)) ∧
      ∀ j, ∀ t ≥ r * η + η, x.1.p x.2 t j ∈ x.1.Z.inside j (sJ x.2) (r * η) := by
    refine (Filter.eventually_all_finset _).2 fun r _ => ?_
    by_cases hr : 0 < r
    · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
      filter_upwards [level_upper hC hS 𝓒 (lam := r * η) (by positivity) hη, level_lower hC hS hE (lam := r * η) (by positivity) hη]
        with x h1 h2 _ using ⟨h1, h2⟩
    · exact Eventually.of_forall fun _ h => absurd h hr
  have hgood := sat_of_real (𝓒 := 𝓒) (good_real (C := C) (Λ := Λ) hC hS (a := a / 4) (c := a / 2) (b := b + a) (by linarith) (by linarith)
    (by linarith))
  filter_upwards [hgrid, hgood] with x h1 G t ht j
  have r1 : ((⌊(t - η) / η⌋₊ : ℕ) : ℝ) * η ≤ t - η := by
    have := Nat.floor_le (show 0 ≤ (t - η) / η from div_nonneg (by linarith [ht.1]) hη.le)
    rwa [le_div_iff₀ hη] at this
  have r2 : t - η < (((⌊(t - η) / η⌋₊ : ℕ) : ℝ) + 1) * η := by
    have := Nat.lt_floor_add_one ((t - η) / η); rwa [div_lt_iff₀ hη] at this
  have r3 : t + η ≤ ((⌈(t + η) / η⌉₊ : ℕ) : ℝ) * η := by
    have := Nat.le_ceil ((t + η) / η); rwa [div_le_iff₀ hη] at this
  have r4 : ((⌈(t + η) / η⌉₊ : ℕ) : ℝ) < (t + η) / η + 1 := Nat.ceil_lt_add_one (div_nonneg (by linarith [ht.1]) hη.le)
  have r4' : ((⌈(t + η) / η⌉₊ : ℕ) : ℝ) * η < t + 2 * η := by
    have := mul_lt_mul_of_pos_right r4 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at this; linarith
  set r := ⌊(t - η) / η⌋₊
  set r' := ⌈(t + η) / η⌉₊
  have hr'M : r' < M := by
    have : (r' : ℝ) < M := by
      refine r4.trans (lt_trans ?_ hM)
      have : (t + η) / η < (b + 2 * η) / η := div_lt_div_of_pos_right (by linarith [ht.2]) hη
      linarith
    exact_mod_cast this
  have hrr : r < r' := by
    have : (r : ℝ) * η < r' * η := by linarith
    exact_mod_cast lt_of_mul_lt_mul_right this hη.le
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := by
      by_contra h; push Not at h
      nlinarith [ht.1]
    exact_mod_cast this
  have h2 := (h1 r (Finset.mem_range.2 (hrr.trans hr'M)) hr0).2 j t (by linarith)
  have h3 := (h1 r' (Finset.mem_range.2 hr'M) (hr0.trans hrr)).1 j t (by linarith)
  obtain ⟨lam, hl, ω, hω, he⟩ := G.between j (l₁ := r * η) (l₂ := r' * η) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    (by linarith) (by linarith [ht.2]) h2 h3
  exact ⟨ω, by rw [hω, abs_le]; constructor <;> linarith [hl.1, hl.2], he⟩

/-- **Proposition 17.9(a), the position**: `w_ρ(tJ)` is near the middle at level `t` of an edge at `α`. -/
lemma position (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Sat C Λ)} (hE : Entry 𝓒) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ x in satLim 𝓒, ∀ t ∈ Icc a b, ∀ j, ∃ i, x.1.Z.Same j i ∧ ∃ ω : ℂ, ‖ω - (π + t * I)‖ ≤ ε ∧
      x.1.p x.2 t j = x.1.Z.par i (sJ x.2) ω := by
  set η := min (ε / 2) (a / 2)
  have hη : 0 < η := by positivity
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ a / 2 := min_le_right _ _
  have h1 := sat_of_real (𝓒 := 𝓒) (lemma_17_3 (C := C) (Λ := Λ) hC hS (a := a / 2) (b := b + a) (ε := ε / 2) (by linarith) (by positivity))
  filter_upwards [h1, level_close hC hS hE (b := b) ha hη] with x h1 h2 t ht j
  obtain ⟨ω, h3, h4⟩ := h2 t ht j
  obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red ω
  rw [par_shift] at h4
  rw [← him] at h3
  have h3' := abs_le.1 h3
  have hmov : Mov x.1.Z (x.1.R.pt j (x.1.Z.n * t * x.2)) := by simpa using (x.1.R.movseq j (x.1.Z.n * t * x.2)).mov 0
  have h5 := (h1 _ hmov (j + m * x.1.Z.h) ω₁.re hre ω₁.im ⟨by linarith [ht.1], by linarith [ht.2]⟩
    (by rw [re_add_im]; exact h4)).1.1
  refine ⟨j + m * x.1.Z.h, Same.shift j m, ω₁, ?_, h4⟩
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (ω₁ - (π + t * I)).re = ω₁.re - π := by simp
  have e2 : (ω₁ - (π + t * I)).im = ω₁.im - t := by simp
  rw [e1, e2]; linarith

end Cyc
end GeneralMultibrot.UnboundedNearRoot

namespace GeneralMultibrot.UnboundedNearRoot
open Function ElementarySchottkyConsequences
open UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]
open Cyc (E)
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a b : ℝ}

/-! ## Proposition 17.9(b), (d): the edge of a ray -/

/-- the point `w_ρ(tJ)` of the ray `j` is within `ε` (in the parameter of the collar) of the middle at level `t` of the edge
`(w_i, w_{i+h})`, an edge at `α_j` -/
def Sat.AtMid (X : Sat C Λ) (J t ε : ℝ) (j i : ℤ) : Prop :=
  X.Z.Same j i ∧ ∃ ω : ℂ, ‖ω - (π + t * I)‖ ≤ ε ∧ X.p J t j = X.Z.par i (sJ J) ω

lemma Sat.AtMid.mono {X : Sat C Λ} {J t ε ε' : ℝ} {j i : ℤ} (h : X.AtMid J t ε j i) (hε : ε ≤ ε') : X.AtMid J t ε' j i := by
  obtain ⟨h1, ω, h2, h3⟩ := h; exact ⟨h1, ω, h2.trans hε, h3⟩

lemma same_congr {i j i' j' : ℤ} (hi : (Z.n : ℤ) ∣ i' - i) (hj : (Z.n : ℤ) ∣ j' - j) (h : Z.Same j i) : Z.Same j' i' := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  rw [show i' - (j' + m * Z.h) = (i' - i) + (i - (j + m * Z.h)) - (j' - j) by ring]
  exact ((hi.add hm).sub hj)

lemma Sat.AtMid.congr {X : Sat C Λ} {J t ε : ℝ} {j i j' i' : ℤ} (h : X.AtMid J t ε j i) (hi : (X.Z.n : ℤ) ∣ i' - i)
    (hj : (X.Z.n : ℤ) ∣ j' - j) : X.AtMid J t ε j' i' := by
  obtain ⟨h1, ω, h2, h3⟩ := h
  refine ⟨same_congr hi hj h1, ω, h2, ?_⟩
  rw [par_congr hi, ← h3, Sat.p, Sat.p, pt_congr X.R hj]

/-- the edge is unique -/
lemma Sat.AtMid.unique {X : Sat C Λ} {J t ε a c b : ℝ} {j i i' : ℤ} (G : Good X.Z (sJ J) a c b) (hε : ε ≤ 1) (h1 : a + ε ≤ t)
    (h2 : t + ε ≤ b) (h : X.AtMid J t ε j i) (h' : X.AtMid J t ε j i') : (X.Z.n : ℤ) ∣ i' - i := by
  obtain ⟨-, ω, h3, h4⟩ := h
  obtain ⟨-, ω', h5, h6⟩ := h'
  have him : ∀ ω : ℂ, ‖ω - (π + t * I)‖ ≤ ε → ω.im ∈ Icc a b := fun ω hω => by
    have := abs_le.1 ((abs_im_le_norm _).trans hω)
    have e : (ω - (π + t * I)).im = ω.im - t := by simp
    rw [e] at this; constructor <;> linarith
  obtain ⟨m, hm, he⟩ := G.inj i i' ω ω' (him ω h3) (him ω' h5) (h4.symm.trans h6)
  have h7 : ‖ω - ω'‖ ≤ 2 := by
    have := norm_sub_le (ω - (π + t * I)) (ω' - (π + t * I))
    rw [sub_sub_sub_cancel_right] at this; linarith
  have h8 : m = 0 := by
    have h9 := (abs_re_le_norm _).trans h7
    have e : (ω - ω').re = 2 * π * m := by rw [he]; simp
    rw [e] at h9
    have hpi := Real.pi_gt_three
    have h10 := abs_le.1 h9
    have h11 : (m : ℝ) < 1 := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2 * π)
      linarith [h10.2]
    have h12 : (-1 : ℝ) < m := by
      by_contra h; push Not at h
      have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2 * π)
      linarith [h10.1]
    have h11' : m < 1 := by exact_mod_cast h11
    have h12' : -1 < m := by exact_mod_cast h12
    omega
  rw [h8] at hm; simpa using hm

lemma sJ_cont {J : ℝ} (hJ : 0 < J) : ContinuousAt sJ J := by
  have h1 : ContinuousAt (fun J : ℝ => Real.log (1 - Real.exp (-1 / J))) J := by
    refine ContinuousAt.log ?_ (kap_pos hJ).ne'
    exact continuousAt_const.sub (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hJ.ne'))
  exact (continuous_ofReal.continuousAt.comp h1).add continuousAt_const

/-- the point depends continuously on `(J, t)` -/
lemma Sat.p_cont (X : Sat C Λ) (j : ℤ) {q : ℝ × ℝ} (hq : 0 < q.1) : ContinuousAt (fun q : ℝ × ℝ => X.p q.1 q.2 j) q := by
  have h1 : IsOpen {p : ℝ × ℂ | ‖p.2‖ < 1} := isOpen_lt (by fun_prop) continuous_const
  have h2 := one_add_exp_sJ hq
  rw [h2.1] at h2
  have h3 := (X.R.cont j).continuousAt (h1.mem_nhds (show ((X.Z.n * q.2 * q.1, (Real.exp (-1 / q.1) : ℂ)) : ℝ × ℂ) ∈
    {p : ℝ × ℂ | ‖p.2‖ < 1} from h2.2))
  have h4 : ContinuousAt (fun q : ℝ × ℝ => ((X.Z.n * q.2 * q.1, (Real.exp (-1 / q.1) : ℂ)) : ℝ × ℂ)) q := by
    refine ContinuousAt.prodMk (by fun_prop) (continuous_ofReal.continuousAt.comp ?_)
    exact Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_fst hq.ne')
  exact ContinuousAt.comp_of_eq (f := fun q : ℝ × ℝ => ((X.Z.n * q.2 * q.1, (Real.exp (-1 / q.1) : ℂ)) : ℝ × ℂ)) h3 h4 rfl

/-- **Proposition 17.9(b)**: the edge does not depend on `J` and `t`. -/
lemma edge_const (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Sat C Λ)} (hE : Entry 𝓒) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (N : ℕ) (K : ℝ), ∀ X ∈ 𝓒, N ≤ X.Z.k → ∀ j, ∃ i, ∀ J, K * X.U ≤ J → ∀ t ∈ Icc a b, X.AtMid J t ε j i := by
  have hpi := Real.pi_gt_three
  rcases lt_or_ge b a with hba | hab
  · exact ⟨0, 0, fun X _ _ j => ⟨0, fun J _ t ht => absurd (ht.1.trans ht.2) (not_le.2 hba)⟩⟩
  set η := min ε (min 1 a) / 6
  have hm : 0 < min 1 a := lt_min one_pos ha
  have hη : 0 < η := by positivity
  have hη1 : 6 * η ≤ ε := by simp only [η]; linarith [min_le_left ε (min 1 a)]
  have hη2 : 6 * η ≤ 1 := by simp only [η]; linarith [min_le_right ε (min 1 a), min_le_left 1 a]
  have hη3 : 6 * η ≤ a := by simp only [η]; linarith [min_le_right ε (min 1 a), min_le_right 1 a]
  have h1 := position hC hS hE (a := a) (b := b) ha hη
  have h2 := sat_of_real (𝓒 := 𝓒) (good_real (C := C) (Λ := Λ) hC hS (a := a / 4) (c := a / 2) (b := b + 1) (by linarith) (by linarith)
    (by linarith))
  obtain ⟨d, hd, H⟩ := par_near (C := C) (Λ := Λ) hC hS (a := a / 4) (b := b + 1) (ε := η) (by linarith) hη
  have h3 := sat_of_real (𝓒 := 𝓒) (p := fun Z J => ∀ i : ℤ, ∀ ω : ℂ, ω.re ∈ Icc 0 (2 * π) → ω.im ∈ Icc (a / 4) (b + 1) → ∀ z,
    ‖Z.chart i (sJ J) z - Z.chart i (sJ J) (Z.par i (sJ J) ω)‖ ≤ d → ∃ ω', Z.par i (sJ J) ω' = z ∧ ‖ω' - ω‖ ≤ η) (real_cutoff H)
  obtain ⟨N, K, Hall⟩ := eventually_sat.1 (h1.and (h2.and (h3.and (sat_s.and (sat_J 1)))))
  refine ⟨N, K, fun X hX hk j => ?_⟩
  have Hall := Hall X hX hk
  simp only at Hall
  set P : Set (ℝ × ℝ) := Ici (K * X.U) ×ˢ Icc a b
  have hex : ∀ q : ℝ × ℝ, ∃ i, q ∈ P → X.AtMid q.1 q.2 η j i := fun q => by
    by_cases hq : q ∈ P
    · obtain ⟨i, h4, ω, h5, h6⟩ := (Hall q.1 hq.1).1 q.2 hq.2 j
      exact ⟨i, fun _ => ⟨h4, ω, h5, h6⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose e he using hex
  -- the edge is locally constant
  have hloc : ∀ q ∈ P, ∀ᶠ q' in 𝓝[P] q, (X.Z.n : ℤ) ∣ e q' - e q := by
    intro q hq
    have hJ0 : 0 < q.1 := by linarith [(Hall q.1 hq.1).2.2.2.2]
    have hs := (Hall q.1 hq.1).2.2.2.1
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ = e q := ⟨_, rfl⟩
    have hq0 := he q hq
    rw [← hi₀] at hq0 ⊢
    obtain ⟨h4, ω, h5, h6⟩ := hq0
    have hre : ω.re ∈ Icc 0 (2 * π) := by
      have := abs_le.1 ((abs_re_le_norm _).trans h5)
      have e : (ω - (π + q.2 * I)).re = ω.re - π := by simp
      rw [e] at this; constructor <;> linarith
    have him : ω.im ∈ Icc (a / 4) (b + 1) := by
      have := abs_le.1 ((abs_im_le_norm _).trans h5)
      have e : (ω - (π + q.2 * I)).im = ω.im - q.2 := by simp
      rw [e] at this; have := hq.2.1; have := hq.2.2; constructor <;> linarith
    have hsc : ContinuousAt (fun q : ℝ × ℝ => sJ q.1) q := ContinuousAt.comp_of_eq (sJ_cont hJ0) continuousAt_fst rfl
    have hw : ContinuousAt (fun q : ℝ × ℝ => X.Z.w i₀ (sJ q.1)) q :=
      ContinuousAt.comp_of_eq (X.Z.w_diff i₀ _ hs).continuousAt hsc rfl
    have hδ : ContinuousAt (fun q : ℝ × ℝ => X.Z.δ i₀ (sJ q.1)) q :=
      ContinuousAt.comp_of_eq (δ_diff hs i₀).continuousAt hsc rfl
    have hpar : ContinuousAt (fun q : ℝ × ℝ => X.Z.par i₀ (sJ q.1) ω) q := ContinuousAt.comp_of_eq (par_cont_s hs i₀ ω) hsc rfl
    have hφ : ContinuousAt (fun q : ℝ × ℝ => X.Z.chart i₀ (sJ q.1) (X.p q.1 q.2 j) -
        X.Z.chart i₀ (sJ q.1) (X.Z.par i₀ (sJ q.1) ω)) q := by
      unfold chart
      exact (((X.p_cont j hJ0).sub hw).div hδ (δ_ne hs i₀)).sub ((hpar.sub hw).div hδ (δ_ne hs i₀))
    have h7 : ∀ᶠ q' in 𝓝 q, ‖X.Z.chart i₀ (sJ q'.1) (X.p q'.1 q'.2 j) - X.Z.chart i₀ (sJ q'.1) (X.Z.par i₀ (sJ q'.1) ω)‖ < d :=
      hφ.norm.eventually_lt continuousAt_const (by rw [h6, sub_self, norm_zero]; exact hd)
    have h8 : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, |q'.2 - q.2| < η := by
      have : ContinuousAt (fun q' : ℝ × ℝ => |q'.2 - q.2|) q := by fun_prop
      exact this.eventually_lt continuousAt_const (by simpa using hη)
    filter_upwards [nhdsWithin_le_nhds h7, nhdsWithin_le_nhds h8, self_mem_nhdsWithin] with q' h7 h8 hq'
    obtain ⟨-, G, hpn, -⟩ := Hall q'.1 hq'.1
    obtain ⟨ω', h9, h10⟩ := hpn i₀ ω hre him _ h7.le
    have h11 : X.AtMid q'.1 q'.2 (3 * η) j i₀ := by
      refine ⟨h4, ω', ?_, h9.symm⟩
      have e1 : ω' - (π + q'.2 * I) = (ω' - ω) + (ω - (π + q.2 * I)) + ((q.2 - q'.2 : ℝ) : ℂ) * I := by push_cast; ring
      rw [e1]
      refine (norm_add₃_le).trans ?_
      have : ‖((q.2 - q'.2 : ℝ) : ℂ) * I‖ ≤ η := by
        rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_sub_comm]; exact h8.le
      linarith
    exact h11.unique G (by linarith) (by linarith [hq'.2.1]) (by linarith [hq'.2.2]) ((he q' hq').mono (by linarith))
  have hPc : IsPreconnected P := isPreconnected_Ici.prod isPreconnected_Icc
  have hgc : ContinuousOn (fun q => e q % (X.Z.n : ℤ)) P := fun q hq => by
    refine (tendsto_const_nhds (x := e q % (X.Z.n : ℤ))).congr' ?_
    filter_upwards [hloc q hq] with q' h
    exact Int.modEq_iff_dvd.2 h
  have hq₀ : ((K * X.U, a) : ℝ × ℝ) ∈ P := ⟨mem_Ici.2 le_rfl, le_rfl, hab⟩
  refine ⟨e (K * X.U, a), fun J hJ t ht => ?_⟩
  have hq : ((J, t) : ℝ × ℝ) ∈ P := ⟨hJ, ht⟩
  have h4 := hPc.constant hgc hq₀ hq
  have h5 : (X.Z.n : ℤ) ∣ e (K * X.U, a) - e (J, t) := Int.modEq_iff_dvd.1 (h4.symm)
  exact ((he _ hq).mono (by linarith)).congr h5 (by simp)

/-- **Proposition 17.9(d)**, the images of a ray: `f^l`, `0 ≤ l ≤ n`, takes a ray with the edge `(w_i, w_{i+h})` to a ray with the edge
`(w_{i+l}, w_{i+l+h})`. -/
lemma rotate (hC : 0 < C) (hS : Schottky) (𝓒 : Set (Sat C Λ)) {ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ x in satLim 𝓒, ∀ t ∈ Icc a b, ∀ ε₀, ε₀ ≤ 1 → ε₀ ≤ a / 2 → ∀ j i, ∀ l ≤ x.1.Z.n, x.1.AtMid x.2 t ε₀ j i →
      x.1.AtMid x.2 (t - l / (x.1.Z.n * x.2)) (ε₀ + 2 * ε) (j + l) (i + l) := by
  have hpi := Real.pi_gt_three
  obtain ⟨d, hd, H⟩ := par_near (C := C) (Λ := Λ) hC hS (a := a / 2) (b := b + a) (ε := ε) (by linarith) hε
  obtain ⟨B, hB, HB⟩ := X₀_bound (a := a / 2) (b := b + a) (B := 2 * π) (by linarith) (by positivity)
  set e := min 1 (d / 3)
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : 3 * e ≤ d := by linarith [min_le_right 1 (d / 3)]
  have hcut := (H.and (par_close (C := C) (Λ := Λ) hC hS (a := a / 2) (b := b + a) (by linarith) he 1)).and
    (prop_15_5_a (C := C) (Λ := Λ) hC hS (A := B + 1) (ε := e) (by linarith) he)
  obtain ⟨N, J₀, h1, Hc⟩ := real_cutoff hcut
  have hcut' := sat_of_real (𝓒 := 𝓒) (p := fun Z J => N ≤ Z.k ∧ J₀ ≤ J) ⟨N, J₀, h1, fun Z hk J hJ => ⟨hk, hJ⟩⟩
  filter_upwards [hcut', sat_s, sat_J 1, sat_J (1 / ε)] with x hx hs hJ1 hJε t ht ε₀ hε₀ hε₀a j i l hl hnear
  obtain ⟨X, J⟩ := x
  simp only at hx hs hJ1 hJε hl hnear ⊢
  have hJ0 : 0 < J := by linarith
  have hn : (0 : ℝ) < X.Z.n := by exact_mod_cast X.Z.n_pos
  obtain ⟨hsame, ω, h2, h3⟩ := hnear
  have hre : ω.re ∈ Icc 0 (2 * π) := by
    have := abs_le.1 ((abs_re_le_norm _).trans h2)
    have e : (ω - (π + t * I)).re = ω.re - π := by simp
    rw [e] at this; constructor <;> linarith
  have him : ω.im ∈ Icc (a / 2) (b + a) := by
    have := abs_le.1 ((abs_im_le_norm _).trans h2)
    have e : (ω - (π + t * I)).im = ω.im - t := by simp
    rw [e] at this; have := ht.1; have := ht.2; constructor <;> linarith
  have hre' : |ω.re| ≤ 2 * π * (1 : ℕ) := by rw [abs_of_nonneg hre.1]; simpa using hre.2
  obtain ⟨⟨-, c1⟩, r1⟩ := Hc X.Z hx.1 J hx.2 i
  obtain ⟨⟨n2, c2⟩, -⟩ := Hc X.Z hx.1 J hx.2 (i + l)
  have c1 := c1.1 ω hre' him
  have c2 := c2.1 ω hre' him
  simp only at c1 c2 n2 r1
  set y := X.Z.chart i (sJ J) (X.Z.par i (sJ J) ω)
  have hy : ‖y‖ ≤ B + 1 := by
    have := norm_add_le (y - X₀ ω) (X₀ ω)
    rw [sub_add_cancel] at this
    linarith [HB ω him.1 him.2 (by simpa using hre')]
  have r2 := (r1 l hl).2.2 y hy
  have e1 : X.Z.ret i l (sJ J) y = X.Z.chart (i + l) (sJ J) ((f (X.Z.c (sJ J)))^[l] (X.p J t j)) := by
    rw [ret, of_chart hs, h3]; rfl
  have hsJ := one_add_exp_sJ hJ0
  have e2 : (f (X.Z.c (sJ J)))^[l] (X.p J t j) = X.p J (t - l / (X.Z.n * J)) (j + l) := by
    have := X.R.iter j (X.Z.n * t * J) hs hsJ.2 l
    rw [hsJ.1] at this
    rw [Sat.p, this, Sat.p]; congr 1; field_simp
  rw [e1, e2] at r2
  obtain ⟨ω', h4, h5⟩ := n2 ω hre him (X.p J (t - l / (X.Z.n * J)) (j + l)) (by
    have t1 := norm_add₃_le (a := X.Z.chart (i + l) (sJ J) (X.p J (t - l / (X.Z.n * J)) (j + l)) - y) (b := y - X₀ ω)
      (c := X₀ ω - X.Z.chart (i + l) (sJ J) (X.Z.par (i + l) (sJ J) ω))
    rw [sub_add_sub_cancel, sub_add_sub_cancel, norm_sub_rev (X₀ ω)] at t1
    linarith)
  refine ⟨?_, ω', ?_, h4.symm⟩
  · obtain ⟨m, hm⟩ := hsame
    exact ⟨m, by rw [show i + l - (j + l + m * X.Z.h) = i - (j + m * X.Z.h) by ring]; exact hm⟩
  · have e3 : ω' - (π + (t - l / (X.Z.n * J) : ℝ) * I) = (ω' - ω) + (ω - (π + t * I)) + ((l / (X.Z.n * J) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [e3]
    refine (norm_add₃_le).trans ?_
    have : ‖((l / (X.Z.n * J) : ℝ) : ℂ) * I‖ ≤ ε := by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at hJε
      have h6 : (l : ℝ) ≤ X.Z.n := by exact_mod_cast hl
      nlinarith
    linarith

/-- the number of the edge of the ray `0`: the edge of the point at level about `1` for all large `J` -/
noncomputable def Sat.edge (X : Sat C Λ) : ℤ := by
  classical
  exact if h : ∃ i, ∀ᶠ J in atTop, X.AtMid J 1 (1 / 4) 0 i then h.choose else 0

/-- **Proposition 17.9 (levels)**, (a), (b) and (d). The edge of the portrait ray `j` is `(w_{e+j}, w_{e+j+h})`, with a number
`e = X.edge` that depends on the component only (it does not depend on `J`, on the interval, on `t = s/J`, or on `ε`). For `k ≥ N`,
`J ≥ K U` and `t` in the interval, the point `w_ρ(s)`, `s = tJ`, of the ray `j` has a level within `ε` of `t`, and it is within `ε` of the
middle at level `t` of the edge, in its chart; the edge is an edge at the vertex `α_j` of the ray. The map `j ↦ e + j` of `ℤ/n` is a
bijection, and `f^l` adds `l` on both sides; this is (d). `N` and `K` depend on the class `𝓒` (through the entry hypothesis), on the
interval and on `ε`, not on the component. -/
theorem prop_17_9 (hC : 0 < C) (hS : Schottky) {𝓒 : Set (Sat C Λ)} (hE : Entry 𝓒) {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (N : ℕ) (K : ℝ), ∀ X ∈ 𝓒, N ≤ X.Z.k → ∀ J, K * X.U ≤ J → ∀ t ∈ Icc a b, ∀ j : ℤ,
      X.Z.Same j (X.edge + j) ∧
      (∃ ω : ℂ, ‖ω - (π + t * I)‖ ≤ ε ∧ X.p J t j = X.Z.par (X.edge + j) (sJ J) ω) ∧
      ‖X.Z.chart (X.edge + j) (sJ J) (X.p J t j) - X.Z.chart (X.edge + j) (sJ J) (X.Z.par (X.edge + j) (sJ J) (π + t * I))‖ ≤ ε := by
  have hpi := Real.pi_gt_three
  -- an interval that contains `1`
  set a' := min a 1
  set b' := max b 1
  have ha' : 0 < a' := lt_min ha one_pos
  have ha1 : a' ≤ 1 := min_le_right _ _
  have hb1 : 1 ≤ b' := le_max_right _ _
  -- the constant of the chart distance
  set L := 1 / (1 - Real.exp (-(a' / 2))) + 1
  have hL : 0 < 1 - Real.exp (-(a' / 2)) := by
    have : Real.exp (-(a' / 2)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hL1 : 1 ≤ L := by simp only [L]; linarith [one_div_pos.2 hL]
  set η := min (ε / L) (a' / 16)
  have hη : 0 < η := by positivity
  have hη1 : L * η ≤ ε := by
    have := min_le_left (ε / L) (a' / 16); rw [le_div_iff₀ (by linarith)] at this; linarith
  have hη1' : η ≤ ε := by nlinarith
  have hη2 : 16 * η ≤ a' := by linarith [min_le_right (ε / L) (a' / 16)]
  obtain ⟨N₁, K₁, H1⟩ := edge_const hC hS hE (a := a' / 2) (b := b') (by linarith) hη
  obtain ⟨N₂, K₂, H2⟩ := eventually_sat.1 ((rotate hC hS 𝓒 (a := a') (b := b') ha' hη).and
    ((sat_of_real (𝓒 := 𝓒) (good_real (C := C) (Λ := Λ) hC hS (a := a' / 8) (c := a' / 4) (b := b' + 1) (by linarith) (by linarith)
      (by linarith))).and ((sat_J (2 / a')).and (sat_J 1))))
  have hcl := real_cutoff (par_close (C := C) (Λ := Λ) hC hS (a := a' / 2) (b := b' + 1) (ε := 1) (by linarith) one_pos 1)
  obtain ⟨N₃, K₃, H3⟩ := eventually_sat.1 (sat_of_real (𝓒 := 𝓒) (p := fun Z J => ∀ i : ℤ, _) hcl)
  refine ⟨max N₁ (max N₂ N₃), max K₁ (max K₂ K₃), fun X hX hk J hJ t ht j => ?_⟩
  simp only [max_le_iff] at hk
  have hU := X.one_le
  have hU0 : 0 ≤ X.U := by linarith
  have q1 : K₁ * X.U ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) hU0).trans hJ
  have q2 : K₂ * X.U ≤ J := (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hU0).trans hJ
  have q3 : K₃ * X.U ≤ J := (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hU0).trans hJ
  have H1 := H1 X hX hk.1
  obtain ⟨hrot, G, hJa, hJ1⟩ := H2 X hX hk.2.1 J q2
  simp only at hrot G hJa hJ1
  have hJ0 : 0 < J := by linarith
  have ht' : t ∈ Icc a' b' := ⟨(min_le_left _ _).trans ht.1, ht.2.trans (le_max_left _ _)⟩
  have hn : (0 : ℝ) < X.Z.n := by exact_mod_cast X.Z.n_pos
  -- the edge of the ray `0`
  obtain ⟨i₀, hi₀⟩ := H1 0
  have hedge : (X.Z.n : ℤ) ∣ X.edge - i₀ := by
    have hex : ∃ i, ∀ᶠ J in atTop, X.AtMid J 1 (1 / 4) 0 i := ⟨i₀, by
      filter_upwards [eventually_ge_atTop (K₁ * X.U)] with J' hJ'
      exact (hi₀ J' hJ' 1 ⟨by linarith, hb1⟩).mono (by linarith)⟩
    have h4 : X.edge = hex.choose := by unfold Sat.edge; exact dite_eq_left hex
    have h5 := hex.choose_spec
    rw [← h4] at h5
    obtain ⟨J', h6, h7, h8⟩ := (h5.and ((eventually_ge_atTop (K₁ * X.U)).and (eventually_ge_atTop (K₂ * X.U)))).exists
    have G' := (H2 X hX hk.2.1 J' h8).2.1
    simp only at G'
    exact ((hi₀ J' h7 1 ⟨by linarith, hb1⟩).mono (by linarith)).unique G' (by norm_num) (by linarith) (by linarith) h6
  -- the edge of the ray `j`
  obtain ⟨l, hl, hd⟩ := exists_phase X.Z j 0
  rw [zero_add] at hd
  obtain ⟨i₁, hi₁⟩ := H1 l
  have h4 := hrot 1 ⟨ha1, hb1⟩ η (by linarith) (by linarith) 0 i₀ l hl.le (hi₀ J q1 1 ⟨by linarith, hb1⟩)
  rw [zero_add] at h4
  have hlJ : (l : ℝ) / (X.Z.n * J) ≤ a' / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ ha'] at hJa
    have h6 : (l : ℝ) ≤ X.Z.n := by exact_mod_cast hl.le
    nlinarith
  have hlJ0 : 0 ≤ (l : ℝ) / (X.Z.n * J) := by positivity
  have h5 := hi₁ J q1 (1 - l / (X.Z.n * J)) ⟨by linarith, by linarith⟩
  have h6 := (h5.mono (by linarith)).unique G (by linarith) (by linarith) (by linarith) h4
  have h7 : (X.Z.n : ℤ) ∣ X.edge + j - i₁ := by
    rw [show X.edge + j - i₁ = (X.edge - i₀) + (j - l) + (i₀ + l - i₁) by ring]
    exact (hedge.add hd).add h6
  have h8 := (hi₁ J q1 t ⟨by linarith [ht'.1], ht'.2⟩).congr h7 hd
  obtain ⟨h9, ω, h10, h11⟩ := h8
  refine ⟨h9, ⟨ω, h10.trans hη1', h11⟩, ?_⟩
  -- the distance in the chart
  have hre := abs_le.1 ((abs_re_le_norm _).trans h10)
  have him := abs_le.1 ((abs_im_le_norm _).trans h10)
  have e1 : (ω - (π + t * I)).re = ω.re - π := by simp
  have e2 : (ω - (π + t * I)).im = ω.im - t := by simp
  rw [e1] at hre; rw [e2] at him
  have e3 : ((π : ℂ) + t * I).im = t := by simp
  have e4 : ((π : ℂ) + t * I).re = π := by simp
  have c1 := (H3 X hX hk.2.2 J q3 (X.edge + j)).2 ω (π + t * I) (by rw [abs_le]; push_cast; constructor <;> linarith)
    (by rw [e4, abs_le]; push_cast; constructor <;> linarith) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
    (by rw [e3]; exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)
  simp only at c1
  have c2 := X₀_lip (a := a' / 2) (by linarith) (ω := ω) (ω' := π + t * I) (by linarith [ht'.1]) (by rw [e3]; linarith [ht'.1])
  rw [h11]
  set u := X.Z.chart (X.edge + j) (sJ J) (X.Z.par (X.edge + j) (sJ J) ω)
  set v := X.Z.chart (X.edge + j) (sJ J) (X.Z.par (X.edge + j) (sJ J) (π + t * I))
  have c3 := norm_add_le ((u - X₀ ω) - (v - X₀ (π + t * I))) (X₀ ω - X₀ (π + t * I))
  rw [show (u - X₀ ω) - (v - X₀ (π + t * I)) + (X₀ ω - X₀ (π + t * I)) = u - v by ring] at c3
  calc _ ≤ _ := c3
    _ ≤ L * ‖ω - (π + t * I)‖ := by simp only [L]; linarith
    _ ≤ L * η := by gcongr
    _ ≤ ε := hη1

/-- the middles have real part `1/2` -/
lemma X₀_mid_re {t : ℝ} (ht : 0 < t) : (X₀ (π + t * I)).re = 1 / 2 := by
  have hpi := Real.pi_pos
  have h1 : 1 + exp (I * (π + t * I)) = ((1 - Real.exp (-t) : ℝ) : ℂ) := by
    rw [show I * (π + t * I) = π * I + (-t : ℝ) by push_cast; linear_combination (t : ℂ) * I_sq, exp_add, exp_pi_mul_I, ← ofReal_exp]
    push_cast; ring
  have h2 : 0 ≤ 1 - Real.exp (-t) := by
    have : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have h3 : X₀ (π + t * I) = ((1 / 2 : ℝ) : ℂ) + (((t + Real.log (1 - Real.exp (-t))) / (2 * π) : ℝ) : ℂ) * I := by
    rw [X₀, h1, ← ofReal_log h2]
    have : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    push_cast; field_simp; ring
  rw [h3, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

/-- **Proposition 17.9(c)**: the disks of radius `1/8` about the middles of different edges at levels in the interval, each in the chart of
its edge, are disjoint. (The levels may be different.) -/
theorem prop_17_9_c (hC : 0 < C) (hS : Schottky) {a b : ℝ} (ha : 0 < a) : ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k →
    ∀ J, J₀ ≤ J → ∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, ∀ i i' : ℤ, ¬ (Z.n : ℤ) ∣ i' - i →
      Disjoint {z | ‖Z.chart i (sJ J) z - Z.chart i (sJ J) (Z.par i (sJ J) (π + t * I))‖ ≤ 1 / 8}
        {z | ‖Z.chart i' (sJ J) z - Z.chart i' (sJ J) (Z.par i' (sJ J) (π + t' * I))‖ ≤ 1 / 8} := by
  have hpi := Real.pi_gt_three
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha (by positivity)
  set e := 1 / (16 * (K + 3))
  have he : 0 < e := by positivity
  have he1 : e * (K + 3) = 1 / 16 := by simp only [e]; field_simp
  have hev : ∀ᶠ x in lim C Λ, ∀ m ∈ Finset.Icc (-(⌈2 * (K + 3) + 1⌉₊ : ℤ)) ⌈2 * (K + 3) + 1⌉₊, ‖x.1.pos x.2.2 m x.2.1 - (m : ℂ)‖ < e ∧
      ‖x.1.δ (x.2.2 + m * x.1.h) x.2.1 / x.1.δ x.2.2 x.2.1 - 1‖ < e := by
    refine (Filter.eventually_all_finset _).2 fun m _ => ?_
    filter_upwards [Metric.tendsto_nhds.1 (pos_tendsto (C := C) (Λ := Λ) hC hS m) e he,
      Metric.tendsto_nhds.1 (ratio_int (C := C) (Λ := Λ) hC hS m) e he] with x h1 h2
    rw [dist_eq_norm_sub] at h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨N, J₀, h1, H⟩ := real_cutoff (((prop_15_6_c (C := C) (Λ := Λ) hC hS (A := K + 3) (by linarith)).and hev).and
    ((par_close (C := C) (Λ := Λ) hC hS (a := a) (b := b) ha he 1).and (lim_s Λ)))
  refine ⟨N, J₀, h1, fun Z hk J hJ t ht t' ht' i i' hii => ?_⟩
  rw [Set.disjoint_left]
  intro z hz hz'
  rw [mem_ofPred_eq] at hz hz'
  obtain ⟨⟨hc, hm⟩, hcl, hs⟩ := H Z hk J hJ i
  have hcl' := (H Z hk J hJ i').2.1.1
  simp only at hc hm hs hcl hcl'
  have hre : ∀ t : ℝ, ((π : ℂ) + t * I).re = π := fun t => by simp
  have him : ∀ t : ℝ, ((π : ℂ) + t * I).im = t := fun t => by simp
  have hr : ∀ t : ℝ, |((π : ℂ) + t * I).re| ≤ 2 * π * (1 : ℕ) := fun t => by
    rw [hre, abs_of_pos (by linarith)]; push_cast; linarith
  have b1 := hcl.1 (π + t * I) (hr t) (by rw [him]; exact ht)
  have b2 := hcl' (π + t' * I) (hr t') (by rw [him]; exact ht')
  have b3 : ‖X₀ (π + t * I)‖ ≤ K := HK _ (by rw [him]; exact ht.1) (by rw [him]; exact ht.2) (by simpa using hr t)
  have b4 : ‖X₀ (π + t' * I)‖ ≤ K := HK _ (by rw [him]; exact ht'.1) (by rw [him]; exact ht'.2) (by simpa using hr t')
  set x := Z.chart i (sJ J) z
  set x' := Z.chart i' (sJ J) z
  have d1 : ‖x - X₀ (π + t * I)‖ ≤ 1 / 8 + e := by
    have := norm_sub_le_norm_sub_add_norm_sub x (Z.chart i (sJ J) (Z.par i (sJ J) (π + t * I))) (X₀ (π + t * I)); linarith
  have d2 : ‖x' - X₀ (π + t' * I)‖ ≤ 1 / 8 + e := by
    have := norm_sub_le_norm_sub_add_norm_sub x' (Z.chart i' (sJ J) (Z.par i' (sJ J) (π + t' * I))) (X₀ (π + t' * I)); linarith
  have he2 : e ≤ 1 / 48 := by nlinarith
  have d3 : ‖x‖ < K + 3 := by have := norm_add_le (x - X₀ (π + t * I)) (X₀ (π + t * I)); rw [sub_add_cancel] at this; linarith
  have d4 : ‖x'‖ < K + 3 := by have := norm_add_le (x' - X₀ (π + t' * I)) (X₀ (π + t' * I)); rw [sub_add_cancel] at this; linarith
  have hδ : 0 < ‖Z.δ i (sJ J)‖ := norm_pos_iff.2 (δ_ne hs i)
  have hδ' : 0 < ‖Z.δ i' (sJ J)‖ := norm_pos_iff.2 (δ_ne hs i')
  have e1 := of_chart (Z := Z) hs i z
  have e2 := of_chart (Z := Z) hs i' z
  obtain ⟨m, hm1, hm2⟩ := hc i' (by
    have e3 : Z.w i' (sJ J) - Z.w i (sJ J) = Z.δ i (sJ J) * x - Z.δ i' (sJ J) * x' := by linear_combination e2 - e1
    rw [e3]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, mul_comm (K + 3), mul_comm (K + 3)]
    exact add_lt_add (mul_lt_mul_of_pos_left d3 hδ) (mul_lt_mul_of_pos_left d4 hδ'))
  have hm3 : m ∈ Finset.Icc (-(⌈2 * (K + 3) + 1⌉₊ : ℤ)) ⌈2 * (K + 3) + 1⌉₊ := by
    rw [Finset.mem_Icc, ← abs_le]
    have := hm1.trans (Nat.le_ceil _)
    exact_mod_cast this
  obtain ⟨p1, p2⟩ := hm m hm3
  rw [← δ_congr hm2] at p2
  rw [pos, ← w_congr hm2] at p1
  have h0 := δ_ne (Z := Z) hs i
  set q := (Z.w i' (sJ J) - Z.w i (sJ J)) / Z.δ i (sJ J)
  set ρ := Z.δ i' (sJ J) / Z.δ i (sJ J)
  have e3 : x = q + ρ * x' := by
    simp only [q, ρ]; field_simp; linear_combination e1 - e2
  have e4 : (m : ℂ) = (x - X₀ (π + t * I)) - (x' - X₀ (π + t' * I)) - (q - m) - (ρ - 1) * x' + (X₀ (π + t * I) - X₀ (π + t' * I)) := by
    rw [e3]; ring
  have e5 := congrArg re e4
  rw [add_re, sub_re (X₀ _), X₀_mid_re (ha.trans_le ht.1), X₀_mid_re (ha.trans_le ht'.1), sub_self, add_zero, intCast_re] at e5
  have e6 : ‖(ρ - 1) * x'‖ ≤ 1 / 16 := by
    rw [norm_mul, ← he1]; gcongr
  have e7 : |(m : ℝ)| < 1 := by
    rw [e5]
    refine (abs_re_le_norm _).trans_lt ?_
    have t1 := norm_sub_le ((x - X₀ (π + t * I)) - (x' - X₀ (π + t' * I)) - (q - m)) ((ρ - 1) * x')
    have t2 := norm_sub_le ((x - X₀ (π + t * I)) - (x' - X₀ (π + t' * I))) (q - m)
    have t3 := norm_sub_le (x - X₀ (π + t * I)) (x' - X₀ (π + t' * I))
    linarith
  have e8 : m = 0 := by
    have : |m| < 1 := by exact_mod_cast e7
    rw [abs_lt] at this; omega
  rw [e8] at hm2
  exact hii (by simpa using hm2)

end Cyc
end GeneralMultibrot.UnboundedNearRoot
