/- Adapted from Kaarel Kurik, mandelbrot-mlc, MLC/Chains.lean, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). Incremental port. -/
module
public import GeneralMultibrot.SatelliteChainsAnalytic
@[expose] public section
open Set Filter Topology Metric Complex MeasureTheory
open scoped Real
namespace GeneralMultibrot.SatelliteChains
open GeneralMultibrot.SatelliteChainArea

/-! ### Lemma 21.2 from the results of Section 18 -/

/-- `E`, Section 18.4 -/
def hornDom (F Ψ : ℂ → ℂ) (D₀ : Set ℂ) : Set ℂ := {y | ∃ j : ℕ, F^[j] (Ψ y) ∈ D₀}

open Classical in
/-- `G(y) = y + φ(F^j Ψ(y)) - j` for any `j` with `F^j Ψ(y) ∈ D₀`, Section 18.4 -/
noncomputable def hornG (F Ψ φ : ℂ → ℂ) (D₀ : Set ℂ) (y : ℂ) : ℂ :=
  if h : ∃ j : ℕ, F^[j] (Ψ y) ∈ D₀ then y + φ (F^[Nat.find h] (Ψ y)) - (Nat.find h : ℕ) else 0

/-- `Φ_j(x) = φ(F^j Ψ(x)) - j`, Section 20.1 -/
noncomputable def Phi (F Ψ φ : ℂ → ℂ) (j : ℕ) (x : ℂ) : ℂ := φ (F^[j] (Ψ x)) - j

/-- `V` is simply connected and `S ⊆ V` has diameter at most `r` in the hyperbolic metric of `V`. -/
def HypDiamLe (V S : Set ℂ) (r : ℝ) : Prop :=
  IsSimplyConnected V ∧ ∀ z ∈ S, ∀ w ∈ S, ∃ k L, HypSeg V k L z w ∧ L ≤ r

/-- The objects at the root `r_H` (Section 21.1) and the facts of Section 18 used in Section 21. `f` is the
quadratic polynomial at `r_H`, `F = f^n` the return, `φ` the incoming coordinate on the basin `D₀` of `0`, `Ψ` the
outgoing function, `Ω a r` the component of `φ⁻¹(D(a,r))` containing `u_a = F^a(0)`. All fields are NEW
([Jas26b], numbers below), except `f_diff` and `isOpen_D₀`, which are trivial.
PROVED where used (`RootActual.root_actual`); the labels give the origin. -/
structure Root (f : ℂ → ℂ) (n : ℕ) (Ψ φ : ℂ → ℂ) (D₀ : Set ℂ) (Ω : ℤ → ℝ → Set ℂ) (cΩ aΩ CΩ Y : ℝ) : Prop where
  f_diff : Differentiable ℂ f
  isOpen_D₀ : IsOpen D₀
  /-- `D₀` is an invariant basin -/
  maps : MapsTo f^[n] D₀ D₀
  /-- 18.2 -/
  zero_mem : (0:ℂ) ∈ D₀
  /-- 18.2 -/
  φ_diff : DifferentiableOn ℂ φ D₀
  /-- 18.2 -/
  φ_zero : φ 0 = 0
  /-- 18.2 -/
  φ_add : ∀ z ∈ D₀, φ (f^[n] z) = φ z + 1
  /-- 18.3: components of the open set `φ⁻¹(D(a,r))` in `D₀` -/
  Ω_open : ∀ (a : ℤ) (r : ℝ), aΩ ≤ a → 0 < r → r ≤ 2 * cΩ * a → IsOpen (Ω a r) ∧ Ω a r ⊆ D₀
  /-- 18.3(a) -/
  Ω_conf : ∀ (a : ℤ) (r : ℝ), aΩ ≤ a → 0 < r → r ≤ 2 * cΩ * a → InjOn φ (Ω a r) ∧ φ '' Ω a r = ball (a : ℂ) r
  /-- 18.3(c) -/
  Ω_mono : ∀ (a a' : ℤ) (r r' : ℝ), aΩ ≤ a → 0 < r → r ≤ 2 * cΩ * a → aΩ ≤ a' → 0 < r' → r' ≤ 2 * cΩ * a' →
    ball (a' : ℂ) r' ⊆ ball (a : ℂ) r → Ω a' r' ⊆ Ω a r
  /-- 18.4(b) -/
  Ψ_diff : Differentiable ℂ Ψ
  /-- 18.4(b) -/
  Ψ_semi : ∀ y, f^[n] (Ψ (y + 1)) = Ψ y
  /-- 18.6 -/
  branch : ∀ V : Set ℂ, IsOpen V → IsSimplyConnected V → Disjoint V (closure {z | ∃ m ≥ 1, z = f^[m] 0}) →
    ∀ y₀, Ψ y₀ ∈ V → deriv Ψ y₀ ≠ 0 ∧
      ∃ Λ : ℂ → ℂ, DifferentiableOn ℂ Λ V ∧ Λ (Ψ y₀) = y₀ ∧ ∀ z ∈ V, Ψ (Λ z) = z
  /-- 18.7, `1 ≤ Y` -/
  one_le : 1 ≤ Y
  /-- 18.7(a) -/
  upper : ∀ z : ℂ, Y < z.im → z ∉ hornDom f^[n] Ψ D₀
  /-- 18.7(b) -/
  lower : ∀ z : ℂ, z.im < -Y → z ∈ hornDom f^[n] Ψ D₀ ∧ ‖hornG f^[n] Ψ φ D₀ z‖ ≤ 1
  /-- 18.7(b) -/
  decay : ∃ C, ∀ z : ℂ, z.im < -Y → ‖hornG f^[n] Ψ φ D₀ z‖ ≤ C / |z.im|
  /-- 18.8, for the component `V` that contains `p`; its proof shows that `V` is simply connected -/
  pull : ∀ (a : ℤ) (m' L : ℕ), aΩ ≤ a → 1 ≤ m' → (m' : ℝ) + 1 / 2 ≤ 2 * cΩ * a →
    ∀ p ∈ (f^[n])^[L] ⁻¹' Ω a (m' + 1 / 2),
      HypDiamLe (connectedComponentIn ((f^[n])^[L] ⁻¹' Ω a (m' + 1 / 2)) p)
        (connectedComponentIn ((f^[n])^[L] ⁻¹' Ω a (m' + 1 / 2)) p ∩
          (f^[n])^[L] ⁻¹' {z ∈ Ω a (m' + 1 / 2) | ‖φ z - a‖ ≤ m'}) (CΩ * (m' + 1))
  /-- Proof of 21.2, from Section 18.1: the closure of the critical orbit `z_m`, `m ≥ 1`, consists of the `z_m` and
  of the parabolic cycle, which lies in the Julia set; and `z_m` is attracted to `D₀` only if `n ∣ m`. -/
  post : ∀ w ∈ closure {z | ∃ m ≥ 1, z = f^[m] 0}, ∀ L : ℕ, (f^[n])^[L] w ∈ D₀ → ∃ i ≥ 1, w = (f^[n])^[i] 0

/-- The assertion of Lemma 21.2 with the constants `A` and `j₀`: for every `j ≥ j₀` and every continuous path
`x` on `[s,t]` with `F^j Ψ(x) ∈ Ω_j(cΩ j)` and `|y| ≤ cΩ j/20`, `y = Φ_j(x)`, either `osc Re x ≤ R` or (21.1), and
`osc Re x ≤ X + 2R`, where `h₁ = 1 + sup |Im y|`, `X = osc Re y` and `R = A (h₁ + √(1 + X))`. -/
def InvLemma (f : ℂ → ℂ) (n : ℕ) (Ψ φ : ℂ → ℂ) (Ω : ℤ → ℝ → Set ℂ) (cΩ A : ℝ) (j₀ : ℕ) : Prop :=
  ∀ j : ℕ, j₀ ≤ j → ∀ (s t : ℝ) (x : ℝ → ℂ), s ≤ t → ContinuousOn x (Icc s t) →
    (∀ u ∈ Icc s t, (f^[n])^[j] (Ψ (x u)) ∈ Ω j (cΩ * j)) →
    (∀ u ∈ Icc s t, ‖Phi f^[n] Ψ φ j (x u)‖ ≤ cΩ * j / 20) →
    let y := fun u => Phi f^[n] Ψ φ j (x u)
    let h₁ := 1 + sSup ((fun u => |(y u).im|) '' Icc s t)
    let X := osc (fun u => (y u).re) s t
    let R := A * (h₁ + √(1 + X))
    Alt x y R s t ∧ osc (fun u => (x u).re) s t ≤ X + 2 * R

namespace Root
variable {f : ℂ → ℂ} {n : ℕ} {Ψ φ : ℂ → ℂ} {D₀ : Set ℂ} {Ω : ℤ → ℝ → Set ℂ} {cΩ aΩ CΩ Y : ℝ}

lemma F_diff (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (j : ℕ) : Differentiable ℂ (f^[n])^[j] :=
  (T.f_diff.iterate n).iterate j

lemma semi (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (m : ℕ) (y : ℂ) : (f^[n])^[m] (Ψ (y + m)) = Ψ y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', show y + ((m + 1 : ℕ) : ℂ) = (y + 1) + m by push_cast; ring,
      ih, T.Ψ_semi]

lemma φ_iter (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) (m : ℕ) {z : ℂ} (hz : z ∈ D₀) :
    (f^[n])^[m] z ∈ D₀ ∧ φ ((f^[n])^[m] z) = φ z + m := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨T.maps ih.1, by rw [T.φ_add _ ih.1, ih.2]; push_cast; ring⟩

lemma hornG_eq (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {y : ℂ} {j : ℕ} (h : (f^[n])^[j] (Ψ y) ∈ D₀) :
    hornG f^[n] Ψ φ D₀ y = y + Phi f^[n] Ψ φ j y := by
  classical
  have hex : ∃ j : ℕ, (f^[n])^[j] (Ψ y) ∈ D₀ := ⟨j, h⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.find_min' hex h)
  rw [hornG, dite_eq_left hex, Phi]
  have h1 := (T.φ_iter k (Nat.find_spec hex)).2
  rw [← Function.iterate_add_apply, add_comm k, ← hk] at h1
  rw [h1]
  have h2 : (j : ℂ) = Nat.find hex + k := by exact_mod_cast hk
  rw [h2]; ring

lemma horn (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) : Horn (hornDom f^[n] Ψ D₀) (hornG f^[n] Ψ φ D₀) Y where
  isOpen := by
    have : hornDom f^[n] Ψ D₀ = ⋃ j : ℕ, (fun y => (f^[n])^[j] (Ψ y)) ⁻¹' D₀ := by ext; simp [hornDom]
    rw [this]
    exact isOpen_iUnion fun j => T.isOpen_D₀.preimage ((T.F_diff j).continuous.comp T.Ψ_diff.continuous)
  add_one z := by
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, ?_⟩
      rw [← T.Ψ_semi z, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
      exact T.maps hj
    · rintro ⟨j, hj⟩
      refine ⟨j + 1, ?_⟩
      rw [Function.iterate_succ_apply, T.Ψ_semi]; exact hj
  periodic z := by
    rintro ⟨j, hj⟩
    have h1 : (f^[n])^[j + 1] (Ψ (z + 1)) = (f^[n])^[j] (Ψ z) := by
      rw [Function.iterate_succ_apply, T.Ψ_semi]
    rw [T.hornG_eq hj, T.hornG_eq (j := j + 1) (by rw [h1]; exact hj), Phi, Phi, h1]
    push_cast; ring
  diff := by
    rintro z ⟨j, hj⟩
    have hc : Continuous fun y => (f^[n])^[j] (Ψ y) := (T.F_diff j).continuous.comp T.Ψ_diff.continuous
    have hev : hornG f^[n] Ψ φ D₀ =ᶠ[𝓝 z] fun y => y + Phi f^[n] Ψ φ j y := by
      filter_upwards [hc.continuousAt.eventually (T.isOpen_D₀.mem_nhds hj)] with y hy using T.hornG_eq hy
    refine (DifferentiableAt.congr_of_eventuallyEq ?_ hev).differentiableWithinAt
    have h1 : DifferentiableAt ℂ φ ((f^[n])^[j] (Ψ z)) := T.φ_diff.differentiableAt (T.isOpen_D₀.mem_nhds hj)
    have h2 : DifferentiableAt ℂ (fun y => (f^[n])^[j] (Ψ y)) z := ((T.F_diff j) _).comp z (T.Ψ_diff z)
    exact differentiableAt_id.add ((h1.comp z h2).sub_const _)
  one_le := T.one_le
  upper := T.upper
  lower := T.lower
  decay := T.decay

lemma Phi_cont (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {j : ℕ} (hcj : 0 < cΩ * j) (hj : aΩ ≤ j) {s : Set ℝ}
    {x : ℝ → ℂ} (hx : ContinuousOn x s) (hgood : ∀ u ∈ s, (f^[n])^[j] (Ψ (x u)) ∈ Ω j (cΩ * j)) :
    ContinuousOn (fun u => Phi f^[n] Ψ φ j (x u)) s := by
  have h1 := (T.Ω_open j _ (by simpa using hj) hcj (by push_cast; linarith)).2
  refine ContinuousOn.sub ?_ continuousOn_const
  exact T.φ_diff.continuousOn.comp
    ((T.F_diff j).continuous.comp_continuousOn (T.Ψ_diff.continuous.comp_continuousOn hx))
    fun u hu => h1 (hgood u hu)

/-- The pullback argument in the proof of Lemma 21.2: the path `x` lies in a simply connected domain `D ⊆ E` with
(21.2), in which any two of its points have hyperbolic distance at most `CΩ (M + 1)`. -/
lemma exists_domain (T : Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y) {j : ℕ} {y₀ : ℤ} {M : ℕ}
    (hcj : 0 < cΩ * j) (hj : aΩ ≤ j) (ha : aΩ ≤ j + y₀) (hM : 1 ≤ M) (hMa : (M : ℝ) + 1 / 2 ≤ 2 * cΩ * (j + y₀))
    (hyM : |(y₀ : ℝ)| + M + 1 / 2 ≤ cΩ * j) {s t : ℝ} (hst : s ≤ t) {x : ℝ → ℂ} (hx : ContinuousOn x (Icc s t))
    (hgood : ∀ u ∈ Icc s t, (f^[n])^[j] (Ψ (x u)) ∈ Ω j (cΩ * j))
    (hy : ∀ u ∈ Icc s t, ‖Phi f^[n] Ψ φ j (x u) - y₀‖ ≤ M) {u u' : ℝ} (hu : u ∈ Icc s t) (hu' : u' ∈ Icc s t) :
    ∃ D ⊆ hornDom f^[n] Ψ D₀, (∀ z ∈ D, ‖hornG f^[n] Ψ φ D₀ z - z - ((y₀ : ℝ) : ℂ)‖ < (M : ℝ) + 1 / 2) ∧
      ∃ k L, HypSeg D k L (x u) (x u') ∧ L ≤ CΩ * (M + 1) := by
  set F := f^[n] with hF
  set r : ℝ := M + 1 / 2 with hr
  set a : ℤ := j + y₀ with hadef
  have har : (a : ℝ) = j + y₀ := by simp [hadef]
  have hr0 : 0 < r := by positivity
  have ha' : aΩ ≤ (a : ℝ) := by rw [har]; exact ha
  have hra : r ≤ 2 * cΩ * a := by rw [har]; exact hMa
  have hj' : aΩ ≤ ((j : ℤ) : ℝ) := by simpa using hj
  have hrj : cΩ * j ≤ 2 * cΩ * ((j : ℤ) : ℝ) := by push_cast; linarith
  obtain ⟨hΩo, hΩD⟩ := T.Ω_open a r ha' hr0 hra
  obtain ⟨-, hΩi⟩ := T.Ω_conf a r ha' hr0 hra
  have hsubΩ : Ω a r ⊆ Ω j (cΩ * j) := T.Ω_mono j a _ _ hj' hcj hrj ha' hr0 hra
    (ball_subset_ball' (by
      rw [dist_eq_norm]
      have : ((a : ℤ) : ℂ) - ((j : ℤ) : ℂ) = ((y₀ : ℝ) : ℂ) := by simp [hadef]
      rw [this, norm_real, Real.norm_eq_abs]; linarith))
  have hΩjD := (T.Ω_open j _ hj' hcj hrj).2
  have hφi := (T.Ω_conf j _ hj' hcj hrj).1
  -- the path in `K_a(M)`
  have hK : ∀ v ∈ Icc s t, F^[j] (Ψ (x v)) ∈ {z ∈ Ω a r | ‖φ z - a‖ ≤ M} := fun v hv => by
    have e : φ (F^[j] (Ψ (x v))) - a = Phi F Ψ φ j (x v) - y₀ := by
      rw [Phi, hadef]; push_cast; ring
    have h1 : ‖φ (F^[j] (Ψ (x v))) - a‖ ≤ M := by rw [e]; exact hy v hv
    obtain ⟨z, hz, hzφ⟩ : φ (F^[j] (Ψ (x v))) ∈ φ '' Ω a r := by
      rw [hΩi, mem_ball_iff_norm]; exact h1.trans_lt (by rw [hr]; linarith)
    rw [← hφi (hsubΩ hz) (hgood v hv) hzφ] at h1 ⊢
    exact ⟨hz, h1⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (|(y₀ : ℝ)| + M + 1)
  have hshift : ∀ z, F^[j + m₀] (Ψ (z + m₀)) = F^[j] (Ψ z) := fun z => by
    rw [Function.iterate_add_apply, T.semi]
  set P := F^[j + m₀] ⁻¹' Ω a r with hP
  have hPo : IsOpen P := hΩo.preimage (T.F_diff _).continuous
  have hsm : s ∈ Icc s t := left_mem_Icc.2 hst
  have hPmem : ∀ v ∈ Icc s t, Ψ (x v + m₀) ∈ P := fun v hv => by
    rw [hP, mem_preimage, hshift]; exact (hK v hv).1
  set V := connectedComponentIn P (Ψ (x s + m₀)) with hV
  have hVo : IsOpen V := hPo.connectedComponentIn
  have hVP : V ⊆ P := connectedComponentIn_subset _ _
  have hpc : ContinuousOn (fun v => Ψ (x v + m₀)) (Icc s t) :=
    T.Ψ_diff.continuous.comp_continuousOn (hx.add continuousOn_const)
  have hVmem : ∀ v ∈ Icc s t, Ψ (x v + m₀) ∈ V := fun v hv =>
    (isPreconnected_Icc.image _ hpc).subset_connectedComponentIn (mem_image_of_mem (fun v => Ψ (x v + m₀)) hsm)
      (by rintro _ ⟨w, hw, rfl⟩; exact hPmem w hw) (mem_image_of_mem (fun v => Ψ (x v + m₀)) hv)
  obtain ⟨hsc, hdiam⟩ := T.pull a M (j + m₀) ha' hM hra (Ψ (x s + m₀)) (hPmem s hsm)
  have hKmem : ∀ v ∈ Icc s t, Ψ (x v + m₀) ∈ V ∩ F^[j + m₀] ⁻¹' {z ∈ Ω a r | ‖φ z - a‖ ≤ M} := fun v hv =>
    ⟨hVmem v hv, by rw [mem_preimage, hshift]; exact hK v hv⟩
  obtain ⟨k, L, hkL, hL⟩ := hdiam _ (hKmem u hu) _ (hKmem u' hu')
  have hdisj : Disjoint V (closure {z | ∃ m ≥ 1, z = f^[m] 0}) := by
    refine disjoint_left.2 fun w hw hw' => ?_
    have hwΩ : F^[j + m₀] w ∈ Ω a r := hVP hw
    obtain ⟨i, hi, rfl⟩ := T.post w hw' (j + m₀) (hΩD hwΩ)
    rw [← Function.iterate_add_apply] at hwΩ
    have h1 := (T.φ_iter (j + m₀ + i) T.zero_mem).2
    have h2 : φ (F^[j + m₀ + i] 0) ∈ ball (a : ℂ) r := hΩi ▸ mem_image_of_mem φ hwΩ
    rw [h1, T.φ_zero, zero_add, mem_ball_iff_norm] at h2
    have h3 : (((j + m₀ + i : ℕ) : ℂ) - ((a : ℤ) : ℂ)) = ((m₀ + i - y₀ : ℝ) : ℂ) := by
      rw [hadef]; push_cast; ring
    rw [h3, norm_real, Real.norm_eq_abs] at h2
    have h4 := (le_abs_self _).trans_lt h2
    have h5 := le_abs_self (y₀ : ℝ)
    have h6 : (1:ℝ) ≤ i := by exact_mod_cast hi
    rw [hr] at h4
    linarith
  have hkV : k '' hstrip = V := hkL.image
  obtain ⟨-, Λ, hΛd, hΛ0, hΛ⟩ := T.branch V hVo hsc hdisj (x s + m₀) (hVmem s hsm)
  have hΛi : InjOn Λ V := fun z hz w hw h => by rw [← hΛ z hz, ← hΛ w hw, h]
  have hΛo : IsOpen (Λ '' V) := by
    rcases (hΛd.analyticOnNhd hVo).is_constant_or_isOpen isPreconnected_connectedComponentIn with ⟨w, hw⟩ | h
    · exfalso
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hVo _ (hVmem s hsm)
      have h1 : Ψ (x s + m₀) + (ε / 2 : ℝ) ∈ V := hb (by
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_real, Real.norm_of_nonneg (by positivity)]; linarith)
      have h2 := hΛi h1 (hVmem s hsm) ((hw _ h1).trans (hw _ (hVmem s hsm)).symm)
      have h3 : ((ε / 2 : ℝ) : ℂ) = 0 := by simpa using h2
      have : ε / 2 = 0 := by exact_mod_cast h3
      linarith
    · exact h V Subset.rfl hVo
  -- uniqueness of the lift
  have hlift : ∀ v ∈ Icc s t, Λ (Ψ (x v + m₀)) = x v + m₀ := by
    set S : Set ℝ := {v | v ∈ Icc s t ∧ Λ (Ψ (x v + m₀)) = x v + m₀}
    have hxc : ContinuousOn (fun v => x v + (m₀ : ℂ)) (Icc s t) := hx.add continuousOn_const
    have hS : IsClosed S := by
      have h1 : ContinuousOn (fun v => Λ (Ψ (x v + m₀)) - (x v + m₀)) (Icc s t) :=
        (hΛd.continuousOn.comp hpc hVmem).sub hxc
      have h2 := h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_singleton (x := (0:ℂ)))
      convert h2 using 1
      ext v; simp [S, sub_eq_zero]
    have hsub : Icc s t ⊆ S := by
      refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (by
        have h0 : S ∩ Icc s t = S := inter_eq_left.2 fun v hv => hv.1
        rwa [h0]) ⟨hsm, hΛ0⟩ ?_
      rintro v ⟨⟨hv, hve⟩, hv'⟩
      have h1 : ∀ᶠ w in 𝓝[Icc s t] v, x w + (m₀ : ℂ) ∈ Λ '' V :=
        (hxc v hv).eventually (hΛo.mem_nhds ⟨_, hVmem v hv, hve⟩)
      have h2 : ∀ᶠ w in 𝓝[>] v, w ∈ Icc s t := by
        filter_upwards [Ioo_mem_nhdsGT hv'.2] with w hw using ⟨hv'.1.trans hw.1.le, hw.2.le⟩
      have h3 : 𝓝[>] v ≤ 𝓝[Icc s t] v := le_inf inf_le_left (le_principal_iff.2 h2)
      filter_upwards [h3 h1, h2] with w ⟨q, hq, hqw⟩ hw
      refine ⟨hw, ?_⟩
      rw [← hqw, hΛ q hq]
    exact fun v hv => (hsub hv).2
  refine ⟨(fun z => z - (m₀ : ℂ)) '' (Λ '' V), ?_, ?_, fun w => Λ (k w) - m₀, L, ⟨?_, ?_, ?_, ?_, ?_, hkL.nonneg⟩, hL⟩
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨j, ?_⟩
    rw [← hshift, sub_add_cancel, hΛ v hv]; exact hΩD (hVP hv)
  · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have h1 : F^[j] (Ψ (Λ v - m₀)) = F^[j + m₀] v := by rw [← hshift, sub_add_cancel, hΛ v hv]
    have h2 : F^[j + m₀] v ∈ Ω a r := hVP hv
    rw [T.hornG_eq (j := j) (by rw [← hF, h1]; exact hΩD h2), Phi, ← hF, h1]
    have h3 : φ (F^[j + m₀] v) ∈ ball (a : ℂ) r := hΩi ▸ mem_image_of_mem φ h2
    rw [mem_ball_iff_norm] at h3
    refine lt_of_eq_of_lt ?_ h3
    congr 1
    rw [hadef]; push_cast; ring
  · exact (hΛd.comp hkL.diff fun w hw => hkV ▸ mem_image_of_mem k hw).sub_const _
  · intro w hw w' hw' h
    have h1 := sub_left_injective h
    exact hkL.inj hw hw' (hΛi (hkV ▸ mem_image_of_mem k hw) (hkV ▸ mem_image_of_mem k hw') h1)
  · rw [← hkV, image_image, image_image]
  · simp only [hkL.left, hlift u hu, add_sub_cancel_right]
  · simp only [hkL.right, hlift u' hu', add_sub_cancel_right]

set_option maxHeartbeats 1000000 in
/-- **Lemma 21.2**, with the topological step `Below` as a hypothesis (removed in `Julia.lemma_21_2`). The constants `A` and `j₀` depend only on the absolute constants `cΩ, aΩ, CΩ, Y`. Given: Section
18 (`Root`) and the topological step `Below` of Lemma 21.1. The assumption `cΩ ≤ 1/4` is made in the proof of 18.3. -/
theorem lemma_21_2 (cΩ aΩ CΩ Y : ℝ) (hc : 0 < cΩ) (hc' : cΩ ≤ 1 / 4) (hCΩ : 0 ≤ CΩ) :
    ∃ A : ℝ, ∃ j₀ : ℕ, 0 < A ∧ ∀ (f : ℂ → ℂ) (n : ℕ) (Ψ φ : ℂ → ℂ) (D₀ : Set ℂ) (Ω : ℤ → ℝ → Set ℂ),
      Root f n Ψ φ D₀ Ω cΩ aΩ CΩ Y → Below (hornDom f^[n] Ψ D₀) →
      InvLemma f n Ψ φ Ω cΩ A j₀ := by
  set K := (16 * |Y| * CΩ + 1) * (8 * |Y| / π) with hK
  have hK0 : 0 ≤ K := by positivity
  set C' := √K with hC'
  have hC'0 : 0 ≤ C' := Real.sqrt_nonneg _
  refine ⟨2 * C' + 8, ⌈max (2 * aΩ) (100 / cΩ)⌉₊, by positivity, ?_⟩
  intro f n Ψ φ D₀ Ω T bel j hj s t x hst hx hgood hyb y h₁ X R
  have hY := T.one_le
  have hYa : |Y| = Y := abs_of_nonneg (by linarith)
  have hj1 : max (2 * aΩ) (100 / cΩ) ≤ j := (Nat.le_ceil _).trans (by exact_mod_cast hj)
  have hja : 2 * aΩ ≤ j := (le_max_left _ _).trans hj1
  have hjc : 100 ≤ cΩ * j := by
    have := (le_max_right _ _).trans hj1
    rwa [div_le_iff₀ hc, mul_comm] at this
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hcj4 : cΩ * j ≤ j / 4 := by nlinarith
  have hjr : cΩ * j ≤ 2 * cΩ * ((j : ℤ) : ℝ) := by push_cast; linarith
  have hyc : ContinuousOn y (Icc s t) := by
    have h1 := (T.Ω_open j _ (by push_cast; linarith) (by linarith : 0 < cΩ * (j:ℝ)) hjr).2
    refine ContinuousOn.sub ?_ continuousOn_const
    exact T.φ_diff.continuousOn.comp
      ((T.F_diff j).continuous.comp_continuousOn (T.Ψ_diff.continuous.comp_continuousOn hx))
      fun u hu => h1 (hgood u hu)
  have hyr : ContinuousOn (fun u => (y u).re) (Icc s t) := continuous_re.comp_continuousOn hyc
  have hyi : ContinuousOn (fun u => |(y u).im|) (Icc s t) :=
    (continuous_abs.comp continuous_im).comp_continuousOn hyc
  have hxr : ContinuousOn (fun u => (x u).re) (Icc s t) := continuous_re.comp_continuousOn hx
  obtain ⟨q, hq, hq', hqm⟩ := exists_max hst hyi
  obtain ⟨p, hp, hp', hpm⟩ := exists_max hst hyr
  obtain ⟨l, hl, hl', hlm⟩ := exists_min hst hyr
  have hh₁ : h₁ = 1 + |(y q).im| := by simp only [h₁, hq']
  have hX : X = (y p).re - (y l).re := by simp only [X, osc, hp', hl']
  have hX0 : 0 ≤ X := by rw [hX]; linarith [hlm p hp]
  have hpb := (abs_re_le_norm _).trans (hyb p hp)
  have hlb := (abs_re_le_norm _).trans (hyb l hl)
  have hqb := (abs_im_le_norm _).trans (hyb q hq)
  have hpb' := abs_le.1 hpb
  have hlb' := abs_le.1 hlb
  have hh1 : 1 ≤ h₁ := by rw [hh₁]; linarith [abs_nonneg (y q).im]
  set mid := ((y p).re + (y l).re) / 2 with hmid
  set y₀ : ℤ := round mid with hy₀
  have hry := abs_le.1 (abs_sub_round mid)
  set M : ℕ := ⌈X / 2 + h₁ + 1⌉₊ with hM
  have hM1 : X / 2 + h₁ + 1 ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < X / 2 + h₁ + 1 + 1 := Nat.ceil_lt_add_one (by linarith)
  have hy0b : |(y₀ : ℝ)| ≤ cΩ * j / 20 + 1 / 2 := by
    rw [abs_le]; constructor <;> [skip; skip] <;> · simp only [← hy₀] at hry; linarith [hry.1, hry.2, hpb'.1, hpb'.2, hlb'.1, hlb'.2]
  have hXb : X ≤ cΩ * j / 10 := by rw [hX]; linarith [hpb'.2, hlb'.1]
  have hh1b : h₁ ≤ 1 + cΩ * j / 20 := by rw [hh₁]; linarith
  have hy0b' := abs_le.1 hy0b
  have hnorm : ∀ u ∈ Icc s t, ‖y u - y₀‖ ≤ M := fun u hu => by
    have h1 : |(y u - y₀).re| ≤ X / 2 + 1 / 2 := by
      have h2 := hpm u hu; have h3 := hlm u hu
      simp only [sub_re, intCast_re]
      simp only [← hy₀] at hry
      rw [abs_le, hX]; constructor <;> linarith [hry.1, hry.2]
    have h2 : |(y u - y₀).im| ≤ h₁ - 1 := by
      simp only [sub_im, intCast_im, sub_zero]; rw [hh₁]; linarith [hqm u hu]
    linarith [norm_le_abs_re_add_abs_im (y u - y₀)]
  -- the geometric part
  have hgeo : ∀ u ∈ Icc s t, ∀ u' ∈ Icc s t, |(x u').re - (x u).re| ≤ C' * √(M + 1) ∨
      ∀ z ∈ ({x u, x u'} : Set ℂ), -(y₀ : ℝ) - (M + 4) - C' * √(M + 1) ≤ z.re ∧
        z.re ≤ -(y₀ : ℝ) + (M + 4) + C' * √(M + 1) := by
    intro u hu u' hu'
    have hM1' : 1 ≤ M := by
      have : (1:ℝ) ≤ M := by linarith
      exact_mod_cast this
    obtain ⟨D, hDE, hDG, k, L, hkL, hL⟩ := T.exists_domain (y₀ := y₀) (M := M) (by linarith) (by linarith)
      (by linarith [hy0b'.1]) hM1' (by nlinarith [hy0b'.1]) (by linarith) hst hx hgood hnorm hu hu'
    have hle : √((16 * Y * L + 1) * (8 * Y / π)) ≤ C' * √(M + 1) := by
      rw [hC', ← Real.sqrt_mul hK0]
      refine Real.sqrt_le_sqrt ?_
      rw [hK, hYa]
      have h1 : 16 * Y * L + 1 ≤ (16 * Y * CΩ + 1) * (M + 1) := by
        have : 16 * Y * L ≤ 16 * Y * (CΩ * (M + 1)) := by gcongr
        nlinarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
      calc _ ≤ ((16 * Y * CΩ + 1) * (M + 1)) * (8 * Y / π) := by gcongr
        _ = _ := by ring
    rcases T.horn.geodesic bel hkL hDE hDG with h | h
    · exact Or.inl (h.trans hle)
    · exact Or.inr fun z hz => ⟨le_trans (by linarith only [hle]) (h z hz).1, (h z hz).2.trans (by linarith only [hle])⟩
  have hsq : √((M : ℝ) + 1) ≤ √(1 + X) + h₁ + 2 := by
    have h0 := Real.sqrt_nonneg (1 + X)
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    have := Real.sq_sqrt (show 0 ≤ 1 + X by linarith)
    nlinarith
  have hsX : 1 ≤ √(1 + X) := by rw [Real.one_le_sqrt]; linarith
  have hR : C' * √(M + 1) + h₁ + 7 ≤ R := by
    have : C' * √((M : ℝ) + 1) ≤ C' * (2 * (h₁ + √(1 + X))) := by gcongr; linarith
    simp only [R]
    nlinarith
  have hAlt : Alt x y R s t := by
    obtain ⟨u, hu, hue, hum⟩ := exists_min hst hxr
    obtain ⟨u', hu', hue', hum'⟩ := exists_max hst hxr
    simp only [← hy₀] at hry
    rcases hgeo u hu u' hu' with h | h
    · left
      rw [osc, hue, hue']
      linarith [le_abs_self ((x u').re - (x u).re)]
    · right
      intro v hv
      have h1 := (h _ (Or.inl rfl)).1
      have h2 := (h _ (Or.inr rfl)).2
      have h3 := hum v hv
      have h4 := hum' v hv
      rw [hp', hl']
      constructor <;> linarith [hry.1, hry.2]
  refine ⟨hAlt, ?_⟩
  have hR0 : 0 ≤ R := by nlinarith [Real.sqrt_nonneg ((M:ℝ) + 1)]
  rcases hAlt with h | h
  · linarith
  · refine (osc_le_iff hst hxr).2 fun u hu v hv => ?_
    have h1 := (h u hu).2
    have h2 := (h v hv).1
    rw [hl'] at h1
    rw [hp'] at h2
    rw [hX]; linarith

end Root

/-! ### The topological step of Lemma 21.1 -/

/-- A continuous function on a preconnected set with values in `2πiℤ` is constant. -/
lemma log_const {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {g : X → ℂ}
    (hg : ContinuousOn g S) (h1 : ∀ x ∈ S, exp (g x) = 1) : ∀ x ∈ S, ∀ y ∈ S, g x = g y := by
  have hint : ∀ x ∈ S, ∃ n : ℤ, g x / (2 * π * I) = n := fun x hx => by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 (h1 x hx)
    exact ⟨n, by rw [hn, mul_div_assoc, div_self two_pi_I_ne_zero, mul_one]⟩
  choose! n hn using hint
  have hn' : ContinuousOn n S := by
    have : ContinuousOn (fun t => ((n t : ℤ) : ℂ)) S := (hg.div_const _).congr fun t ht => (hn t ht).symm
    exact (Complex.isClosedEmbedding_intCast.isInducing.continuousOn_iff).2 this
  intro x hx y hy
  have h2 : g x / (2 * π * I) = g y / (2 * π * I) := by rw [hn x hx, hn y hy, hS.constant hn' hx hy]
  rwa [div_left_inj₀ two_pi_I_ne_zero] at h2

lemma norm_log_le {u : ℂ} (hu : ‖u - 1‖ ≤ 1 / 8) : u ∈ slitPlane ∧ ‖log u‖ ≤ 3 / 16 := by
  constructor
  · refine Or.inl ?_
    have := (abs_le.1 ((abs_re_le_norm (u - 1)).trans hu)).1
    simp only [sub_re, one_re] at this; linarith
  · have := norm_log_one_add_half_le_self (z := u - 1) (hu.trans (by norm_num))
    rw [add_sub_cancel] at this
    linarith

/-- A logarithm of a function that is nearly constant is nearly constant. -/
lemma log_var {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {g u : X → ℂ} {c : ℂ}
    (hg : ContinuousOn g S) (hu : ContinuousOn u S) (hu1 : ∀ x ∈ S, ‖u x - 1‖ ≤ 1 / 8)
    (h : ∀ x ∈ S, exp (g x) = c * u x) : ∀ x ∈ S, ∀ y ∈ S, ‖g x - g y‖ ≤ 1 / 2 := by
  intro x hx y hy
  have hne : ∀ x ∈ S, u x ≠ 0 := fun x hx => slitPlane_ne_zero (norm_log_le (hu1 x hx)).1
  have h1 := log_const hS (g := fun z => (g z - log (u z)) - (g y - log (u y)))
    ((hg.sub (hu.clog fun z hz => (norm_log_le (hu1 z hz)).1)).sub continuousOn_const) (fun z hz => by
      have hc : c ≠ 0 := fun h0 => exp_ne_zero (g y) (by rw [h y hy, h0, zero_mul])
      rw [exp_sub, exp_sub, exp_sub, exp_log (hne z hz), exp_log (hne y hy), h z hz, h y hy,
        mul_div_cancel_right₀ _ (hne z hz), mul_div_cancel_right₀ _ (hne y hy), div_self hc]) x hx y hy
  simp only [sub_self] at h1
  have h2 : g x - g y = log (u x) - log (u y) := by linear_combination h1
  rw [h2]
  linarith [norm_sub_le (log (u x)) (log (u y)), (norm_log_le (hu1 x hx)).2, (norm_log_le (hu1 y hy)).2]

/-- `|(z - a)/(z - b) - 1| ≤ |a - b|/|z - b|` -/
lemma ratio_sub_one {z a b : ℂ} (h : z - b ≠ 0) : ‖(z - a) / (z - b) - 1‖ = ‖a - b‖ / ‖z - b‖ := by
  rw [div_sub_one h, norm_div, show z - a - (z - b) = -(a - b) by ring, norm_neg]

/-- If the complement of the compact set `K` is connected, then `(z-a)/(z-b)` has a continuous logarithm on `K`
for all `a, b ∉ K`. -/
lemma log_on_full {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected Kᶜ) {a b : ℂ} (ha : a ∈ Kᶜ) (hb : b ∈ Kᶜ) :
    ∃ L : ℂ → ℂ, ContinuousOn L K ∧ ∀ z ∈ K, exp (L z) = (z - a) / (z - b) := by
  have hne : ∀ {z w : ℂ}, z ∈ K → w ∈ Kᶜ → z - w ≠ 0 := fun hz hw h => hw (sub_eq_zero.1 h ▸ hz)
  refine hKc.induction₂ (fun a b => a ∈ Kᶜ → b ∈ Kᶜ → ∃ L : ℂ → ℂ, ContinuousOn L K ∧
    ∀ z ∈ K, exp (L z) = (z - a) / (z - b)) ?_ ?_ ?_ ha hb ha hb
  · intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl x hx
    have h1 : ball x (δ / 16) ∈ 𝓝 x := ball_mem_nhds _ (by positivity)
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1] with y hy _ hyK
    rw [mem_ball_iff_norm] at hy
    have h2 : ∀ z ∈ K, δ / 2 ≤ ‖z - y‖ := fun z hz => by
      by_contra h
      push Not at h
      refine hball (mem_ball_iff_norm.2 ?_) hz
      have := norm_add_le (z - y) (y - x)
      rw [sub_add_sub_cancel] at this
      linarith
    have h3 : ∀ z ∈ K, ‖(z - x) / (z - y) - 1‖ ≤ 1 / 8 := fun z hz => by
      rw [ratio_sub_one (hne hz hyK), div_le_iff₀ (by linarith [h2 z hz]), norm_sub_rev]
      linarith [h2 z hz]
    have hc : ContinuousOn (fun z => (z - x) / (z - y)) K :=
      ContinuousOn.div₀ (continuousOn_id.sub continuousOn_const) (continuousOn_id.sub continuousOn_const)
        fun z hz => hne hz hyK
    exact ⟨fun z => log ((z - x) / (z - y)), hc.clog fun z hz => (norm_log_le (h3 z hz)).1,
      fun z hz => exp_log (slitPlane_ne_zero (norm_log_le (h3 z hz)).1)⟩
  · intro x y z hx hy hz h1 h2 _ _
    obtain ⟨L1, c1, e1⟩ := h1 hx hy
    obtain ⟨L2, c2, e2⟩ := h2 hy hz
    refine ⟨fun w => L1 w + L2 w, c1.add c2, fun w hw => ?_⟩
    rw [exp_add, e1 w hw, e2 w hw]
    have := hne hw hy; have := hne hw hz
    field_simp
  · intro x y hx hy h1 _ _
    obtain ⟨L, c, e⟩ := h1 hx hy
    refine ⟨fun w => -L w, c.neg, fun w hw => by rw [exp_neg, e w hw, inv_div]⟩

/-! The line `Γ`: a continuous curve in the plane with `Γ(t+1) = Γ(t) + m`. -/

/-- `Γ` continuous with `Γ(t+1) = Γ(t) + m`, `m > 0`. -/
structure Line (Γ : ℝ → ℂ) (m : ℕ) : Prop where
  cont : Continuous Γ
  pos : 0 < m
  per : ∀ t, Γ (t + 1) = Γ t + m

/-- The points `a` and `b` lie on the same side of `Γ`: `(Γ-a)/(Γ-b)` has a continuous logarithm that tends to `0` at
both ends. -/
def Same (Γ : ℝ → ℂ) (a b : ℂ) : Prop := ∃ ℓ : ℝ → ℂ, Continuous ℓ ∧ (∀ t, exp (ℓ t) = (Γ t - a) / (Γ t - b)) ∧
  Tendsto ℓ atTop (𝓝 0) ∧ Tendsto ℓ atBot (𝓝 0)

namespace Line
variable {Γ : ℝ → ℂ} {m : ℕ}

lemma add_nat (h : Line Γ m) (t : ℝ) (s : ℕ) : Γ (t + s) = Γ t + m * s := by
  induction s with
  | zero => simp
  | succ s ih => push_cast; rw [← add_assoc, h.per, ih]; ring

lemma add_int (h : Line Γ m) (t : ℝ) (s : ℤ) : Γ (t + s) = Γ t + m * s := by
  obtain ⟨n, rfl | rfl⟩ := s.eq_nat_or_neg
  · exact_mod_cast h.add_nat t n
  · have := h.add_nat (t + ((-n : ℤ) : ℝ)) n
    push_cast at this ⊢
    rw [neg_add_cancel_right] at this
    rw [this]; ring

/-- `Γ(t) - m t` is bounded -/
lemma bound (h : Line Γ m) : ∃ M, 0 ≤ M ∧ ∀ t, ‖Γ t - m * t‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t : ℝ => Γ t - m * (t : ℂ)) (h.cont.sub (by fun_prop)).continuousOn
  refine ⟨M, (norm_nonneg _).trans (hM 0 (by simp)), fun t => ?_⟩
  have h1 := hM (Int.fract t) ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h2 := h.add_int (Int.fract t) ⌊t⌋
  rw [Int.fract_add_floor] at h2
  rw [h2]
  have h3 : (t : ℂ) = ((Int.fract t : ℝ) : ℂ) + ((⌊t⌋ : ℤ) : ℂ) := by
    have := Int.fract_add_floor t
    exact_mod_cast this.symm
  refine le_of_eq_of_le ?_ h1
  congr 1
  rw [h3]; ring

lemma tendsto_div (h : Line Γ m) (a : ℂ) : Tendsto (fun t : ℝ => (Γ t - a) / ((m * t : ℝ) : ℂ)) (cocompact ℝ) (𝓝 1) := by
  obtain ⟨M, hM0, hM⟩ := h.bound
  have hm : (0:ℝ) < m := by exact_mod_cast h.pos
  have h1 : Tendsto (fun t : ℝ => (M + ‖a‖) / (m * |t|)) (cocompact ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop hm (tendsto_norm_cocompact_atTop (E := ℝ)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h1
  have h2 : ∀ᶠ t : ℝ in cocompact ℝ, t ≠ 0 := by
    have : ({0}ᶜ : Set ℝ) ∈ cocompact ℝ := isCompact_singleton.compl_mem_cocompact
    exact this
  filter_upwards [h2] with t ht
  have h3 : ((m * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hm.ne' ht
  rw [div_sub_one h3, norm_div, norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hm]
  gcongr
  have h4 := norm_sub_le (Γ t - m * t) a
  push_cast
  rw [show Γ t - a - m * t = Γ t - m * t - a by ring]
  linarith [hM t]

lemma tendsto_ratio (h : Line Γ m) (a b : ℂ) : Tendsto (fun t => (Γ t - a) / (Γ t - b)) (cocompact ℝ) (𝓝 1) := by
  have h1 := (h.tendsto_div a).div (h.tendsto_div b) one_ne_zero
  rw [div_one] at h1
  have hm : (0:ℝ) < m := by exact_mod_cast h.pos
  refine h1.congr' ?_
  have h2 : ({0}ᶜ : Set ℝ) ∈ cocompact ℝ := isCompact_singleton.compl_mem_cocompact
  filter_upwards [h2] with t ht
  have h3 : ((m * t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero hm.ne' ht
  exact div_div_div_cancel_right₀ h3 _ _

lemma isClosed_range (h : Line Γ m) : IsClosed (range Γ) := by
  have hm : (0:ℝ) < m := by exact_mod_cast h.pos
  have h1 : Tendsto (fun t => ‖Γ t‖) (cocompact ℝ) atTop := by
    obtain ⟨M, hM0, hM⟩ := h.bound
    have h2 : Tendsto (fun t : ℝ => (m : ℝ) * |t| - M) (cocompact ℝ) atTop :=
      tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop hm (tendsto_norm_cocompact_atTop (E := ℝ)))
    refine tendsto_atTop_mono (fun t => ?_) h2
    have h3 := norm_sub_le (Γ t) (Γ t - m * t)
    rw [sub_sub_cancel, norm_mul, Complex.norm_natCast, norm_real, Real.norm_eq_abs] at h3
    linarith [hM t]
  have : Tendsto Γ (cocompact ℝ) (cocompact ℂ) := tendsto_norm_atTop_iff_cobounded.1 h1 |>.trans (by
    rw [Metric.cobounded_eq_cocompact])
  exact (isProperMap_iff_tendsto_cocompact.2 ⟨h.cont, this⟩).isClosedMap.isClosed_range

lemma same_of_preconnected (h : Line Γ m) {A : Set ℂ} (hA : IsPreconnected A) (hAΓ : A ⊆ (range Γ)ᶜ) {a b : ℂ}
    (ha : a ∈ A) (hb : b ∈ A) : Same Γ a b := by
  have hne : ∀ {t : ℝ} {w : ℂ}, w ∈ A → Γ t - w ≠ 0 := fun {t w} hw h0 =>
    hAΓ hw ⟨t, sub_eq_zero.1 h0⟩
  refine hA.induction₂ (fun a b => a ∈ A → b ∈ A → Same Γ a b) ?_ ?_ ?_ ha hb ha hb
  · intro x hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 h.isClosed_range.isOpen_compl x (hAΓ hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (show 0 < δ / 16 by positivity))] with y hy _ hyA
    rw [mem_ball_iff_norm] at hy
    have h2 : ∀ t, δ / 2 ≤ ‖Γ t - y‖ := fun t => by
      by_contra h
      push Not at h
      refine hball (mem_ball_iff_norm.2 ?_) (mem_range_self t)
      have := norm_add_le (Γ t - y) (y - x)
      rw [sub_add_sub_cancel] at this
      linarith
    have h3 : ∀ t, ‖(Γ t - x) / (Γ t - y) - 1‖ ≤ 1 / 8 := fun t => by
      rw [ratio_sub_one (hne hyA), div_le_iff₀ (by linarith [h2 t]), norm_sub_rev]
      linarith [h2 t]
    have hc : Continuous (fun t => (Γ t - x) / (Γ t - y)) :=
      (h.cont.sub continuous_const).div₀ (h.cont.sub continuous_const) fun t => hne hyA
    have hlim : Tendsto (fun t => log ((Γ t - x) / (Γ t - y))) (cocompact ℝ) (𝓝 0) := by
      have := (h.tendsto_ratio x y).clog one_mem_slitPlane
      rwa [log_one] at this
    exact ⟨fun t => log ((Γ t - x) / (Γ t - y)), hc.clog fun t => (norm_log_le (h3 t)).1,
      fun t => exp_log (slitPlane_ne_zero (norm_log_le (h3 t)).1), hlim.mono_left atTop_le_cocompact,
      hlim.mono_left atBot_le_cocompact⟩
  · intro x y z hx hy hz h1 h2 _ _
    obtain ⟨L1, c1, e1, t1, b1⟩ := h1 hx hy
    obtain ⟨L2, c2, e2, t2, b2⟩ := h2 hy hz
    refine ⟨fun w => L1 w + L2 w, c1.add c2, fun w => ?_, by simpa using t1.add t2, by simpa using b1.add b2⟩
    rw [exp_add, e1 w, e2 w]
    have := hne (t := w) hy; have := hne (t := w) hz
    field_simp
  · intro x y hx hy h1 _ _
    obtain ⟨L, c, e, t, b⟩ := h1 hx hy
    exact ⟨fun w => -L w, c.neg, fun w => by rw [exp_neg, e w, inv_div], by simpa using t.neg, by simpa using b.neg⟩

/-- A point below `Γ` and a point above `Γ` are not on the same side. -/
lemma not_same (h : Line Γ m) {a b : ℂ} (ha : ∀ t, a.im < (Γ t).im) (hb : ∀ t, (Γ t).im < b.im) : ¬ Same Γ a b := by
  rintro ⟨ℓ, hℓc, hℓ, htop, hbot⟩
  have hm : (0:ℝ) < m := by exact_mod_cast h.pos
  have h1 : ∀ t, -I * (Γ t - a) ∈ slitPlane := fun t => Or.inl (by
    simp only [mul_re, neg_re, neg_im, I_re, I_im, sub_im]; linarith [ha t])
  have h2 : ∀ t, I * (Γ t - b) ∈ slitPlane := fun t => Or.inl (by
    simp only [mul_re, I_re, I_im, sub_im]; linarith [hb t])
  set ℓ₀ : ℝ → ℂ := fun t => log (-I * (Γ t - a)) - log (I * (Γ t - b)) with hℓ₀
  have hc₀ : Continuous ℓ₀ := ((continuous_const.mul (h.cont.sub continuous_const)).clog h1).sub
    ((continuous_const.mul (h.cont.sub continuous_const)).clog h2)
  have hconst := log_const isPreconnected_univ (g := fun t => ℓ t - ℓ₀ t - π * I)
    ((hℓc.sub hc₀).sub continuous_const).continuousOn (fun t _ => by
      have h3 := slitPlane_ne_zero (h1 t); have h4 := slitPlane_ne_zero (h2 t)
      rw [exp_sub, exp_sub, exp_sub, exp_log h3, exp_log h4, hℓ, exp_pi_mul_I]
      have h5 : Γ t - a ≠ 0 := right_ne_zero_of_mul h3
      have h6 : Γ t - b ≠ 0 := right_ne_zero_of_mul h4
      field_simp)
  -- the limits of `ℓ₀`
  have hmul : ∀ {r : ℝ} {x : ℂ}, 0 < r → x ≠ 0 → log x = Real.log r + log (x / r) := fun {r x} hr hx => by
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [← log_ofReal_mul hr (div_ne_zero hx hr'), mul_div_cancel₀ _ hr']
  have hlim : ∀ (F : Filter ℝ) (σ : ℝ), F ≤ cocompact ℝ → (∀ᶠ t in F, 0 < σ * t) → (σ = 1 ∨ σ = -1) →
      Tendsto ℓ₀ F (𝓝 (log (-I * σ) - log (I * σ))) := by
    intro F σ hF hσt hσ
    have hσ2 : (σ : ℂ) * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσ0 : (σ : ℂ) ≠ 0 := left_ne_zero_of_mul_eq_one hσ2
    have h3 : ∀ (c w : ℂ), Tendsto (fun t : ℝ => c * (Γ t - w) / ((m * (σ * t) : ℝ) : ℂ)) F (𝓝 (c * σ)) := by
      intro c w
      have h4 := ((h.tendsto_div w).mono_left hF).const_mul (c * σ)
      rw [mul_one] at h4
      refine h4.congr fun t => ?_
      push_cast
      rcases eq_or_ne (t : ℂ) 0 with h0 | h0
      · simp [h0]
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      field_simp
      linear_combination (c * (Γ t - w)) * hσ2
    have hs1 : -I * (σ : ℂ) ∈ slitPlane := Or.inr (by rcases hσ with rfl | rfl <;> simp)
    have hs2 : I * (σ : ℂ) ∈ slitPlane := Or.inr (by rcases hσ with rfl | rfl <;> simp)
    refine (((h3 (-I) a).clog hs1).sub ((h3 I b).clog hs2)).congr' ?_
    filter_upwards [hσt] with t ht
    have hr : 0 < m * (σ * t) := mul_pos hm ht
    simp only [hℓ₀]
    rw [hmul hr (slitPlane_ne_zero (h1 t)), hmul hr (slitPlane_ne_zero (h2 t))]
    ring
  have htop₀ := hlim atTop 1 atTop_le_cocompact (by simpa only [one_mul] using eventually_gt_atTop (0:ℝ)) (Or.inl rfl)
  have hbot₀ := hlim atBot (-1) atBot_le_cocompact ((eventually_lt_atBot (0:ℝ)).mono fun t ht => by linarith) (Or.inr rfl)
  have e1 : log (-I * ((1:ℝ):ℂ)) - log (I * ((1:ℝ):ℂ)) = -(π * I) := by
    simp only [ofReal_one, mul_one, log_neg_I, log_I]; ring
  have e2 : log (-I * ((-1:ℝ):ℂ)) - log (I * ((-1:ℝ):ℂ)) = π * I := by
    have : -I * ((-1:ℝ):ℂ) = I := by push_cast; ring
    have h' : I * ((-1:ℝ):ℂ) = -I := by push_cast; ring
    rw [this, h', log_neg_I, log_I]; ring
  rw [e1] at htop₀
  rw [e2] at hbot₀
  have h5 : Tendsto (fun _ : ℝ => ℓ 0 - ℓ₀ 0 - π * I) atTop (𝓝 (0 - -(π * I) - π * I)) :=
    ((htop.sub htop₀).sub_const _).congr fun t => hconst t (mem_univ _) 0 (mem_univ _)
  have h6 : Tendsto (fun _ : ℝ => ℓ 0 - ℓ₀ 0 - π * I) atBot (𝓝 (0 - π * I - π * I)) :=
    ((hbot.sub hbot₀).sub_const _).congr fun t => hconst t (mem_univ _) 0 (mem_univ _)
  have h7 := tendsto_nhds_unique h5 tendsto_const_nhds
  have h8 := tendsto_nhds_unique h6 tendsto_const_nhds
  rw [← h8] at h7
  have h9 : (2 * π * I : ℂ) = 0 := by linear_combination h7
  exact two_pi_I_ne_zero h9

end Line

/-- Limit of a continuous logarithm of a function that tends to `1`. -/
lemma log_lim {F : Filter ℝ} {S : Set ℝ} (hSF : S ∈ F) (hS : IsPreconnected S) (hne : S.Nonempty) {g u : ℝ → ℂ}
    (hg : ContinuousOn g S) (hu : ContinuousOn u S) (hu1 : ∀ x ∈ S, ‖u x - 1‖ ≤ 1 / 8)
    (h : ∀ x ∈ S, exp (g x) = u x) (hlim : Tendsto u F (𝓝 1)) : ∃ k : ℤ, Tendsto g F (𝓝 (k * (2 * π * I))) := by
  obtain ⟨y, hy⟩ := hne
  have hne : ∀ x ∈ S, u x ≠ 0 := fun x hx => slitPlane_ne_zero (norm_log_le (hu1 x hx)).1
  have h0 : ∀ x ∈ S, exp (g x - log (u x)) = 1 := fun x hx => by
    rw [exp_sub, exp_log (hne x hx), h x hx, div_self (hne x hx)]
  have h1 := log_const hS (g := fun x => g x - log (u x))
    (hg.sub (hu.clog fun z hz => (norm_log_le (hu1 z hz)).1)) h0
  obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (h0 y hy)
  refine ⟨k, ?_⟩
  have h2 : Tendsto (fun x => log (u x) + k * (2 * π * I)) F (𝓝 (k * (2 * π * I))) := by
    have := (hlim.clog one_mem_slitPlane).add_const (k * (2 * π * I))
    rwa [log_one, zero_add] at this
  refine h2.congr' ?_
  filter_upwards [hSF] with x hx
  rw [← hk, ← h1 x hx y hy]; ring

lemma near_one_mul {u v : ℂ} {a b : ℝ} (hu : ‖u - 1‖ ≤ a) (hv : ‖v - 1‖ ≤ b) : ‖u * v - 1‖ ≤ a + b + a * b := by
  have : u * v - 1 = (u - 1) + (v - 1) + (u - 1) * (v - 1) := by ring
  rw [this]
  have h1 := norm_add_le ((u - 1) + (v - 1)) ((u - 1) * (v - 1))
  have h2 := norm_add_le (u - 1) (v - 1)
  rw [norm_mul] at h1
  have h3 : ‖u - 1‖ * ‖v - 1‖ ≤ a * b := mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu)
  linarith

/-- `(w - a)/(w - b)` is near `1` when `a, b` are near `α` and `w` is not. -/
lemma ratio_near {w a b α : ℂ} {δ : ℝ} (hδ : 0 < δ) (ha : ‖a - α‖ ≤ δ / 128) (hb : ‖b - α‖ ≤ δ / 128)
    (hw : δ ≤ ‖w - α‖) : w - a ≠ 0 ∧ w - b ≠ 0 ∧ ‖(w - a) / (w - b) - 1‖ ≤ 1 / 32 := by
  have h1 : δ / 2 ≤ ‖w - a‖ := by
    have := norm_add_le (w - a) (a - α); rw [sub_add_sub_cancel] at this; linarith
  have h2 : δ / 2 ≤ ‖w - b‖ := by
    have := norm_add_le (w - b) (b - α); rw [sub_add_sub_cancel] at this; linarith
  have h3 : w - b ≠ 0 := norm_pos_iff.1 (by linarith)
  refine ⟨norm_pos_iff.1 (by linarith), h3, ?_⟩
  rw [ratio_sub_one h3, div_le_iff₀ (by linarith)]
  have h4 := norm_sub_le (a - α) (b - α)
  rw [sub_sub_sub_cancel_right] at h4
  linarith

/-- A continuous logarithm of the divided difference `(Ψ(z) - Ψ(w))/(z - w)` on a convex open set on which `Ψ` is
injective with nonzero derivative. -/
lemma exists_log_ddiff {Ψ : ℂ → ℂ} (hΨ : Differentiable ℂ Ψ) {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUn : U.Nonempty) (hinj : InjOn Ψ U) (hd : ∀ z ∈ U, deriv Ψ z ≠ 0) :
    ∃ H : ℂ × ℂ → ℂ, ContinuousOn H (U ×ˢ U) ∧ ∀ z ∈ U, ∀ w ∈ U, exp (H (z, w)) * (z - w) = Ψ z - Ψ w := by
  set Δ : ℂ × ℂ → ℂ := fun p => ∫ s in (0:ℝ)..1, deriv Ψ (p.2 + s * (p.1 - p.2)) with hΔ
  have hdc : Continuous (deriv Ψ) := (hΨ.contDiff (n := 1)).continuous_deriv le_rfl
  have hΔc : Continuous Δ := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
    exact hdc.comp (by fun_prop)
  have hΔe : ∀ z w, Δ (z, w) * (z - w) = Ψ z - Ψ w := by
    intro z w
    have h1 : ∀ s ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s : ℝ => Ψ (w + s * (z - w))) (deriv Ψ (w + s * (z - w)) * (z - w)) s := by
      intro s _
      have h2 : HasDerivAt (fun s : ℝ => w + (s : ℂ) * (z - w)) (z - w) s := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (z - w)).const_add w
      exact (hΨ _).hasDerivAt.comp s h2
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
      (Continuous.intervalIntegrable ((hdc.comp (by fun_prop)).mul continuous_const) _ _)
    rw [intervalIntegral.integral_mul_const] at h3
    simpa using h3
  have hne : (0:ℂ) ∉ Δ '' (U ×ˢ U) := by
    rintro ⟨⟨z, w⟩, ⟨hz, hw⟩, h0⟩
    by_cases hzw : z = w
    · subst hzw
      apply hd z hz
      simpa [hΔ] using h0
    · have := hΔe z w
      rw [h0, zero_mul] at this
      exact hzw (hinj hz hw (sub_eq_zero.1 this.symm))
  have hsc : IsSimplyConnected (U ×ˢ U) := by
    have := (hUc.prod hUc).contractibleSpace (hUn.prod hUn)
    show SimplyConnectedSpace _
    infer_instance
  obtain ⟨H, hHc, hH⟩ := exists_continuousOn_eqOn_exp_comp hsc (hUo.prod hUo) hΔc.continuousOn hne
  exact ⟨H, hHc, fun z hz w hw => by rw [← hΔe z w]; congr 1; exact hH ⟨hz, hw⟩⟩

namespace Same
lemma symm {Γ : ℝ → ℂ} {a b : ℂ} (h : Same Γ a b) : Same Γ b a := by
  obtain ⟨L, c, e, t, b⟩ := h
  exact ⟨fun w => -L w, c.neg, fun w => by rw [exp_neg, e w, inv_div], by simpa using t.neg, by simpa using b.neg⟩

lemma trans {Γ : ℝ → ℂ} {a b c : ℂ} (hb : ∀ t, Γ t ≠ b) (h1 : Same Γ a b) (h2 : Same Γ b c) :
    Same Γ a c := by
  obtain ⟨L1, c1, e1, t1, b1⟩ := h1
  obtain ⟨L2, c2, e2, t2, b2⟩ := h2
  refine ⟨fun w => L1 w + L2 w, c1.add c2, fun w => ?_, by simpa using t1.add t2, by simpa using b1.add b2⟩
  rw [exp_add, e1 w, e2 w, div_mul_div_cancel₀ (sub_ne_zero.2 (hb w))]
end Same

end GeneralMultibrot.SatelliteChains
