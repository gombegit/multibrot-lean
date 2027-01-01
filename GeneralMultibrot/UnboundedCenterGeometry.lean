/-
Private GeneralMultibrot research development.
Adapted from Kaarel Kurik MLC/Center.lean, DiskCalc.lean, pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
Actual degree-d partial angular derivatives; quantitative center
gap and return estimate on the explicit physical based-disk model.
-/
module

public import GeneralMultibrot.UnboundedCenterPick
public import GeneralMultibrot.UnboundedCuspTransport
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
noncomputable section

/-! # The center of a satellite component, [Jas26b, Sections 6.1-6.5]

`Center C` lists what Sections 5 and 6.1-6.3 of the paper give about the based disks at the center `c_H`; `C` is an absolute
constant. From it we prove Lemma 6.3, (6.3), Lemmas 6.4, 6.7 and 6.8. -/

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace GeneralMultibrot.UnboundedCenterGeometry
open UnboundedCenterPick
open UnboundedCuspTheory (CuspDegree)
open Function
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Deg : CuspDegree]

lemma exists_root {k : ℕ} (hk : 2 ≤ k) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) {u w : ℂ} (h : ‖w‖ = ‖u‖) (hu : ‖u‖ ≤ 1) :
    ∃ m : ℕ, ‖w - ζ ^ m * u‖ ≤ 2 * π / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hpi := Real.pi_pos
  rcases eq_or_ne u 0 with rfl | hu0
  · have : w = 0 := by simpa using h
    exact ⟨0, by rw [this]; simp; positivity⟩
  set t := arg (w / u)
  have hw : w = exp (t * I) * u := by
    have h1 := norm_mul_exp_arg_mul_I (w / u)
    rw [norm_div, h, div_self (norm_ne_zero_iff.2 hu0), ofReal_one, one_mul] at h1
    rw [h1, div_mul_cancel₀ _ hu0]
  set n := round (t * k / (2 * π))
  have h1 := abs_sub_round (t * k / (2 * π))
  have hr : (exp (2 * π * I * n / k)) ^ k = 1 := by
    rw [← exp_nat_mul, show (k : ℂ) * (2 * π * I * n / k) = n * (2 * π * I) by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
      field_simp]
    exact exp_int_mul_two_pi_mul_I n
  have : NeZero k := ⟨by omega⟩
  obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one hr
  refine ⟨m, ?_⟩
  have e1 : exp (2 * π * I * n / k) = exp (((2 * π * n / k : ℝ) : ℂ) * I) := by congr 1; push_cast; ring
  rw [hm, hw, e1, ← sub_mul, norm_mul]
  have e2 : exp ((t : ℂ) * I) - exp (((2 * π * n / k : ℝ) : ℂ) * I) =
      exp (((2 * π * n / k : ℝ) : ℂ) * I) * (exp (I * ((t - 2 * π * n / k : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← exp_add, mul_one]; congr 2; push_cast; ring
  rw [e2, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have h2 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := t - 2 * π * n / k)
  have h3 : ‖t - 2 * π * n / k‖ ≤ 2 * π / k * (1 / 2) := by
    have : t - 2 * π * n / k = 2 * π / k * (t * k / (2 * π) - n) := by field_simp
    rw [this, norm_mul, Real.norm_of_nonneg (by positivity)]
    gcongr; exact h1
  calc ‖exp (I * ((t - 2 * π * n / k : ℝ) : ℂ)) - 1‖ * ‖u‖ ≤ 2 * π / k * (1 / 2) * 1 := by gcongr; exact h2.trans h3
    _ ≤ _ := by have : 0 < 2 * π / k := by positivity
                linarith

/-- the Cayley formula: the point of the disk with half-plane coordinate `z` at the end `η`, where the origin is `i y` -/
noncomputable def cay (η : ℂ) (y : ℝ) (z : ℂ) : ℂ := η * ((z - Complex.I * y) / (z + Complex.I * y))

/-- The based disks at the vertices, at the center. `I i m` is the inverse lift of order `m` from the based disk at the vertex
of the basin `D_i` to that at the vertex of `D_{i-m}`; `η i` is the end of the lifted arm of `D_i`, `y i` the cusp height of the
origin there. `n = k n₋`. -/
structure Data (C : ℝ) where
  k : ℕ
  nm : ℕ
  ν : ℤ
  /-- `ν ν' = 1` mod `k`, `h = ν' n₋` -/
  ν' : ℤ
  ζ : ℂ
  I : ℤ → ℕ → ℂ → ℂ
  η : ℤ → ℂ
  y : ℤ → ℝ
  e : ℤ → ℕ → ℝ
  t : ℤ → ℤ → ℝ
  x : ℤ → ℂ
  ℓ : ℤ → ℕ → ℝ
  two_le : 2 ≤ k
  nm_pos : 0 < nm
  /-- `ζ = ξ̄` -/
  prim : IsPrimitiveRoot ζ k
  inv : (k : ℤ) ∣ ν * ν' - 1
  I_per : ∀ i, I (i + nm) = I i
  η_per : ∀ i, η (i + (k * nm : ℕ)) = η i
  y_per : ∀ i, y (i + (k * nm : ℕ)) = y i
  diff : ∀ i m, DifferentiableOn ℂ (I i m) (ball 0 1)
  maps : ∀ i m, ∀ z : ℂ, ‖z‖ < 1 → ‖I i m z‖ < 1
  zero : ∀ i m, I i m 0 = 0
  /-- lifts compose, by uniqueness -/
  I_zero : ∀ i, ∀ z : ℂ, ‖z‖ < 1 → I i 0 z = z
  comp : ∀ (i : ℤ) (a b : ℕ), ∀ z : ℂ, ‖z‖ < 1 → I (i - a) b (I i a z) = I i (a + b) z
  /-- (6.1), from [Jas26b, Lemma 5.3(c)], NEW -/
  der : ∀ i, ‖deriv (I i nm) 0 - ζ‖ ≤ C / k ^ 2
  der_k : ∀ i, 1 / (C * k) ≤ 1 - ‖deriv (I i nm) 0‖ ^ k
  norm_η : ∀ i, ‖η i‖ = 1
  y_pos : ∀ i, 0 < y i
  /-- `I i m (s η_i) → η_{i-m}` with the angular derivative `e y_{i-m} / y_i`, `e ∈ {1, 2}` the local degree: expansion at the
  cusps, proof of Lemma 6.3 -/
  radial : ∀ i m, m ≤ k * nm → Radial (I i m) (η i) (η (i - m)) (e i m * y (i - m) / y i)
  one_le_e : ∀ i m, 1 ≤ e i m
  /-- degrees multiply, and the return has degree two -/
  e_mul : ∀ i m, m ≤ k * nm → e i m * e (i - m) (k * nm - m) = (Deg.d:ℝ)
  e_n : ∀ i, e i (k * nm) = (Deg.d:ℝ)
  /-- the ends at one vertex are `η (i + r h)`, in the positive cyclic order (Lemma 6.2) -/
  t_eq : ∀ i r : ℤ, η (i + r * (ν' * nm)) = exp (t i r * Complex.I)
  t_mono : ∀ i, StrictMono (t i)
  t_per : ∀ i r, t i (r + k) = t i r + 2 * π
  /-- disjoint horoballs, Lemma 6.1(c), NEW -/
  horo : ∀ i r : ℤ, 0 < r → r < k → y i * y (i + r * (ν' * nm)) ≤ C * ‖η i - η (i + r * (ν' * nm))‖ ^ 2
  norm_x : ∀ i, ‖x i‖ < 1
  /-- the parts of the lifted arm, whose lengths are at most `ℓ i j`; `I` takes each part to the next -/
  step : ∀ i j, UnboundedCenterPick.E ((I i (k * nm))^[j] (x i)) ≤ UnboundedCenterPick.E ((I i (k * nm))^[j + 1] (x i)) * Real.exp (ℓ i j)
  ℓ_nonneg : ∀ i j, 0 ≤ ℓ i j
  /-- (6.7), the area of `ℂ \\ W`, NEW -/
  area : ∀ J : ℕ, ∑ i ∈ Finset.range (k * nm), ∑ j ∈ Finset.range J, ℓ i j ^ 2 ≤ C * (k * nm : ℕ)
namespace Data
variable {C : ℝ} (D : Data C)

/-- the period -/
abbrev n : ℕ := D.k * D.nm

/-- the shift to the next arm at the same vertex -/
abbrev h : ℤ := D.ν' * D.nm

lemma k_pos : (0 : ℝ) < D.k := by have := D.two_le; exact_mod_cast (by omega : 0 < D.k)

lemma n_pos : 0 < D.n := Nat.mul_pos (by have := D.two_le; omega) D.nm_pos

lemma per_congr {α : Type*} {F : ℤ → α} {n : ℕ} (h : ∀ i, F (i + n) = F i) {i j : ℤ} (hij : (n : ℤ) ∣ j - i) : F j = F i := by
  obtain ⟨m, hm⟩ := hij
  have key : ∀ (m i : ℤ), F (i + m * n) = F i := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => intro i; rw [← ih i, ← h (i + m * n)]; ring_nf
    | pred m ih => intro i; rw [← ih i, ← h (i + (-(m : ℤ) - 1) * n)]; ring_nf
  rw [show j = i + m * n by rw [mul_comm]; omega, key]

lemma I_congr {i j : ℤ} (h : (D.nm : ℤ) ∣ j - i) : D.I j = D.I i := per_congr D.I_per h

lemma I_h (i r : ℤ) : D.I (i + r * (D.ν' * D.nm)) = D.I i := D.I_congr ⟨r * D.ν', by ring⟩

/-- the angular derivative -/
noncomputable def β (i : ℤ) (m : ℕ) : ℝ := D.e i m * D.y (i - m) / D.y i

lemma one_le_β (i : ℤ) {m : ℕ} (hm : m ≤ D.k * D.nm) : 1 ≤ D.β i m :=
  one_le_der (D.diff i m) (D.maps i m) (D.zero i m) (D.norm_η i) (D.radial i m hm)

lemma β_mul (i : ℤ) {m : ℕ} (hm : m ≤ D.k * D.nm) : D.β i m * D.β (i - m) (D.k * D.nm - m) = (Deg.d:ℝ) := by
  have h1 : D.y (i - m - (D.k * D.nm - m : ℕ)) = D.y i := by
    refine per_congr D.y_per ⟨-1, ?_⟩
    rw [Nat.cast_sub hm]; ring
  have h2 := D.e_mul i m hm
  have h3 := (D.y_pos i).ne'
  have h4 := (D.y_pos (i - m)).ne'
  rw [β, β, h1]
  field_simp
  linear_combination h2

/-- **Lemma 6.3**: angular derivatives lie in `[1, 2]` -/
lemma β_le (i : ℤ) {m : ℕ} (hm : m ≤ D.k * D.nm) : D.β i m ≤ (Deg.d:ℝ) := by
  have h1 := D.one_le_β (i - m) (m := D.k * D.nm - m) (Nat.sub_le _ _)
  have h2 := D.β_mul i hm
  have h3 := D.one_le_β i hm
  nlinarith

/-- **Lemma 6.3**, (6.2) with `β = 2` -/
lemma julia (i : ℤ) {m : ℕ} (hm : m ≤ D.k * D.nm) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖D.η (i - m) - D.I i m u‖ ^ 2 * (1 - ‖u‖ ^ 2) ≤ (Deg.d:ℝ) * ‖D.η i - u‖ ^ 2 * (1 - ‖D.I i m u‖ ^ 2) := by
  refine (UnboundedCenterPick.julia (D.diff i m) (D.maps i m) (D.norm_η i) (D.norm_η _) (D.radial i m hm) hu).trans ?_
  have := (pos (D.maps i m u hu)).le
  gcongr; exact D.β_le i hm

/-- **Lemma 6.3**: the heights differ at most by the factor two -/
lemma y_le (i j : ℤ) : D.y j ≤ (Deg.d:ℝ) * D.y i := by
  have h0 : (0 : ℤ) < (D.k * D.nm : ℕ) := by exact_mod_cast D.n_pos
  set m := ((i - j) % (D.k * D.nm : ℕ)).toNat with hm
  have hm' : (m : ℤ) = (i - j) % (D.k * D.nm : ℕ) := Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
  have hm1 : m ≤ D.k * D.nm := by have := Int.emod_lt_of_pos (i - j) h0; omega
  have h1 : D.y j = D.y (i - m) := by
    refine per_congr D.y_per ⟨-((i - j) / (D.k * D.nm : ℕ)), ?_⟩
    have := Int.emod_add_mul_ediv (i - j) (D.k * D.nm : ℕ)
    rw [hm']; linear_combination this
  have h2 := D.β_le i hm1
  rw [β, div_le_iff₀ (D.y_pos i)] at h2
  rw [h1]
  exact (le_mul_of_one_le_left (D.y_pos _).le (D.one_le_e i m)).trans h2

/-- chords between consecutive ends are comparable -/
lemma chord_le (i r s : ℤ) : ‖D.η (i + s * D.h) - D.η (i + (s + 1) * D.h)‖ ≤
    (Deg.d:ℝ) * ‖D.η (i + r * D.h) - D.η (i + (r + 1) * D.h)‖ := by
  have hk : (0 : ℤ) < D.k := by have := D.two_le; exact_mod_cast (by omega : 0 < D.k)
  set m := (((r - s) * D.ν') % D.k).toNat with hm
  have hm' : (m : ℤ) = ((r - s) * D.ν') % D.k := Int.toNat_of_nonneg (Int.emod_nonneg _ hk.ne')
  have hm1 : m ≤ D.k := by have := Int.emod_lt_of_pos ((r - s) * D.ν') hk; omega
  have hm2 : m * D.nm ≤ D.k * D.nm := Nat.mul_le_mul_right _ hm1
  have hdiv := Int.emod_add_mul_ediv ((r - s) * D.ν') D.k
  have key : ∀ a : ℤ, D.η (i + (r + a) * D.h - (m * D.nm : ℕ)) = D.η (i + (s + a) * D.h) := fun a => by
    refine per_congr D.η_per ⟨(r - s) * D.ν' / D.k, ?_⟩
    push_cast; rw [hm', h]; linear_combination -(D.nm : ℤ) * hdiv
  have r1 := D.radial (i + r * D.h) (m * D.nm) hm2
  have r2 := D.radial (i + (r + 1) * D.h) (m * D.nm) hm2
  rw [D.I_h] at r1 r2
  have k0 := key 0
  have k1 := key 1
  rw [add_zero, add_zero] at k0
  have h1 := two_ends (D.diff i (m * D.nm)) (D.maps i _) (D.norm_η _) (D.norm_η _) (D.norm_η _) (D.norm_η _) r1 r2
  rw [k0, k1] at h1
  have b1 := D.β_le (i + r * D.h) hm2
  have b2 := D.β_le (i + (r + 1) * D.h) hm2
  have b3 := D.one_le_β (i + r * D.h) hm2
  have b4 := D.one_le_β (i + (r + 1) * D.h) hm2
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  rw [mul_pow]
  have : D.β (i + r * D.h) (m * D.nm) * D.β (i + (r + 1) * D.h) (m * D.nm) ≤ (Deg.d:ℝ) ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

lemma exp_chord (a b : ℝ) : ‖exp (a * Complex.I) - exp (b * Complex.I)‖ = ‖exp (Complex.I * ((b - a : ℝ) : ℂ)) - 1‖ := by
  have : exp (a * Complex.I) - exp (b * Complex.I) = -(exp (a * Complex.I) * (exp (Complex.I * ((b - a : ℝ) : ℂ)) - 1)) := by
    rw [mul_sub, ← exp_add, mul_one, neg_sub]; congr 2; push_cast; ring
  rw [this, norm_neg, norm_mul, norm_exp_ofReal_mul_I, one_mul]

lemma chord_le_arc (a b : ℝ) : ‖exp (a * Complex.I) - exp (b * Complex.I)‖ ≤ |b - a| := by
  rw [exp_chord]; exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- the derivative of the powers of `I₋` -/
lemma deriv_pow (i : ℤ) (m : ℕ) : HasDerivAt (D.I i (m * D.nm)) (deriv (D.I i D.nm) 0 ^ m) 0 := by
  have hd : ∀ i m, HasDerivAt (D.I i m) (deriv (D.I i m) 0) 0 := fun i m =>
    ((D.diff i m).differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  induction m with
  | zero =>
    have h1 : D.I i (0 * D.nm) =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
      rw [zero_mul, D.I_zero i z (by simpa using hz), id]
    simpa using (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq h1
  | succ m ih =>
    have h1 : HasDerivAt (D.I (i - (m * D.nm : ℕ)) D.nm) (deriv (D.I i D.nm) 0) (D.I i (m * D.nm) 0) := by
      rw [D.zero, D.I_congr (i := i) (j := i - (m * D.nm : ℕ)) ⟨-m, by push_cast; ring⟩]; exact hd _ _
    refine ((h1.comp 0 ih).congr_deriv (by rw [pow_succ'])).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [Function.comp_apply, D.comp _ _ _ z (by simpa using hz), Nat.succ_mul]

lemma lam_le (i : ℤ) (m : ℕ) : ‖deriv (D.I i m) 0‖ ≤ 1 := by
  have := norm_deriv_le_div_of_mapsTo_ball (R₁ := 1) (R₂ := 1) (D.diff i m) (fun z hz => by
    rw [D.zero, mem_closedBall_zero_iff]; exact (D.maps i m z (by simpa using hz)).le) one_pos
  simpa using this

/-- the ends at a vertex are close to each point of the arc that contains no gap -/
lemma ends_near (i r s : ℤ) : ‖D.η (i + s * D.h) - D.η (i + (r + 1) * D.h)‖ ≤ 2 * π - (D.t i (r + 1) - D.t i r) := by
  have hk : (0 : ℤ) < D.k := by have := D.two_le; exact_mod_cast (by omega : 0 < D.k)
  set a := (s - (r + 1)) % D.k with ha
  have ha0 := Int.emod_nonneg (s - (r + 1)) hk.ne'
  have ha1 := Int.emod_lt_of_pos (s - (r + 1)) hk
  have hdiv := Int.emod_add_mul_ediv (s - (r + 1)) D.k
  have h1 : D.η (i + s * D.h) = D.η (i + (r + 1 + a) * D.h) :=
    per_congr D.η_per ⟨(s - (r + 1)) / D.k * D.ν', by push_cast; rw [h, ha]; linear_combination -(D.ν' * D.nm) * hdiv⟩
  rw [h1, D.t_eq, D.t_eq]
  refine (chord_le_arc _ _).trans ?_
  have h2 : D.t i (r + 1) ≤ D.t i (r + 1 + a) := (D.t_mono i).monotone (by omega)
  have h3 : D.t i (r + 1 + a) ≤ D.t i (r + D.k) := (D.t_mono i).monotone (by omega)
  rw [D.t_per] at h3
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

/-- the ends of the lifts of order `m n₋` are ends at the same vertex -/
lemma end_shift (i r : ℤ) (m : ℕ) : D.η (i + r * D.h - (m * D.nm : ℕ)) = D.η (i + (r - m * D.ν) * D.h) := by
  obtain ⟨q, hq⟩ := D.inv
  exact per_congr D.η_per ⟨m * q, by push_cast; rw [h]; linear_combination (m * D.nm : ℤ) * hq⟩

set_option maxHeartbeats 350000 in
/-- not all ends are close to one point, if `k` is large -/
lemma far (hC : 1 ≤ C) (hk : 1024 * (Deg.d:ℝ)^2 * (C + 7) + 100*(Deg.d:ℝ) ≤ D.k)
    (i r : ℤ) (hgap : 2 * π - (D.t i (r + 1) - D.t i r) ≤ 10*(Deg.d:ℝ) / D.k) : False := by
  have hk0 := D.k_pos
  have hpi := Real.pi_lt_d2
  set v := D.η (i + (r + 1) * D.h) with hv
  have hv1 : ‖v‖ = 1 := D.norm_η _
  obtain ⟨m₁, hm₁⟩ := exists_root D.two_le D.prim (u := 1) (w := -1) (by simp) (by simp)
  set m := m₁ % D.k with hm
  have hkp : 0 < D.k := by have := D.two_le; omega
  have hmk : m < D.k := Nat.mod_lt _ hkp
  have hζm : D.ζ ^ m₁ = D.ζ ^ m := by
    conv_lhs => rw [← Nat.mod_add_div m₁ D.k, pow_add, pow_mul, D.prim.pow_eq_one, one_pow, mul_one]
  rw [hζm, mul_one] at hm₁
  have hmn : m * D.nm ≤ D.k * D.nm := Nat.mul_le_mul_right _ hmk.le
  set J := D.I i (m * D.nm) with hJ
  set lam := deriv (D.I i D.nm) 0 with hlam
  have hlam1 : ‖lam‖ ≤ 1 := D.lam_le i _
  have hζ1 : ‖D.ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one D.prim.pow_eq_one (by omega)
  have hpow : ∀ j : ℕ, ‖lam ^ j - D.ζ ^ j‖ ≤ j * (C / D.k ^ 2) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have e1 : lam ^ (j + 1) - D.ζ ^ (j + 1) = lam ^ j * (lam - D.ζ) + (lam ^ j - D.ζ ^ j) * D.ζ := by ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hζ1, mul_one, norm_pow]
      have h1 : ‖lam‖ ^ j * ‖lam - D.ζ‖ ≤ 1 * (C / D.k ^ 2) := by
        gcongr
        · exact pow_le_one₀ (norm_nonneg _) hlam1
        · exact D.der i
      push_cast; linarith
  have h1 : ‖lam ^ m + 1‖ ≤ (C + 7) / D.k := by
    have e1 : lam ^ m + 1 = (lam ^ m - D.ζ ^ m) - (-1 - D.ζ ^ m) := by ring
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have h2 := hpow m
    have h3 : (m : ℝ) * (C / D.k ^ 2) ≤ C / D.k := by
      have : (m : ℝ) ≤ D.k := by exact_mod_cast hmk.le
      calc (m : ℝ) * (C / D.k ^ 2) ≤ D.k * (C / D.k ^ 2) := by gcongr
        _ = C / D.k := by field_simp
    have h4 : 2 * π / D.k ≤ 7 / D.k := by gcongr; linarith
    rw [add_div]; linarith
  let b : ℝ := Deg.d
  have hb2 : 2≤b := by unfold b;exact_mod_cast Deg.hd
  have hb : 0<b := by linarith
  let ε := (C+7)/D.k
  have hε : 0<ε := by unfold ε;positivity
  have hεb : ε≤1/(1024*b^2) := by
    unfold ε
    rw [div_le_div_iff₀ hk0 (by positivity)]
    simp only [one_mul]
    change (C+7)*(1024*b^2)≤(D.k:ℝ)
    have hk' : 1024*b^2*(C+7)+100*b≤(D.k:ℝ) := hk
    nlinarith only [hk',hb]
  have hε1 : ε≤1/16 := hεb.trans (one_div_le_one_div_of_le (by norm_num) (by nlinarith [sq_nonneg (b-2)]))
  -- Degree-dependent radial test, so the Julia bound never pretends d=2.
  let t := 1-1/(4*b)
  have ht0 : 0<t := by
    unfold t
    rw [sub_pos,div_lt_one (by positivity)]
    nlinarith
  have ht1 : t<1 := by unfold t;linarith [div_pos one_pos (show 0<4*b by positivity)]
  have ht8 : 7/8≤t := by
    unfold t
    have he : 1/(4*b)≤1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  let g := dslope J 0
  have hJ0 : J 0=0 := D.zero _ _
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 (D.diff _ _)
  have hg1 : ∀ z : ℂ,‖z‖<1→‖g z‖≤1 := fun z hz=>by
    have he := norm_dslope_le_div_of_mapsTo_ball (R₁:=1) (R₂:=1) (D.diff i (m*D.nm))
      (fun z hz=>by rw [D.zero,mem_closedBall_zero_iff];exact (D.maps _ _ z (by simpa using hz)).le)
      (z:=z) (by simpa using hz)
    simpa using he
  have hg0 : g 0=lam^m := by unfold g;rw [dslope_same];exact (D.deriv_pow i m).deriv
  have hgu : ∀ u,J u=u*g u := fun u=>by
    have he := sub_smul_dslope J 0 u
    rw [hJ0,sub_zero,sub_zero,smul_eq_mul] at he
    exact he.symm
  let u := (t:ℂ)*v
  have hun : ‖u‖=t := by unfold u;rw [norm_mul,norm_real,Real.norm_of_nonneg ht0.le,hv1,mul_one]
  have hul : ‖u‖<1 := hun ▸ ht1
  have hSch := pick' hgd hg1 (u:=u) (v:=0) hul (by simp)
  rw [sub_zero,norm_zero,hun,hg0,zero_pow (by norm_num : (2:ℕ)≠0),sub_zero,mul_one] at hSch
  have hlamn : ‖lam^m‖≤1 := by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hlam1
  have hlams : 1-‖lam^m‖^2≤2*ε := by
    have he := norm_sub_norm_le (1:ℂ) (-lam^m)
    rw [norm_one,norm_neg,sub_neg_eq_add,add_comm (1:ℂ)] at he
    change ‖lam^m+1‖≤ε at h1
    nlinarith only [he,h1,sq_nonneg (1-‖lam^m‖)]
  have hBound : ‖g u-lam^m‖^2*(1-t^2)≤2*ε := by
    refine hSch.trans ?_
    have hgN := hg1 u hul
    have hprod : (1-‖g u‖^2)*(1-‖lam^m‖^2)≤1*(2*ε) := by
      apply mul_le_mul (by nlinarith only [sq_nonneg ‖g u‖]) hlams
      · nlinarith only [norm_nonneg (lam^m),hlamn]
      · norm_num
    have hT : 0≤t^2 := sq_nonneg _
    calc t^2*((1-‖g u‖^2)*(1-‖lam^m‖^2))≤1*(1*(2*ε)) :=
          mul_le_mul (by nlinarith only [ht0,ht1]) hprod (mul_nonneg (by nlinarith only [norm_nonneg (g u),hgN]) (by nlinarith only [norm_nonneg (lam^m),hlamn])) (by norm_num)
      _=2*ε := by ring
  have hDef : 1/(4*b)≤1-t^2 := by
    have he : 1/(4*b)=1-t := by unfold t;ring
    rw [he]
    nlinarith only [ht0,ht1]
  have hAux := (div_le_iff₀ (by positivity : 0<4*b)).1 (show 1/(4*b)≤1-t^2 from hDef)
  have hDiff : ‖g u-lam^m‖≤1/8 := by
    have hd0 := (mul_le_mul_of_nonneg_left hDef (sq_nonneg ‖g u-lam^m‖)).trans hBound
    have hh := (div_le_iff₀ (by positivity : 0<4*b)).1 (show ‖g u-lam^m‖^2/(4*b)≤2*ε from by simpa [div_eq_mul_inv,mul_assoc] using hd0)
    have he := (le_div_iff₀ (by positivity : 0<1024*b^2)).1 hεb
    have hbE := mul_le_mul_of_nonneg_right hb2 (mul_nonneg hb.le hε.le)
    have hlim : 8*b*ε≤1/64 := by nlinarith only [he,hbE]
    exact le_of_sq_le_sq (by nlinarith only [hh,hlim]) (by norm_num)
  have hJclose : ‖J u+u‖≤1/4 := by
    rw [show J u+u=u*((g u-lam^m)+(lam^m+1)) by rw [hgu];ring,norm_mul,hun]
    refine ((mul_le_mul_of_nonneg_left (norm_add_le _ _) ht0.le).trans ?_)
    have he : ‖g u-lam^m‖+‖lam^m+1‖≤1/4 := by
      change ‖lam^m+1‖≤ε at h1
      linarith
    exact (mul_le_mul_of_nonneg_left he ht0.le).trans (by nlinarith only [ht1])
  have hJulia := D.julia (i+(r+1)*D.h) hmn (u:=u) hul
  rw [D.I_h,D.end_shift] at hJulia
  let w := D.η (i+(r+1-m*D.ν)*D.h)
  have hwv : ‖w-v‖≤1/4 := by
    refine ((D.ends_near i r _).trans hgap).trans ?_
    rw [div_le_iff₀ hk0]
    change 10*b≤(1/4)*(D.k:ℝ)
    have hk' : 1024*b^2*(C+7)+100*b≤(D.k:ℝ) := hk
    nlinarith only [hk',hb,mul_nonneg (sq_nonneg b) (show 0≤C+7 by linarith)]
  have hvu : ‖v-u‖=1-t := by
    rw [show v-u=(1-(t:ℂ))*v by unfold u;ring,norm_mul,hv1,mul_one,←ofReal_one,←ofReal_sub,norm_real,Real.norm_of_nonneg (by linarith)]
  have hsum : ‖v+u‖=1+t := by
    rw [show v+u=(1+(t:ℂ))*v by unfold u;ring,norm_mul,hv1,mul_one,←ofReal_one,←ofReal_add,norm_real,Real.norm_of_nonneg (by linarith)]
  have hdist : 1≤‖w-J u‖ := by
    have he : v+u=(J u+u)+(w-J u)-(w-v) := by ring
    have hnorm := norm_sub_le ((J u+u)+(w-J u)) (w-v)
    rw [←he,hsum] at hnorm
    linarith only [hnorm,ht8,hJclose,hwv,norm_add_le (J u+u) (w-J u)]
  rw [←hv,hvu,hun] at hJulia
  change ‖w-J u‖^2*(1-t^2)≤b*(1-t)^2*(1-‖J u‖^2) at hJulia
  have hLower : 1-t^2≤‖w-J u‖^2*(1-t^2) := by
    have he := mul_le_mul_of_nonneg_right (show (1:ℝ)≤‖w-J u‖^2 from by nlinarith only [hdist]) (show 0≤1-t^2 from by nlinarith only [ht0,ht1])
    simpa using he
  have hUpper : b*(1-t)^2*(1-‖J u‖^2)≤b*(1-t)^2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1-‖J u‖^2≤1 by nlinarith only [sq_nonneg ‖J u‖]) (by positivity : 0≤b*(1-t)^2)
  have hContr := hDef.trans (hLower.trans (hJulia.trans hUpper))
  have he : b*(1-t)^2=1/(16*b) := by unfold t;field_simp [hb.ne'];ring
  rw [he] at hContr
  exact (not_le_of_gt (one_div_lt_one_div_of_lt (by positivity) (by nlinarith only [hb] : 4*b<16*b))) hContr

/-- **(6.3)**, the arcs between consecutive ends -/
theorem gap (hC : 1 ≤ C) : ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ (D : Data C) (i r : ℤ), D.t i (r + 1) - D.t i r ≤ C₃ / D.k := by
  have hpi := Real.pi_lt_d2
  have hpi3 := Real.pi_gt_three
  set k₀ := 1024 * (Deg.d:ℝ)^2 * (C+7) + 100*(Deg.d:ℝ) with hk₀
  refine ⟨7 * k₀, by nlinarith [show (2:ℝ)≤Deg.d by exact_mod_cast Deg.hd, sq_nonneg (Deg.d:ℝ),mul_nonneg (sq_nonneg (Deg.d:ℝ)) (show 0≤C+7 by linarith)], fun D i r => ?_⟩
  have hk0 := D.k_pos
  have hk2 := D.two_le
  set a := D.t i (r + 1) - D.t i r with ha
  have ha0 : 0 < a := sub_pos.2 (D.t_mono i (by omega))
  have ha1 : a ≤ 2 * π := by
    have h1 : D.t i (r + 1) ≤ D.t i (r + D.k) := (D.t_mono i).monotone (by omega)
    rw [D.t_per] at h1; linarith
  -- small `k`
  rcases lt_or_ge (D.k : ℝ) k₀ with hsmall | hlarge
  · refine ha1.trans ?_
    rw [le_div_iff₀ hk0]; nlinarith
  -- a small gap
  obtain ⟨s, hs⟩ : ∃ s : ℤ, D.t i (s + 1) - D.t i s ≤ 2 * π / D.k := by
    by_contra! hc
    have h1 : ∑ j ∈ Finset.range D.k, (D.t i ((j + 1 : ℕ) : ℤ) - D.t i (j : ℕ)) = 2 * π := by
      rw [Finset.sum_range_sub (fun j : ℕ => D.t i j)]
      have := D.t_per i 0; rw [zero_add] at this; rw [this]; simp
    have h2 : ∑ _j ∈ Finset.range D.k, 2 * π / D.k < ∑ j ∈ Finset.range D.k, (D.t i ((j + 1 : ℕ) : ℤ) - D.t i (j : ℕ)) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by omega)⟩ fun j _ => by push_cast; exact hc j
    rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hk0.ne'] at h2
    exact lt_irrefl _ h2
  have hch : ‖D.η (i + r * D.h) - D.η (i + (r + 1) * D.h)‖ ≤ 2 * (Deg.d:ℝ) * π / D.k := by
    refine (D.chord_le i s r).trans ?_
    rw [D.t_eq, D.t_eq]
    have h1 := chord_le_arc (D.t i s) (D.t i (s + 1))
    rw [abs_of_nonneg (sub_nonneg.2 ((D.t_mono i).monotone (by omega)))] at h1
    calc _ ≤ (Deg.d:ℝ) * (2 * π / D.k) := mul_le_mul_of_nonneg_left (h1.trans hs) (by positivity)
      _ = _ := by ring
  rw [D.t_eq, D.t_eq, exp_chord, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two] at hch
  have h20 : ∀ b : ℝ, 0 ≤ b → b ≤ π → 2 * |Real.sin (b / 2)| ≤ 2 * (Deg.d:ℝ) * π / D.k → b ≤ 10 * (Deg.d:ℝ) / D.k := by
    intro b hb0 hb1 hb2
    have h1 := Real.mul_le_sin (x := b / 2) (by linarith) (by linarith)
    have h2 : 2 / π * (b / 2) ≤ (Deg.d:ℝ) * π / D.k := by
      have := le_abs_self (Real.sin (b / 2))
      have e : 2 * (Deg.d:ℝ) * π / D.k = 2 * ((Deg.d:ℝ) * π / D.k) := by ring
      linarith
    have h3 : b = π * (2 / π * (b / 2)) := by field_simp
    rw [h3]
    calc π * (2 / π * (b / 2)) ≤ π * ((Deg.d:ℝ) * π / D.k) := by gcongr
      _ = (Deg.d:ℝ) * π ^ 2 / D.k := by ring
      _ ≤ 10 * (Deg.d:ℝ) / D.k := div_le_div_of_nonneg_right (by
        rw [mul_comm (10:ℝ)];exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) hk0.le
  rcases le_or_gt a π with h | h
  · refine (h20 a ha0.le h hch).trans ?_
    apply div_le_div_of_nonneg_right _ hk0.le
    rw [hk₀]
    nlinarith [mul_nonneg (sq_nonneg (Deg.d:ℝ)) (show 0≤C+7 by linarith),show 0≤(Deg.d:ℝ) from Nat.cast_nonneg _]
  · exfalso
    refine D.far hC hlarge i r (h20 _ (by linarith) (by linarith) ?_)
    have : Real.sin ((2 * π - a) / 2) = Real.sin (a / 2) := by
      rw [show (2 * π - a) / 2 = π - a / 2 by ring, Real.sin_pi_sub]
    rw [this]; exact hch

/-- every point of the circle is close to an end -/
lemma exists_arc (i : ℤ) (θ : ℝ) (h0 : D.t i 0 ≤ θ) (h1 : θ < D.t i 0 + 2 * π) :
    ∃ r : ℕ, r < D.k ∧ D.t i r ≤ θ ∧ θ < D.t i (r + 1) := by
  classical
  have hk2 := D.two_le
  have hex : ∃ r : ℕ, θ < D.t i (r + 1) := ⟨D.k - 1, by
    have := D.t_per i 0
    rw [zero_add] at this
    rw [show ((D.k - 1 : ℕ) : ℤ) + 1 = D.k by omega, this]; exact h1⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · refine (Nat.find_le (n := D.k - 1) ?_).trans_lt (by omega)
    have := D.t_per i 0
    rw [zero_add] at this
    rw [show ((D.k - 1 : ℕ) : ℤ) + 1 = D.k by omega, this]; exact h1
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; exact_mod_cast h0
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [show ((Nat.find hex - 1 : ℕ) : ℤ) + 1 = Nat.find hex by omega] at this
      exact not_lt.1 this

lemma exists_end {C₃ : ℝ} (hgap : ∀ i r : ℤ, D.t i (r + 1) - D.t i r ≤ C₃ / D.k) (i : ℤ) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ r : ℤ, ‖w - D.η (i + r * D.h)‖ ≤ C₃ / D.k := by
  have hpi := Real.pi_pos
  set θ := toIcoMod (by positivity : 0 < 2 * π) (D.t i 0) (arg w) with hθ
  have h1 := toIcoMod_mem_Ico (by positivity : 0 < 2 * π) (D.t i 0) (arg w)
  have hexp : w = exp (θ * Complex.I) := by
    have h2 := norm_mul_exp_arg_mul_I w
    rw [hw, ofReal_one, one_mul] at h2
    have h3 : (arg w : ℝ) = θ + toIcoDiv (by positivity : 0 < 2 * π) (D.t i 0) (arg w) • (2 * π) :=
      (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
    rw [← h2, h3, zsmul_eq_mul]
    push_cast
    rw [add_mul, exp_add, show ((toIcoDiv (by positivity : 0 < 2 * π) (D.t i 0) (arg w) : ℤ) : ℂ) * (2 * π) * Complex.I =
      (toIcoDiv (by positivity : 0 < 2 * π) (D.t i 0) (arg w) : ℤ) * (2 * π * Complex.I) by ring, exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨r, -, h4, h5⟩ := D.exists_arc i θ h1.1 h1.2
  refine ⟨r, ?_⟩
  rw [hexp, D.t_eq]
  refine (chord_le_arc _ _).trans ?_
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith [hgap i r]

/-- **[Jas26b, Lemma 6.4]** -/
theorem lemma_6_4 (hC : 1 ≤ C) : ∃ C₅ : ℝ, 1 ≤ C₅ ∧ ∀ (D : Data C) (i : ℤ) (u : ℂ), ‖u‖ ≤ 1 - 1 / D.k →
    ‖D.I i (D.k * D.nm) u - u‖ ≤ C₅ / D.k := by
  obtain ⟨C₃, hC₃, hgap⟩ := gap hC
  set c := C₃ + 1 with hc
  refine ⟨2 * (Deg.d:ℝ) * c ^ 2 + c, by nlinarith, fun D i u hu => ?_⟩
  have hk0 := D.k_pos
  have hk2 : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
  set r := 1 - 1 / (D.k : ℝ) with hr
  have h1k : 1 / (D.k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk2
  have h1k0 : 0 < 1 / (D.k : ℝ) := by positivity
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  -- on the circle
  have hcirc : ∀ v : ℂ, ‖v‖ = r → ‖D.I i (D.k * D.nm) v - v‖ ≤ (2 * (Deg.d:ℝ) * c ^ 2 + c) / D.k := by
    intro v hv
    have hv0 : (‖v‖ : ℂ) ≠ 0 := by rw [hv]; exact_mod_cast hr0.ne'
    obtain ⟨s, hs⟩ := D.exists_end (hgap D) i (w := v / ‖v‖) (by
      rw [norm_div, norm_real, norm_norm, div_self]; rw [hv]; exact hr0.ne')
    set e := D.η (i + s * D.h) with he
    have h1 : ‖e - v‖ ≤ c / D.k := by
      have h2 : ‖v / ‖v‖ - v‖ = 1 / D.k := by
        have : v / ‖v‖ - v = (v / ‖v‖) * ((1 - ‖v‖ : ℝ) : ℂ) := by push_cast; field_simp
        rw [this, norm_mul, norm_div, norm_real, norm_norm, div_self (by rw [hv]; exact hr0.ne'), one_mul, norm_real, hv,
          Real.norm_of_nonneg (by linarith)]; ring
      have h3 : e - v = -(v / ‖v‖ - e) + (v / ‖v‖ - v) := by ring
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, h2, hc, add_div]; linarith
    have hvlt : ‖v‖ < 1 := by rw [hv]; exact hr1
    have h2 := D.julia (i + s * D.h) le_rfl hvlt
    rw [D.I_h, per_congr D.η_per (i := i + s * D.h) (j := i + s * D.h - (D.k * D.nm : ℕ)) ⟨-1, by ring⟩, ← he] at h2
    set X := ‖e - D.I i (D.k * D.nm) v‖ with hX
    have hX0 : 0 ≤ X := norm_nonneg _
    have h3 : 1 - ‖D.I i (D.k * D.nm) v‖ ^ 2 ≤ 2 * X := by
      have h4 : 1 - ‖D.I i (D.k * D.nm) v‖ ≤ X := by
        have := norm_sub_norm_le e (D.I i (D.k * D.nm) v); rwa [he, D.norm_η] at this
      have h5 := D.maps i (D.k * D.nm) v hvlt
      nlinarith [norm_nonneg (D.I i (D.k * D.nm) v)]
    have h4 : 1 / (D.k : ℝ) ≤ 1 - ‖v‖ ^ 2 := by rw [hv]; nlinarith
    have h5 : X ^ 2 * (1 / D.k) ≤ (Deg.d:ℝ) * (c / D.k) ^ 2 * (2 * X) := by
      calc X ^ 2 * (1 / D.k) ≤ X ^ 2 * (1 - ‖v‖ ^ 2) := by gcongr
        _ ≤ (Deg.d:ℝ) * ‖e - v‖ ^ 2 * (1 - ‖D.I i (D.k * D.nm) v‖ ^ 2) := h2
        _ ≤ _ := by
          have := (pos (D.maps i (D.k * D.nm) v hvlt)).le
          gcongr
    have h6 : X ≤ 2 * (Deg.d:ℝ) * c ^ 2 / D.k := by
      rcases hX0.eq_or_lt with h | h
      · rw [← h]; positivity
      · have h7 : X * (X / D.k) ≤ X * (2 * (Deg.d:ℝ) * c ^ 2 / D.k / D.k) := by
          calc X * (X / D.k) = X ^ 2 * (1 / D.k) := by ring
            _ ≤ _ := h5
            _ = _ := by ring
        have h8 := le_of_mul_le_mul_left h7 h
        exact (div_le_div_iff_of_pos_right hk0).1 h8
    have h7 : D.I i (D.k * D.nm) v - v = (e - v) - (e - D.I i (D.k * D.nm) v) := by ring
    rw [h7, add_div]
    exact (norm_sub_le _ _).trans (by linarith)
  refine norm_le_of_forall_mem_frontier_norm_le (f := fun w => D.I i (D.k * D.nm) w - w) (U := ball (0 : ℂ) r)
    isBounded_ball ?_ ?_ (by rw [closure_ball _ hr0.ne']; simpa using hu)
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hr0.ne']
    exact ((D.diff i _).mono (closedBall_subset_ball hr1)).sub differentiableOn_id
  · intro w hw
    rw [frontier_ball _ hr0.ne', mem_sphere_zero_iff_norm] at hw
    exact hcirc w hw


end Data
end GeneralMultibrot.UnboundedCenterGeometry
