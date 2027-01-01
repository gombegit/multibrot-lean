/- Degree-d adaptation of Kaarel Kurik, mandelbrot-mlc, Apache-2.0.
Pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; Collars.lean
depth test with actual degree-d Green potential.
-/
module
public import GeneralMultibrot.UnboundedRealCollars
public import GeneralMultibrot.FilledJulia

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedNearRoot
open ElementarySchottkyConsequences
open UnboundedCuspTheory (CuspDegree)
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable [Deg : CuspDegree]
namespace Cyc
variable {C Λ : ℝ} {Z : Cyc C Λ} {s : ℂ} {a b : ℝ}
/-- Actual normalized Green potential, not an assumed scalar. -/
def HasGreen (c z : ℂ) (g : ℝ) : Prop := g=greenPotential Deg.d c z

lemma HasGreen.unique {c z : ℂ} {g g' : ℝ} (h : HasGreen c z g) (h' : HasGreen c z g') : g=g' := h.trans h'.symm

lemma HasGreen.nonneg {c z : ℂ} {g : ℝ} (h : HasGreen c z g) : 0≤g := by
  change g=greenPotential Deg.d c z at h
  rw [h]
  exact greenPotential_nonneg Deg.d Deg.hd c z

lemma HasGreen.iterate {c z : ℂ} {g : ℝ} (h : HasGreen c z g) (l : ℕ) :
    HasGreen c ((f c)^[l] z) ((Deg.d:ℝ)^l*g) := by
  change (Deg.d:ℝ)^l*g=greenPotential Deg.d c ((criticalIter Deg.d c)^[l] z)
  rw [greenPotential_iterate Deg.d Deg.hd]
  exact congrArg _ h

lemma HasGreen.eq_zero {c z : ℂ} {g : ℝ} (h : HasGreen c z g)
    (hb : Bornology.IsBounded (range fun m : ℕ=>(f c)^[m] z)) : g=0 :=
  h.trans (greenPotential_zero_of_mem_filled Deg.hd hb)

/-- A uniform concrete actual escape bound for a bounded starting
point. No coefficient in this bound depends on the period. -/
lemma HasGreen.le {c z : ℂ} {g B : ℝ} (h : HasGreen c z g) (hc : ‖c‖≤2)
    (hB : 2≤B) (hz : ‖z‖≤B) : g≤Real.log (3*B) := by
  change g=greenPotential Deg.d c z at h
  have ht := greenPotential_tail Deg.d Deg.hd c z 0
  rw [dist_comm,Real.dist_eq,←h] at ht
  simp only [greenApprox,iterate_zero_apply,pow_zero,div_one] at ht
  have hg : g≤logPlus z+Real.log (1+‖c‖) := by linarith [(le_abs_self (g-logPlus z)).trans ht]
  have hz' : logPlus z≤Real.log B :=
    Real.log_le_log (by positivity) (max_le (by linarith) hz)
  have hc' : Real.log (1+‖c‖)≤Real.log 3 :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul (by norm_num : (3:ℝ)≠0) (by positivity)]
  linarith

lemma norm_w_le (hs : s.re < Λ) (hc : ‖Z.c s‖ ≤2) (i : ℤ) : ‖Z.w i s‖≤2 := by
  have hp : PeriodicPointOfPeriod Deg.d (Z.c s) (Z.w i s) Z.n := by
    refine ⟨Z.n_pos,?_⟩
    change (f (Z.c s))^[Z.n] (Z.w i s)=Z.w i s
    rw [iter_w hs,Z.per]
  simpa [max_eq_left hc] using norm_periodicPoint_le_max Deg.hd hp

theorem curve_bounded (hC : 0 < C) (hS : Schottky) (ha : 0 < a) : ∃ R : ℝ, 2 ≤ R ∧ ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧
    ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ‖Z.c (sJ J)‖ ≤ 2 → ∀ (i : ℤ), ∀ lam ∈ Icc a b,
      Z.inside i (sJ J) lam ⊆ closedBall 0 R := by
  obtain ⟨K, hK, HK⟩ := X₀_bound (a := a) (b := b) (B := 2 * π) ha (by positivity)
  obtain ⟨N, J₀, h1, H⟩ := real_cutoff ((par_close (C := C) (Λ := Λ) hC hS (b := b) ha one_pos 1).and (lim_s Λ))
  refine ⟨2 + 4 * (K + 1), by linarith, N, J₀, h1, fun Z hk J hJ hc i lam hl => fill_ball ?_⟩
  rintro _ ⟨ω, hω, rfl⟩
  obtain ⟨m, ω₁, rfl, hre, him⟩ := re_red ω
  rw [par_shift, mem_closedBall_zero_iff]
  set j := i + m * (Z.h : ℤ)
  have hs := (H Z hk J hJ j).2
  simp only at hs
  have hω1 : ω₁.im ∈ Icc a b := by rw [him, hω]; exact hl
  have hr : |ω₁.re| ≤ 2 * π := by rw [abs_of_nonneg hre.1]; exact hre.2
  have h2 := (H Z hk J hJ j).1.1 ω₁ (by simpa using hr) hω1
  simp only at h2
  have h3 := HK ω₁ hω1.1 hω1.2 hr
  have h4 : ‖Z.chart j (sJ J) (Z.par j (sJ J) ω₁)‖ ≤ K + 1 := by
    have := norm_add_le (Z.chart j (sJ J) (Z.par j (sJ J) ω₁) - X₀ ω₁) (X₀ ω₁)
    rw [sub_add_cancel] at this; linarith
  have h5 : ‖Z.δ j (sJ J)‖ ≤ 4 := by
    have := norm_sub_le (Z.w (j + Z.h) (sJ J)) (Z.w j (sJ J))
    have e1 := norm_w_le hs hc j
    have e2 := norm_w_le hs hc (j + Z.h)
    rw [δ]; linarith
  rw [← of_chart hs j (Z.par j (sJ J) ω₁)]
  refine (norm_add_le _ _).trans (add_le_add (norm_w_le hs hc j) ?_)
  rw [norm_mul]; gcongr

/-- **Lemma 17.2(d), the depth test**: every point of `Δ̄_λ` has depth at least `n(λ - ε)J`, that is, `G_c ≤ 2^{-n(λ-ε)J}`. The
cutoffs do not depend on the component, on its period `n`, or on the point. -/
theorem lemma_17_2_d (hC : 0 < C) (hS : Schottky) {lam ε : ℝ} (hl : 0 < lam) (hε : 0 < ε) :
    ∃ (N : ℕ) (J₀ : ℝ), 1 ≤ J₀ ∧ ∀ (Z : Cyc C Λ), N ≤ Z.k → ∀ J, J₀ ≤ J → ‖Z.c (sJ J)‖ ≤ 2 → ∀ (i : ℤ),
      ∀ z ∈ Z.inside i (sJ J) lam, ∀ g, HasGreen (Z.c (sJ J)) z g → g ≤ (Deg.d:ℝ) ^ (-(Z.n * ((lam - ε) * J))) := by
  have hd1 : (1:ℝ)<Deg.d := by exact_mod_cast (show 1<Deg.d by have := Deg.hd; omega)
  have hd0 : 0<(Deg.d:ℝ) := zero_lt_one.trans hd1
  -- it is enough to treat small `ε`
  wlog hεl : ε < lam generalizing ε
  · obtain ⟨N, J₀, h1, H⟩ := this (ε := lam / 2) (by positivity) (by linarith)
    refine ⟨N, J₀, h1, fun Z hk J hJ hc i z hz g hg => (H Z hk J hJ hc i z hz g hg).trans ?_⟩
    refine Real.rpow_le_rpow_of_exponent_le hd1.le ?_
    have hJ0 : 0 ≤ J := by linarith
    have : (Z.n : ℝ) * ((lam - ε) * J) ≤ Z.n * ((lam - lam / 2) * J) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hJ0) (by positivity)
    linarith
  set e := ε / (4 * (1 + lam))
  have he : 0 < e := by positivity
  have hee : e * (1 + lam) = ε / 4 := by simp only [e]; field_simp
  have hee' : e ≤ ε / 4 := by nlinarith
  obtain ⟨N₁, J₁, h1, H1⟩ := lemma_17_2_c (C := C) (Λ := Λ) hC hS (a := ε / 4) (b := lam) (ε := e) (by positivity) he
  obtain ⟨R, hR2, N₂, J₂, h2, H2⟩ := curve_bounded (C := C) (Λ := Λ) hC hS (a := ε / 4) (b := lam) (by positivity)
  set Q := Real.log (3 * R)
  have hQ : 0 < Q := Real.log_pos (by linarith)
  set q := Real.logb (Deg.d:ℝ) Q
  refine ⟨max N₁ N₂, max J₁ (max J₂ (4 * (|q| + 1) / ε)), h1.trans (le_max_left _ _), fun Z hk J hJ hc i z hz g hg => ?_⟩
  have g1 := (le_max_left _ _).trans hJ
  have g2 := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have g3 := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  have hJ0 : 0 < J := by linarith
  rw [div_le_iff₀ hε] at g3
  have hn : (1 : ℝ) ≤ Z.n := by exact_mod_cast Z.n_pos
  -- the number of turns
  set m₀ := ⌊(lam - ε / 4) * J / (1 + e)⌋₊
  have hpos : 0 ≤ (lam - ε / 4) * J / (1 + e) := div_nonneg (mul_nonneg (by linarith) hJ0.le) (by linarith)
  have hm1 : (m₀ : ℝ) * (1 + e) ≤ (lam - ε / 4) * J := by
    have := Nat.floor_le hpos; rwa [le_div_iff₀ (by linarith)] at this
  have hm2 : (lam - ε / 4) * J < (m₀ + 1) * (1 + e) := by
    have := Nat.lt_floor_add_one ((lam - ε / 4) * J / (1 + e)); rwa [div_lt_iff₀ (by linarith)] at this
  have key : ∀ m : ℕ, m ≤ m₀ → (Z.ret1 J)^[m] z ∈ Z.inside i (sJ J) (lam - m * ((1 + e) / J)) := by
    intro m
    induction m with
    | zero => intro _; simpa using hz
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply']
      have h3 : lam - m * ((1 + e) / J) ∈ Icc (ε / 4) lam := by
        have h4 : (m : ℝ) * ((1 + e) / J) ≤ lam - ε / 4 := by
          rw [mul_div_assoc', div_le_iff₀ hJ0]
          refine le_trans ?_ hm1
          have : (m : ℝ) ≤ m₀ := by exact_mod_cast (by omega : m ≤ m₀)
          gcongr
        have : 0 ≤ (m : ℝ) * ((1 + e) / J) := by positivity
        constructor <;> linarith
      have h5 := H1 Z ((le_max_left _ _).trans hk) J g1 i _ h3 (mem_image_of_mem _ (ih (by omega)))
      have e1 : lam - ((m + 1 : ℕ) : ℝ) * ((1 + e) / J) = lam - m * ((1 + e) / J) - (1 + e) / J := by push_cast; ring
      rwa [e1]
  have h4 : ‖(Z.ret1 J)^[m₀] z‖ ≤ R := by
    have h5 : lam - m₀ * ((1 + e) / J) ∈ Icc (ε / 4) lam := by
      have h4 : (m₀ : ℝ) * ((1 + e) / J) ≤ lam - ε / 4 := by rw [mul_div_assoc', div_le_iff₀ hJ0]; exact hm1
      have : 0 ≤ (m₀ : ℝ) * ((1 + e) / J) := by positivity
      constructor <;> linarith
    exact mem_closedBall_zero_iff.1 (H2 Z ((le_max_right _ _).trans hk) J g2 hc i _ h5 (key m₀ le_rfl))
  have e2 : (Z.ret1 J)^[m₀] z = (f (Z.c (sJ J)))^[Z.n * m₀] z := by rw [Function.iterate_mul]; rfl
  rw [e2] at h4
  have h5 := (hg.iterate (Z.n * m₀)).le hc hR2 h4
  -- `g ≤ Q 2^{-n m₀}`
  have h6 : (Deg.d:ℝ) ^ (Z.n * m₀) * g ≤ (Deg.d:ℝ) ^ q := by
    rw [Real.rpow_logb hd0 hd1.ne' hQ]; exact h5
  have h7 : g ≤ (Deg.d:ℝ) ^ (q - Z.n * m₀) := by
    rw [Real.rpow_sub hd0, le_div_iff₀ (by positivity), show ((Z.n : ℝ) * m₀) = ((Z.n * m₀ : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, mul_comm]; exact h6
  refine h7.trans (Real.rpow_le_rpow_of_exponent_le hd1.le ?_)
  -- the count
  have h8 : (lam - ε) * J + |q| ≤ m₀ := by
    have h9 : (lam - ε) * J + |q| ≤ (lam - ε / 4) * J - e * lam * J - 1 := by
      have : e * lam * J ≤ ε / 4 * J := by gcongr; nlinarith
      linarith [abs_nonneg q]
    have h10 : (m₀ : ℝ) * e ≤ e * lam * J := by
      have : (m₀ : ℝ) ≤ lam * J := by nlinarith
      nlinarith
    nlinarith [hee', hm2, h10]
  have h9 : |q| ≤ Z.n * |q| := le_mul_of_one_le_left (abs_nonneg _) hn
  have h10 : (Z.n : ℝ) * ((lam - ε) * J + |q|) ≤ Z.n * m₀ := by gcongr
  linarith [le_abs_self q]

end Cyc
end GeneralMultibrot.UnboundedNearRoot
