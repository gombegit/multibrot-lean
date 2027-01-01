/- General-degree adaptation of Kurik Sibling20 critical center, Apache-2.0. -/
module
public import GeneralMultibrot.UnboundedSibling20Center
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling20
open UnboundedNearRoot (f)
open UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.SibP
open GeneralMultibrot.Passage (Comp Est C0 cw Nn)
open GeneralMultibrot.SatelliteChains (ll JJ)
open ElementarySchottkyConsequences
variable [Deg:CuspDegree]
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
/-- a point of the backward orbit of `0` is a critical point of later iterates -/
lemma deriv_zero_of {c κ : ℂ} {a N : ℕ} (ha : (f c)^[a] κ = 0) (haN : a < N) : deriv (f c)^[N] κ = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, N = b + (a + 1) := ⟨N - (a + 1), by omega⟩
  have h1 : HasDerivAt (f c)^[a + 1] 0 κ := by
    rw [Function.iterate_succ']
    have := (GeneralMultibrot.SibP.f_deriv c ((f c)^[a] κ)).comp κ (((GeneralMultibrot.SibP.f_diff c).iterate a) κ).hasDerivAt
    rw [ha] at this; have hd0:Deg.d-1≠0:=by have:=Deg.hd;omega
    simpa [hd0] using this
  have h2 := (((GeneralMultibrot.SibP.f_diff c).iterate b) ((f c)^[a + 1] κ)).hasDerivAt.comp κ h1
  rw [Function.iterate_add]; simpa using h2.deriv

lemma iter_diffOn {D : Set ℂ} {c y : ℂ → ℂ} (hc : DifferentiableOn ℂ c D) (hy : DifferentiableOn ℂ y D) (N : ℕ) :
    DifferentiableOn ℂ (fun w => (f (c w))^[N] (y w)) D :=
  (show Differentiable ℂ (fun p : ℂ × ℂ => orbitPoint Deg.d p.1 p.2 N) from fun p=>(analyticAt_orbitPoint_joint Deg.d N p).differentiableAt).comp_differentiableOn (hc.prodMk hy)

/-- **Lemma 20.1(b),(c) for one root**: a root `P` of `f^m = 0`, `m = (l - j) n`, `1 ≤ j ≤ l`, at the parameter `v₀`, moves
holomorphically over the disk `D(v₀, ρ)` on which the points `z_0, ..., z_{2ln}` are distinct; its position in the chart at
`l`, which omits `0 = z_{ln}` and `1 = z_{ln+h}`, moves by at most `4 S |v - v₀| / ρ` for `|v - v₀| < ρ/2`, where `S` is
the constant of Schottky's theorem for `|g(0)| ≤ 1`. The paper uses the Schwarz-Pick lemma in `ℂ ∖ {0,1}` instead. -/
lemma motion_root (R : Rec) {l j : ℕ} (hj : 1 ≤ j) (hjl : j ≤ l) {v₀ : ℂ} {ρ Sc : ℝ} (hρ : 0 < ρ)
    (hSc : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ 1 →
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖g z‖ ≤ Sc)
    (hc : DifferentiableOn ℂ R.c (ball v₀ ρ)) (hh : 0 < R.h ∧ R.h < R.n)
    (hinj : ∀ w ∈ ball v₀ ρ, ∀ a ≤ 2 * l * R.n, ∀ b ≤ 2 * l * R.n, R.z w a = R.z w b → a = b)
    {P : ℂ} (hP : (f (R.c v₀))^[(l - j) * R.n] P = 0) (hP1 : ‖pos R.comp l v₀ P‖ ≤ 1) {v : ℂ} (hv : ‖v - v₀‖ < ρ / 2) :
    ∃ κ : ℂ, (f (R.c v))^[(l - j) * R.n] κ = 0 ∧ R.comp.e l v ≠ 0 ∧
      ‖pos R.comp l v κ - pos R.comp l v₀ P‖ ≤ 4 * Sc / ρ * ‖v - v₀‖ := by
  set m := (l - j) * R.n with hm
  set D := ball v₀ ρ
  have hn := hh.2
  have hD : IsOpen D := isOpen_ball
  have hv₀ : v₀ ∈ D := mem_ball_self hρ
  -- the roots are simple
  have hz0 : ∀ w ∈ D, ∀ a, 1 ≤ a → a ≤ 2 * l * R.n → R.z w a ≠ 0 := fun w hw a ha1 ha2 h0 => by
    have := hinj w hw a ha2 0 (Nat.zero_le _) (by rw [h0]; rfl)
    omega
  have hmn : m + R.n ≤ l * R.n := by
    have h1 : (l - j + 1) * R.n ≤ l * R.n := Nat.mul_le_mul_right _ (by omega)
    rw [hm]; linarith [add_one_mul (l - j) R.n]
  have hml : m + l * R.n ≤ 2 * l * R.n := by
    rw [hm]; have : (l - j) * R.n ≤ l * R.n := Nat.mul_le_mul_right _ (Nat.sub_le _ _); nlinarith
  have hs : ∀ w ∈ D, ∀ y, (f (R.c w))^[m] y = (fun _ => (0 : ℂ)) w → deriv (f (R.c w))^[m] y ≠ 0 := by
    intro w hw y hy hd
    obtain ⟨a, ha, h1⟩ := SibP.crit_pt hd
    refine hz0 w hw (m - a) (by omega) (by omega) ?_
    calc R.z w (m - a) = (f (R.c w))^[m - a] ((f (R.c w))^[a] y) := by rw [h1]; rfl
      _ = (f (R.c w))^[m] y := by rw [← Function.iterate_add_apply, Nat.sub_add_cancel ha.le]
      _ = 0 := hy
  obtain ⟨κ, hκd, hκ0, hκ⟩ := follow hD (convex_ball _ _) hc (differentiableOn_const 0) hs hv₀ hP
  -- the chart
  have hu : DifferentiableOn ℂ (fun w => R.comp.u l w) D := by
    have := iter_diffOn hc (differentiableOn_const 0) (R.n * l)
    refine this.congr fun w _ => ?_
    rw [Rec.comp_u]; rfl
  have he : DifferentiableOn ℂ (fun w => R.comp.e l w) D := by
    have h1 := iter_diffOn hc (differentiableOn_const 0) (R.n * l + R.h)
    refine (h1.sub (iter_diffOn hc (differentiableOn_const 0) (R.n * l))).congr fun w _ => ?_
    simp only [Comp.e, Rec.comp_u, Rec.comp_uh]; rfl
  have hne : ∀ w ∈ D, R.comp.e l w ≠ 0 := fun w hw h0 => by
    have h1 : R.z w (R.n * l + R.h) = R.z w (R.n * l) := by
      rw [Comp.e, Rec.comp_u, Rec.comp_uh, sub_eq_zero] at h0; exact h0
    have := hinj w hw _ (by nlinarith) _ (by nlinarith) h1
    omega
  -- the map of the unit disk
  set g : ℂ → ℂ := fun z => pos R.comp l (v₀ + ρ * z) (κ (v₀ + ρ * z)) with hg
  have hmap : ∀ z ∈ ball (0 : ℂ) 1, v₀ + ρ * z ∈ D := fun z hz => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    rw [mem_ball_zero_iff] at hz; nlinarith
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => v₀ + ρ * z) (ball 0 1) := by fun_prop
    refine (((hκd.comp h1 hmap).sub (hu.comp h1 hmap)).div (he.comp h1 hmap) fun z hz => hne _ (hmap z hz)).congr fun z _ => ?_
    rfl
  have homit : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1 := by
    intro z hz
    set w := v₀ + ρ * z
    have hw := hmap z hz
    have hk := hκ w hw
    have hew := hne w hw
    constructor
    · intro h0
      simp only [hg, pos] at h0
      rcases div_eq_zero_iff.1 h0 with h0 | h0
      swap; · exact hew h0
      rw [sub_eq_zero] at h0
      rw [h0, Rec.comp_u, Rec.z, ← Function.iterate_add_apply] at hk
      exact hz0 w hw (m + R.n * l) (by nlinarith) (by nlinarith) hk
    · intro h1
      simp only [hg, pos] at h1
      rw [div_eq_one_iff_eq hew, Comp.e, sub_left_inj, Rec.comp_uh] at h1
      rw [h1, Rec.z, ← Function.iterate_add_apply] at hk
      have e2 : R.n * l = l * R.n := mul_comm _ _
      exact hz0 w hw (m + (R.n * l + R.h)) (by omega) (by rw [e2]; linarith) hk
  have hg0 : g 0 = pos R.comp l v₀ P := by simp [hg, hκ0]
  have hbd : ∀ z ∈ ball (0 : ℂ) (1 / 2), ‖g z‖ ≤ Sc := fun z hz =>
    hSc g hgd homit (by rw [hg0]; exact hP1) z (by rw [mem_ball_zero_iff] at hz; linarith)
  set z₁ := (v - v₀) / ρ with hz₁
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hz₁n : ‖z₁‖ = ‖v - v₀‖ / ρ := by rw [hz₁, norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hz₁b : z₁ ∈ ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, hz₁n, div_lt_iff₀ hρ]; linarith
  have hw₁ : v₀ + ρ * z₁ = v := by rw [hz₁]; field_simp; ring
  have h1 := ElementarySchottkyConsequences.osc (hgd.mono (ball_subset_ball (by norm_num))) hbd hz₁b
  rw [hg0, sub_zero] at h1
  have hgz : g z₁ = pos R.comp l v (κ v) := by simp only [hg, hw₁]
  refine ⟨κ v, hκ v (by rw [← hw₁]; exact hmap z₁ (ball_subset_ball (by norm_num) hz₁b)),
    hne v (by rw [← hw₁]; exact hmap z₁ (ball_subset_ball (by norm_num) hz₁b)), ?_⟩
  rw [← hgz]
  refine h1.trans (le_of_eq ?_)
  rw [hz₁n]; ring


end GeneralMultibrot.ActualSibling20
