/- Degree-d adaptation of Kaarel Kurik, Apache-2.0; pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
True Green potential degree d, and directed passage data from explicit real visit law. -/
module
public import GeneralMultibrot.VisitsComplex

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.Visits
open GeneralMultibrot.UnboundedNearRoot (Cyc)
open GeneralMultibrot.UnboundedNearRoot.Cyc (lim lim_k lim_s HasGreen)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.Passage (V E X cover ell hq g)
open GeneralMultibrot
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [Deg : CuspDegree]



/-- True Green bound after a single iterate. The absolute factor 4 in
the logarithm comes from the universal tail estimate and |c|≤3. -/
lemma green_bound {c : ℂ} (hc : ‖c‖ ≤ 3) {R : ℝ} (hR : 3 ≤ R) {N : ℕ}
    (hN : ‖(f c)^[N] 0‖ ≤ R) {g : ℝ} (hg : HasGreen c 0 g) :
    g ≤ Real.log (4*R) * (Deg.d:ℝ)^(-(N:ℝ)) := by
  change g=greenPotential Deg.d c 0 at hg
  let z := (criticalIter Deg.d c)^[N] 0
  have ht := greenPotential_tail Deg.d Deg.hd c z 0
  rw [dist_comm,Real.dist_eq] at ht
  simp only [greenApprox,iterate_zero_apply,pow_zero,div_one] at ht
  have hG : greenPotential Deg.d c z≤logPlus z+Real.log (1+‖c‖) := by
    linarith [(le_abs_self (greenPotential Deg.d c z-logPlus z)).trans ht]
  have hz : logPlus z≤Real.log R := Real.log_le_log (by positivity) (max_le (by linarith) hN)
  have hc' : Real.log (1+‖c‖)≤Real.log 4 := Real.log_le_log (by positivity) (by linarith)
  have hUpper : greenPotential Deg.d c z≤Real.log (4*R) := by
    rw [Real.log_mul (by norm_num : (4:ℝ)≠0) (by positivity)]
    linarith
  change greenPotential Deg.d c ((criticalIter Deg.d c)^[N] 0)≤_ at hUpper
  rw [greenPotential_iterate Deg.d Deg.hd,←hg] at hUpper
  have hd0 : 0<(Deg.d:ℝ) := by exact_mod_cast (show 0<Deg.d by have := Deg.hd;omega)
  rw [Real.rpow_neg hd0.le,Real.rpow_natCast,←div_eq_mul_inv,le_div_iff₀ (pow_pos hd0 _),mul_comm]
  exact hUpper

lemma maxp {G : ℂ → ℂ} {A δ : ℝ} (hA : 0 < A) (hd : ∀ v : ℂ, ‖v‖ ≤ A → DifferentiableAt ℂ G v)
    (hb : ∀ v : ℂ, ‖v‖ = A → ‖G v‖ ≤ δ) {v : ℂ} (hv : ‖v‖ ≤ A) : ‖G v‖ ≤ δ := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (f := G) (U := ball 0 A) isBounded_ball
    (DifferentiableOn.diffContOnCl ?_) (fun a ha => ?_) ?_
  · rw [closure_ball _ hA.ne']
    exact fun a ha => (hd a (by simpa using ha)).differentiableWithinAt
  · rw [frontier_ball _ hA.ne', mem_sphere_zero_iff_norm] at ha; exact hb a ha
  · rw [closure_ball _ hA.ne', mem_closedBall_zero_iff]; exact hv

section
variable {C Λ : ℝ}

/-- a periodic point lies in `|z| ≤ 5` -/
lemma w_le (Z : Sat C Λ) {s : ℂ} (hs : s.re < Λ) (i : ℤ) : ‖Z.w i s‖ ≤ 5 := by
  have hc : ‖Z.c s‖ ≤ 3 := by
    rw [Z.c_eq s hs]
    refine Z.c_le _ ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_exp]; exact Real.exp_lt_exp.2 hs
  have hp : PeriodicPointOfPeriod Deg.d (Z.c s) (Z.w i s) Z.n := by
    refine ⟨Z.n_pos,?_⟩
    change (f (Z.c s))^[Z.n] (Z.w i s)=Z.w i s
    rw [Cyc.iter_w hs,Z.per]
  exact (norm_periodicPoint_le_max Deg.hd hp).trans (max_le (by norm_num) (hc.trans (by norm_num)))

/-- the absolute radius in the variable `v` -/
noncomputable def rad (Λ : ℝ) : ℝ := min 1 (Real.exp Λ / 4)

lemma rad_pos : 0 < rad Λ := by unfold rad; positivity

lemma exp_mem {v : ℂ} (hv : ‖v‖ < rad Λ) : exp v ∈ ball (1 : ℂ) (Real.exp Λ) := by
  have h1 := norm_exp_sub_one_le (hv.le.trans (min_le_left _ _))
  have h2 := hv.trans_le (min_le_right _ _)
  rw [mem_ball_iff_norm]; linarith [Real.exp_pos Λ]

lemma br_lt {s : ℂ} (hs : ‖exp s‖ < rad Λ) : (br s).re < Λ := by
  have h1 := exp_mem hs
  rw [mem_ball_iff_norm, ← exp_br ((hs.trans_le (min_le_left _ _)).trans one_lt_two_pi), norm_exp] at h1
  exact Real.exp_lt_exp.1 h1

lemma c_br (Z : Sat C Λ) {s : ℂ} (hs : ‖exp s‖ < rad Λ) : Z.c (br s) = Z.ψ (exp (exp s)) := by
  rw [Z.c_eq _ (br_lt hs), one_add_exp_br ((hs.trans_le (min_le_left _ _)).trans one_lt_two_pi)]

/-- the visit `u_{j,i}` as a function of `v`, at `c = ψ_H(e^v)` -/
noncomputable def uu (Z : Sat C Λ) (j i : ℕ) (v : ℂ) : ℂ := (f (Z.ψ (exp v)))^[j * Z.n + i] 0

lemma iter_an (Z : Sat C Λ) (m : ℕ) :
    AnalyticOnNhd ℂ (fun p : ℂ × ℂ => (f (Z.ψ (exp p.1)))^[m] p.2) (ball 0 (rad Λ) ×ˢ univ) := by
  induction m with
  | zero => exact analyticOnNhd_snd
  | succ m ih =>
    intro p hp
    have hp1 : ‖p.1‖ < rad Λ := by simpa using hp.1
    have h1 : AnalyticAt ℂ Z.ψ (exp p.1) := Z.ψ_diff.analyticAt (isOpen_ball.mem_nhds (exp_mem hp1))
    have h2 : AnalyticAt ℂ (fun p : ℂ × ℂ => exp p.1) p := analyticAt_fst.cexp
    have h3 : AnalyticAt ℂ (fun p : ℂ × ℂ => Z.ψ (exp p.1)) p := AnalyticAt.comp (g := Z.ψ) h1 h2
    have h4 := ((ih p hp).pow Deg.d).add h3
    refine h4.congr (Eventually.of_forall fun q => ?_)
    simp only [Function.iterate_succ_apply']; rfl

lemma iter_an_comp (Z : Sat C Λ) (m : ℕ) {b : ℂ → ℂ} {v : ℂ} (hv : ‖v‖ < rad Λ) (hb : AnalyticAt ℂ b v) :
    AnalyticAt ℂ (fun v => (f (Z.ψ (exp v)))^[m] (b v)) v :=
  AnalyticAt.comp (g := fun p : ℂ × ℂ => (f (Z.ψ (exp p.1)))^[m] p.2) (f := fun v => (v, b v))
    (iter_an Z m (v, b v) ⟨by simpa using hv, mem_univ _⟩) (analyticAt_id.prod hb)

lemma uu_an (Z : Sat C Λ) (j i : ℕ) {v : ℂ} (hv : ‖v‖ < rad Λ) : AnalyticAt ℂ (uu Z j i) v :=
  iter_an_comp Z _ hv analyticAt_const

/-- `|v| ≤ 2π/J` is small -/
lemma small_v {r : ℝ} (hr : 0 < r) : ∃ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J → ∀ v : ℂ, ‖J * v‖ ≤ 2 * π → ‖v‖ < r := by
  obtain ⟨J₀, hJ₀⟩ := exists_nat_gt (2 * π / r)
  refine ⟨J₀ + 1, by omega, fun J hJ v hv => ?_⟩
  have h1 : (J₀ : ℝ) < J := by exact_mod_cast hJ
  have h2 := hJ₀.trans h1
  rw [div_lt_iff₀ hr] at h2
  rw [norm_mul, Complex.norm_natCast] at hv
  have : (0 : ℝ) < J := (Nat.cast_nonneg _).trans_lt h1
  by_contra! h; nlinarith

/-- the logarithm of `v` on the circle or annulus -/
lemma log_mem {J : ℕ} (hJ : 0 < J) {a₀ A : ℝ} (ha₀ : 0 < a₀) {v : ℂ} (h1 : a₀ ≤ ‖J * v‖) (h2 : ‖J * v‖ ≤ A) :
    v ≠ 0 ∧ exp (Complex.log v) = v ∧ Complex.log v + Real.log J ∈ ann a₀ A := by
  have hv : v ≠ 0 := by rintro rfl; simp at h1; linarith
  exact ⟨hv, exp_log hv, by rw [Passage.log_natMul hJ hv]; exact log_mem_ann ha₀ h1 h2⟩

/-- **Lemma 16.4** of [Jas26b]: coarse bounds through the root. `C_ε` depends on `ε` only (and on `C`, `Λ`). -/
theorem lemma_16_4 (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) :
    ∃ k₀ J₀ : ℕ, ∃ Cε : ℝ, ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ J : ℕ, J₀ ≤ J → ∀ v : ℂ, ‖J * v‖ ≤ 2 * π - ε →
      InjOn (fun l : ℕ => (f (Z.ψ (exp v)))^[l] 0) (Iic (J * Z.n)) ∧
        ∀ g, HasGreen (Z.ψ (exp v)) 0 g → g ≤ Cε * (Deg.d : ℝ) ^ (-(J * Z.n : ℝ)) := by
  set A := 2 * π - ε with hA
  have hA0 : 0 < A := by linarith
  have hA2 : A < 2 * π := by linarith
  set a₀ := Real.exp Λ / 4 with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  obtain ⟨k₁, J₁, h1⟩ := distinct_annulus (hReal := hReal) (C := C) (Λ := Λ) hC hS (ann_compact a₀ A) (ann_cover hA0 hA2)
  obtain ⟨k₂, J₂, h2⟩ := prop_16_3 (hReal := hReal) (C := C) (Λ := Λ) hC hS (ann_compact A A) (ann_cover hA0 hA2) one_pos le_rfl one_pos
  obtain ⟨B, hB⟩ := ((ann_compact A A).image_of_continuousOn
    (Passage.X_contOn.mono (ann_cover hA0 hA2))).isBounded.exists_norm_le
  obtain ⟨J₃, hJ₃, h3⟩ := small_v (rad_pos (Λ := Λ))
  set R := 5 + 10 * (|B| + 1) with hR
  have hR3 : 3 ≤ R := by have := abs_nonneg B; linarith
  refine ⟨max k₁ k₂, max J₁ (max J₂ J₃), Real.log (4 * R), fun Z hk J hJ v hv => ⟨?_, fun g hg => ?_⟩⟩
  all_goals
    simp only [max_le_iff] at hk hJ
    have hJ1 : 1 ≤ J := hJ₃.trans hJ.2.2
    have hvr : ∀ v : ℂ, ‖J * v‖ ≤ A → ‖v‖ < rad Λ := fun v hv => h3 J hJ.2.2 v (hv.trans hA2.le)
  · rcases le_total ‖J * v‖ a₀ with h | h
    · refine Z.cor_4_2a J hJ1 _ ?_
      have h4 := norm_exp_sub_one_le ((hvr v hv).le.trans (min_le_left _ _))
      rw [norm_mul, Complex.norm_natCast] at h
      have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) J)
      linarith [Real.exp_pos Λ]
    · obtain ⟨hv0, h4, h5⟩ := log_mem hJ1 ha₀0 h hv
      have h6 := h1 Z hk.1 J hJ.1 _ h5
      rw [add_sub_cancel_right, c_br Z (by rw [h4]; exact hvr v hv), h4] at h6
      exact h6
  · -- the height
    have hcirc : ∀ v : ℂ, ‖J * v‖ = A → ‖uu Z J 0 v‖ ≤ R := by
      intro v hv
      obtain ⟨hv0, h4, h5⟩ := log_mem hJ1 hA0 hv.ge hv.le
      have h6 := h2 Z hk.2 J hJ.2.1 _ h5 J (by simp) le_rfl 0 (Nat.zero_le _)
      have h7 := (hB _ (mem_image_of_mem X h5)).trans (le_abs_self B)
      have hr : ‖exp (Complex.log v)‖ < rad Λ := by rw [h4]; exact hvr v hv.le
      have hs := br_lt hr
      set s := br (Complex.log v)
      have h8 : ‖vis Z.toCyc J 0 s‖ ≤ |B| + 1 := by
        have := norm_add_le (vis Z.toCyc J 0 s - X (Complex.log v + Real.log J)) (X (Complex.log v + Real.log J))
        rw [sub_add_cancel] at this; linarith
      have hδ := Cyc.δ_ne (Z := Z.toCyc) hs ((0 : ℕ) : ℤ)
      have h9 : uu Z J 0 v = Z.w ((0 : ℕ) : ℤ) s + Z.δ ((0 : ℕ) : ℤ) s * vis Z.toCyc J 0 s := by
        rw [vis, mul_div_cancel₀ _ hδ, add_sub_cancel, c_br Z hr, h4]; rfl
      have h10 : ‖Z.δ ((0 : ℕ) : ℤ) s‖ ≤ 10 := (norm_sub_le _ _).trans (by linarith [w_le Z hs (((0 : ℕ) : ℤ) + Z.h), w_le Z hs ((0 : ℕ) : ℤ)])
      rw [h9]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have := mul_le_mul h10 h8 (norm_nonneg _) (by norm_num)
      linarith [w_le Z hs ((0 : ℕ) : ℤ)]
    have hJr : (0 : ℝ) < J := by exact_mod_cast hJ1
    have hn : ∀ v : ℂ, ‖(J : ℂ) * v‖ = J * ‖v‖ := fun v => by rw [norm_mul, Complex.norm_natCast]
    have h4 : ‖uu Z J 0 v‖ ≤ R := by
      refine maxp (A := A / J) (by positivity) (fun v hv => ?_) (fun v hv => ?_) ?_
      · rw [le_div_iff₀ hJr] at hv
        exact (uu_an Z J 0 (hvr v (by rw [hn]; linarith))).differentiableAt
      · refine hcirc v ?_
        rw [hn, hv, mul_div_cancel₀ _ hJr.ne']
      · rw [le_div_iff₀ hJr]; rw [hn] at hv; linarith
    have h5 := green_bound (Z.c_le _ (exp_mem (hvr v hv))) hR3 (N := J * Z.n) h4 hg
    push_cast at h5
    exact h5

end

/-! ## The hypotheses of the passage estimates -/

/-- The phase after `i` in the direction of `h`: `i' ≡ i + h (mod n)`, `0 ≤ i' < n`. -/
def nx {C Λ : ℝ} (Z : Sat C Λ) (i : ℕ) : ℕ := (i + Z.h) % Z.n

/-- The data of Section 16.5 for the component `Z` in the phase `i`. For `i = 0` it is the phase of the critical
point; the other phases give Proposition 16.5 for all phases. -/
noncomputable def comp {C Λ : ℝ} (p : Σ Z : Sat C Λ, Fin Z.n) : Passage.Comp where
  k := p.1.k
  F := fun v => (f (p.1.ψ (exp v)))^[p.1.n]
  z0 := fun v => (f (p.1.ψ (exp v)))^[p.2] 0
  zh := fun v => (f (p.1.ψ (exp v)))^[nx p.1 p.2] 0
  w0 := fun s => p.1.w (p.2 : ℕ) (br s)
  wh := fun s => p.1.w ((p.2 : ℕ) + p.1.h) (br s)
  w2h := fun s => p.1.w ((p.2 : ℕ) + p.1.h + p.1.h) (br s)

section
variable {C Λ : ℝ}

lemma nx_lt (Z : Sat C Λ) (i : ℕ) : nx Z i < Z.n := Nat.mod_lt _ Z.n_pos

lemma nx_dvd (Z : Sat C Λ) (i : ℕ) : (Z.n : ℤ) ∣ (i + Z.h : ℤ) - (nx Z i : ℕ) := by
  unfold nx; push_cast; exact Int.dvd_self_sub_emod

lemma nx_ne (Z : Sat C Λ) {i : ℕ} : nx Z i ≠ i := fun h => by
  have h1 := nx_dvd Z i
  rw [h, add_sub_cancel_left] at h1
  exact Cyc.not_dvd_h Z.toCyc h1

lemma iter_visit (Z : Sat C Λ) (j i : ℕ) (v : ℂ) :
    ((f (Z.ψ (exp v)))^[Z.n])^[j] ((f (Z.ψ (exp v)))^[i] 0) = uu Z j i v := by
  rw [← Function.iterate_mul, ← Function.iterate_add_apply, uu, mul_comm]

lemma comp_u (p : Σ Z : Sat C Λ, Fin Z.n) (j : ℕ) (v : ℂ) : (comp p).u j v = uu p.1 j p.2 v := iter_visit _ _ _ _
lemma comp_uh (p : Σ Z : Sat C Λ, Fin Z.n) (j : ℕ) (v : ℂ) : (comp p).uh j v = uu p.1 j (nx p.1 p.2) v :=
  iter_visit _ _ _ _
lemma comp_e (p : Σ Z : Sat C Λ, Fin Z.n) (j : ℕ) (v : ℂ) :
    (comp p).e j v = uu p.1 j (nx p.1 p.2) v - uu p.1 j p.2 v := by rw [Passage.Comp.e, comp_u, comp_uh]
lemma comp_d0 (p : Σ Z : Sat C Λ, Fin Z.n) (s : ℂ) : (comp p).d0 s = p.1.δ (p.2 : ℕ) (br s) := rfl
lemma comp_dh (p : Σ Z : Sat C Λ, Fin Z.n) (s : ℂ) : (comp p).dh s = p.1.δ ((p.2 : ℕ) + p.1.h) (br s) := rfl

lemma comp_V0 (p : Σ Z : Sat C Λ, Fin Z.n) {s : ℂ} (hs : ‖exp s‖ < rad Λ) (x : ℂ) :
    (comp p).V0 s x = p.1.V (p.2 : ℕ) (br s) x := by
  have h1 := (hs.trans_le (min_le_left _ _)).trans one_lt_two_pi
  have hδ := Cyc.δ_ne (Z := p.1.toCyc) (br_lt hs) (p.2 : ℕ)
  have he := exp_ne_zero (br s)
  rw [Passage.Comp.V0, comp_d0, ← exp_br h1, Cyc.V, Cyc.ret_n, c_br _ hs]
  simp only [comp]
  field_simp; ring

/-- the directed coordinate of a visit -/
lemma vis_uu (Z : Sat C Λ) {s : ℂ} (hs : ‖exp s‖ < rad Λ) (j i : ℕ) :
    vis Z.toCyc j i (br s) = (uu Z j i (exp s) - Z.w (i : ℕ) (br s)) / Z.δ (i : ℕ) (br s) := by
  rw [vis, c_br Z hs]; rfl

/-- cutoffs in terms of `v` -/
lemma eventually_v {p : Cyc C Λ × ℂ × ℤ → Prop} (h : ∀ᶠ x in lim C Λ, p x) :
    ∃ k₀ : ℕ, ∃ η : ℝ, 0 < η ∧ η < rad Λ ∧ ∀ (Z : Cyc C Λ), k₀ ≤ Z.k → ∀ s : ℂ, ‖exp s‖ ≤ η → ∀ i : ℤ, p (Z, br s, i) := by
  obtain ⟨N, r, h⟩ := Cyc.eventually_lim.1 h
  have hr := rad_pos (Λ := Λ)
  refine ⟨N, min (rad Λ / 2) (Real.exp r / 4), by positivity, (min_le_left _ _).trans_lt (by linarith),
    fun Z hk s hs i => h Z _ i hk ?_⟩
  have h1 : ‖exp s‖ ≤ 1 := hs.trans ((min_le_left _ _).trans (by
    have : rad Λ ≤ 1 := min_le_left _ _
    linarith))
  have h2 := hs.trans (min_le_right _ _)
  rw [norm_exp] at h2
  refine (br_re h1).trans_lt ?_
  rw [← Real.exp_lt_exp, Real.exp_add, Real.exp_log two_pos]; linarith [Real.exp_pos r]

/-- **The hypotheses of Sections 16.5 and 16.6 hold** for the family of all satellite components and all phases, with
absolute constants (they depend on `C` and `Λ` only). -/
theorem passageHyp (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) :
    Passage.PassageHyp (comp : (Σ Z : Sat C Λ, Fin Z.n) → Passage.Comp) (rad Λ) where
  r_pos := rad_pos
  analytic := fun p => iter_an p.1 _
  analytic_z0 := fun p v hv => iter_an_comp p.1 _ (by simpa using hv) analyticAt_const
  analytic_zh := fun p v hv => iter_an_comp p.1 _ (by simpa using hv) analyticAt_const
  fixed := fun p s hs => by
    have := Cyc.iter_w (Z := p.1.toCyc) (br_lt hs) (p.2 : ℕ) p.1.n
    rw [p.1.per, c_br _ hs] at this
    exact this
  mult := fun p s hs => by
    have := (p.1.mult (p.2 : ℕ) _ (br_lt hs)).deriv
    rw [one_add_exp_br ((hs.trans_le (min_le_left _ _)).trans one_lt_two_pi), c_br _ hs] at this
    exact this
  d0_ne := fun p s hs => Cyc.δ_ne (Z := p.1.toCyc) (br_lt hs) _
  lemma_16_4 := fun ε hε hε' => by
    obtain ⟨k₀, J₀, Cε, h⟩ := lemma_16_4 (hReal := hReal) (C := C) (Λ := Λ) hC hS (half_pos hε) (by linarith)
    obtain ⟨J₁, hJ₁⟩ := exists_nat_gt (4 * π / ε)
    refine ⟨k₀, max J₀ (J₁ + 1), fun p hk J hJ v hv => ?_⟩
    have hJ1 : (J₁ : ℝ) < J := by exact_mod_cast (le_max_right _ _).trans hJ
    have h1 := hJ₁.trans hJ1
    rw [div_lt_iff₀ hε] at h1
    have hJ0 : (0 : ℝ) < J := (Nat.cast_nonneg _).trans_lt hJ1
    rw [norm_mul, Complex.norm_natCast] at hv
    have h2 : ‖v‖ ≤ ε / 2 := by
      by_contra! h; nlinarith
    have h3 := (h p.1 hk (J + 1) (((le_max_left _ _).trans hJ).trans (Nat.le_succ J)) v (by
      rw [norm_mul, Complex.norm_natCast]; push_cast; linarith)).1
    rw [comp_e, sub_ne_zero]
    intro h4
    have hi := p.2.2
    have h5 := h3 (show J * p.1.n + nx p.1 p.2 ∈ Iic ((J + 1) * p.1.n) by
      rw [mem_Iic, add_mul, one_mul]; exact Nat.add_le_add_left (nx_lt _ _).le _)
      (show J * p.1.n + p.2 ∈ Iic ((J + 1) * p.1.n) by
        rw [mem_Iic, add_mul, one_mul]; exact Nat.add_le_add_left hi.le _) h4
    exact nx_ne p.1 (Nat.add_left_cancel h5)
  prop_15_5b := fun δ hδ => by
    obtain ⟨k₀, η, hη, -, h⟩ := eventually_v ((Metric.tendsto_nhds.1 (Cyc.ratio_tendsto (C := C) (Λ := Λ) hC hS)) δ hδ)
    refine ⟨k₀, η, hη, fun p hk s hs => ?_⟩
    have := h p.1.toCyc hk s hs (p.2 : ℕ)
    rw [dist_eq_norm] at this
    exact this.le
  prop_15_6a := fun A δ hδ => by
    obtain ⟨k₀, η, hη, hη', h⟩ := eventually_v (Cyc.prop_15_6_a (C := C) (Λ := Λ) hC hS (A := max A 1) (le_max_right _ _) hδ)
    refine ⟨k₀, η, hη, fun p hk s hs x hx => ?_⟩
    rw [comp_V0 p (hs.trans_lt hη')]
    exact (h p.1.toCyc hk s hs (p.2 : ℕ) x (hx.trans (le_max_left _ _))).1
  prop_16_3 := fun K hK hKc r' hr' hr1 δ hδ => by
    obtain ⟨k₀, J₀, h⟩ := prop_16_3 (hReal := hReal) (C := C) (Λ := Λ) hC hS hK hKc hr' hr1 hδ
    obtain ⟨J₁, hJ₁, h1⟩ := small_v (rad_pos (Λ := Λ))
    refine ⟨k₀, max J₀ J₁, fun p hk J hJ s hs j hj hjJ => ?_⟩
    have hJ1 : 1 ≤ J := hJ₁.trans ((le_max_right _ _).trans hJ)
    have hsr : ‖exp s‖ < rad Λ := h1 J ((le_max_right _ _).trans hJ) _ (by
      have h2 := Passage.norm_exp_lt (hKc hs)
      have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ1
      rw [exp_add, ← ofReal_exp, Real.exp_log hJ0, mul_comm, ofReal_natCast] at h2
      exact h2.le)
    have h2 := h p.1 hk J ((le_max_left _ _).trans hJ) s hs j hj hjJ
    refine ⟨?_, ?_⟩
    · have h3 := h2 p.2 p.2.2.le
      rw [vis_uu _ hsr] at h3
      rw [comp_u]; exact h3
    · have h3 := h2 (nx p.1 p.2) (nx_lt _ _).le
      rw [vis_uu _ hsr] at h3
      have hd := nx_dvd p.1 p.2
      rw [comp_uh, comp_dh, Cyc.δ_congr hd]
      change ‖(_ - p.1.w ((p.2 : ℕ) + p.1.h) (br s)) / _ - _‖ ≤ δ
      rw [Cyc.w_congr hd]; exact h3

/-- The same for the phase of the critical point only: the family of all `Sat C Λ`. -/
theorem passageHyp_zero (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) :
    Passage.PassageHyp (fun Z : Sat C Λ => comp ⟨Z, 0, Z.n_pos⟩) (rad Λ) := by
  have H := passageHyp (hReal := hReal) (C := C) (Λ := Λ) hC hS
  exact ⟨H.r_pos, fun _ => H.analytic _, fun _ => H.analytic_z0 _, fun _ => H.analytic_zh _, fun _ => H.fixed _,
    fun _ => H.mult _, fun _ => H.d0_ne _, fun ε h h' => (H.lemma_16_4 ε h h').imp fun _ h => h.imp fun _ h _ => h _,
    fun δ h => (H.prop_15_5b δ h).imp fun _ h => h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩,
    fun A δ h => (H.prop_15_6a A δ h).imp fun _ h => h.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩,
    fun K h1 h2 r h3 h4 δ h5 => (H.prop_16_3 K h1 h2 r h3 h4 δ h5).imp fun _ h => h.imp fun _ h _ => h _⟩

end

/-! ## Proposition 16.5 in all phases -/

section
variable {C Λ : ℝ}

/-- the unit `e_{j,i} = u_{j,i'} - u_{j,i}`, `i' ≡ i + h (mod n)`, of the chart at the turn `j` in the phase `i` -/
noncomputable def ee (Z : Sat C Λ) (j i : ℕ) (v : ℂ) : ℂ := uu Z j (nx Z i) v - uu Z j i v

/-- the return `F` in the chart `z = u_{J,i} + e_{J,i} x` at the turn `J` in the phase `i` -/
noncomputable def rc (Z : Sat C Λ) (J i : ℕ) (v x : ℂ) : ℂ :=
  ((f (Z.ψ (exp v)))^[Z.n] (uu Z J i v + ee Z J i v * x) - uu Z J i v) / ee Z J i v

/-- the map `f^{i₁-i}` in the charts at the turn `J` in the phases `i` and `i₁` -/
noncomputable def pc (Z : Sat C Λ) (J i i₁ : ℕ) (v x : ℂ) : ℂ :=
  ((f (Z.ψ (exp v)))^[i₁ - i] (uu Z J i v + ee Z J i v * x) - uu Z J i₁ v) / ee Z J i₁ v

lemma ee_an (Z : Sat C Λ) (j i : ℕ) {v : ℂ} (hv : ‖v‖ < rad Λ) : AnalyticAt ℂ (ee Z j i) v :=
  (uu_an Z j _ hv).sub (uu_an Z j i hv)

lemma iter_entire (c : ℂ) (m : ℕ) : Differentiable ℂ (f c)^[m] := fun z => (GeneralMultibrot.UnboundedNearRoot.hasDerivAt_iterate m c z).differentiableAt

lemma rc_entire (Z : Sat C Λ) (J i : ℕ) (v : ℂ) : Differentiable ℂ (rc Z J i v) := by
  have h := (iter_entire (Z.ψ (exp v)) Z.n).comp (by fun_prop : Differentiable ℂ fun x => uu Z J i v + ee Z J i v * x)
  exact (h.sub_const _).div_const _

lemma pc_entire (Z : Sat C Λ) (J i i₁ : ℕ) (v : ℂ) : Differentiable ℂ (pc Z J i i₁ v) := by
  have h := (iter_entire (Z.ψ (exp v)) (i₁ - i)).comp
    (by fun_prop : Differentiable ℂ fun x => uu Z J i v + ee Z J i v * x)
  exact (h.sub_const _).div_const _

lemma g_entire (a : ℂ) : Differentiable ℂ (g a) := by unfold g; fun_prop

/-- **Proposition 16.5(a)** of [Jas26b], formula (16.2), in every phase, with the derivatives of (c) -/
theorem prop_16_5_a (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ J : ℕ, J₀ ≤ J → ∀ v : ℂ, ‖J * v‖ ≤ 2 * π - ε → ∀ i < Z.n,
      ‖v‖ < rad Λ ∧ ee Z J i v ≠ 0 ∧ ∀ x : ℂ, ‖x‖ ≤ R → ‖J * (rc Z J i v x - x) - g (J * v) x‖ ≤ δ ∧
        ‖J * (deriv (rc Z J i v) x - 1) - deriv (g (J * v)) x‖ ≤ δ := by
  obtain ⟨k₀, J₀, hJ₀, h⟩ := Passage.prop_16_5a (passageHyp (hReal := hReal) (C := C) (Λ := Λ) hC hS) hε hε' (R + 1) hδ
  refine ⟨k₀, J₀, hJ₀, fun Z hk J hJ v hv i hi => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h ⟨Z, i, hi⟩ hk J hJ v hv
  rw [comp_e] at h2
  have h4 : ∀ x : ℂ, ‖x‖ ≤ R + 1 → ‖J * (rc Z J i v x - x) - g (J * v) x‖ ≤ δ := fun x hx => by
    have h5 := h3 x hx
    rw [Passage.Comp.D, Passage.Comp.ch, comp_u, comp_e] at h5
    have h6 : rc Z J i v x - x = ((f (Z.ψ (exp v)))^[Z.n] (uu Z J i v + ee Z J i v * x)
        - (uu Z J i v + ee Z J i v * x)) / ee Z J i v := by
      have h7 : ee Z J i v ≠ 0 := h2
      rw [rc]; field_simp; ring
    rw [h6]; exact h5
  refine ⟨h1, h2, fun x hx => ⟨h4 x (by linarith), ?_⟩⟩
  have hd1 := rc_entire Z J i v
  have hd2 := g_entire (J * v)
  have h5 := (GeneralMultibrot.UnboundedNearRoot.lip (h := fun x => J * (rc Z J i v x - x) - g (J * v) x)
    (((hd1.sub differentiable_id).const_mul _).sub hd2) h4).1 x hx
  have h6 : HasDerivAt (fun x => J * (rc Z J i v x - x) - g (J * v) x)
      (J * (deriv (rc Z J i v) x - 1) - deriv (g (J * v)) x) x :=
    (((hd1 x).hasDerivAt.sub (hasDerivAt_id' x)).const_mul _).sub (hd2 x).hasDerivAt
  rwa [h6.deriv] at h5

/-- the positions of the visits and the units on the circle `|Jv| = A` -/
lemma on_circle (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {A : ℝ} (hA0 : 0 < A) (hA : A < 2 * π) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ k₀ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ J : ℕ, J₀ ≤ J → ∀ v : ℂ, ‖J * v‖ = A →
      ∃ s : ℂ, exp s = v ∧ ‖v‖ < rad Λ ∧ s + Real.log J ∈ ann A A ∧ ∀ i < Z.n, ∀ j : ℕ, r * J ≤ j → j ≤ J →
        ‖ee Z j i v / Z.δ (i : ℕ) (br s) - 1‖ ≤ δ ∧ ‖vis Z.toCyc j i (br s) - X (s + Real.log j)‖ ≤ δ := by
  obtain ⟨k₀, J₀, h⟩ := Passage.e_div_d0 (passageHyp (hReal := hReal) (C := C) (Λ := Λ) hC hS) (ann_compact A A) (ann_cover hA0 hA) hr hr1 hδ
  obtain ⟨J₁, hJ₁, h1⟩ := small_v (rad_pos (Λ := Λ))
  refine ⟨k₀, max J₀ J₁, hJ₁.trans (le_max_right _ _), fun Z hk J hJ v hv => ?_⟩
  have hJ1 : 1 ≤ J := hJ₁.trans ((le_max_right _ _).trans hJ)
  obtain ⟨-, h2, h3⟩ := log_mem hJ1 hA0 hv.ge hv.le
  have h4 := h1 J ((le_max_right _ _).trans hJ) v (by rw [hv]; exact hA.le)
  refine ⟨Complex.log v, h2, h4, h3, fun i hi j hj hjJ => ?_⟩
  have h5 := h ⟨Z, i, hi⟩ hk J ((le_max_left _ _).trans hJ) _ h3 j hj hjJ
  rw [comp_e, comp_u, h2] at h5
  rw [vis_uu Z (by rw [h2]; exact h4), h2]
  exact h5

/-- **Proposition 16.5(b)** of [Jas26b], with the derivatives of (c) -/
theorem prop_16_5_b (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ J₀ : ℕ, ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ J : ℕ, J₀ ≤ J → ∀ v : ℂ, ‖J * v‖ ≤ 2 * π - ε → ∀ i i₁ : ℕ, i < i₁ →
      i₁ < Z.n → ∀ x : ℂ, ‖x‖ ≤ R → ‖pc Z J i i₁ v x - x‖ ≤ δ ∧ ‖deriv (pc Z J i i₁ v) x - 1‖ ≤ δ := by
  set A := 2 * π - ε with hA
  have hA0 : 0 < A := by linarith
  have hA2 : A < 2 * π := by linarith
  set R' := |R| + 1 with hR'
  have hR0 : 0 < R' := by positivity
  set δ₁ := min (1 / 2) (δ / (2 * (3 + 2 * R'))) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁1 : δ₁ ≤ 1 / 2 := min_le_left _ _
  have hδ₁2 : δ₁ * (2 * (3 + 2 * R')) ≤ δ := by
    have := min_le_right (1 / 2) (δ / (2 * (3 + 2 * R')))
    rwa [← hδ₁, le_div_iff₀ (by positivity)] at this
  obtain ⟨B, hB⟩ := ((ann_compact A A).image_of_continuousOn
    (Passage.X_contOn.mono (ann_cover hA0 hA2))).isBounded.exists_norm_le
  obtain ⟨k₁, J₁, hJ₁, h1⟩ := on_circle (hReal := hReal) (C := C) (Λ := Λ) hC hS hA0 hA2 one_pos le_rfl hδ₁0
  obtain ⟨k₂, η, hη, hη', h2⟩ := eventually_v (Cyc.prop_15_5_a (C := C) (Λ := Λ) hC hS (A := |B| + 1 + 2 * R')
    (by linarith [abs_nonneg B]) hδ₁0)
  obtain ⟨J₂, hJ₂, h3⟩ := small_v hη
  obtain ⟨k₃, J₃, hJ₃, h4⟩ := prop_16_5_a (hReal := hReal) (C := C) (Λ := Λ) hC hS hε hε' 0 one_pos
  refine ⟨max k₁ (max k₂ k₃), max J₁ (max J₂ J₃), fun Z hk J hJ v hv i i₁ hi hi₁ => ?_⟩
  simp only [max_le_iff] at hk hJ
  have hJ1 : 1 ≤ J := hJ₁.trans hJ.1
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hn : ∀ v : ℂ, ‖(J : ℂ) * v‖ = J * ‖v‖ := fun v => by rw [norm_mul, Complex.norm_natCast]
  have hin : i < Z.n := hi.trans hi₁
  have hcirc : ∀ v : ℂ, ‖J * v‖ = A → ∀ x : ℂ, ‖x‖ ≤ R' → ‖pc Z J i i₁ v x - x‖ ≤ δ := by
    intro v hv x hx
    obtain ⟨s, hs, hvr, hK, h5⟩ := h1 Z hk.1 J hJ.1 v hv
    obtain ⟨a1, a2⟩ := h5 i hin J (by simp) le_rfl
    obtain ⟨b1, b2⟩ := h5 i₁ hi₁ J (by simp) le_rfl
    have hsr : ‖exp s‖ < rad Λ := by rw [hs]; exact hvr
    have hsΛ := br_lt hsr
    have h6 := h2 Z.toCyc hk.2.1 s (by rw [hs]; exact (h3 J hJ.2.1 v (by rw [hv]; exact hA2.le)).le) (i : ℕ) (i₁ - i)
      (show i₁ - i ≤ Z.n by omega)
    have h7 := (hB _ (mem_image_of_mem X hK)).trans (le_abs_self B)
    have hδi := Cyc.δ_ne (Z := Z.toCyc) hsΛ (i : ℕ)
    have hδi₁ := Cyc.δ_ne (Z := Z.toCyc) hsΛ (i₁ : ℕ)
    set y := vis Z.toCyc J i (br s) with hy
    set y₁ := vis Z.toCyc J i₁ (br s) with hy₁
    set ρ := ee Z J i v / Z.δ (i : ℕ) (br s) with hρ
    set ρ₁ := ee Z J i₁ v / Z.δ (i₁ : ℕ) (br s) with hρ₁
    have hρn : ‖ρ‖ ≤ 2 := by
      have := norm_le_norm_add_norm_sub' ρ 1
      rw [norm_one] at this; linarith
    have hρ₁n : 1 / 2 ≤ ‖ρ₁‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - ρ₁)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
    have hρ₁0 : ρ₁ ≠ 0 := fun h => by rw [h, norm_zero] at hρ₁n; linarith
    have hYn : ‖y + ρ * x‖ ≤ |B| + 1 + 2 * R' := by
      have e1 := norm_add_le (y - X (s + Real.log J)) (X (s + Real.log J))
      rw [sub_add_cancel] at e1
      have e2 : ‖ρ * x‖ ≤ 2 * R' := by rw [norm_mul]; gcongr
      linarith [norm_add_le y (ρ * x)]
    have h8 := h6.2.2 _ hYn
    simp only at h8
    set z := Z.ret (i : ℕ) (i₁ - i) (br s) (y + ρ * x) with hz
    have hu : uu Z J i v = Z.w (i : ℕ) (br s) + Z.δ (i : ℕ) (br s) * y := by
      rw [hy, vis_uu Z hsr, hs, mul_div_cancel₀ _ hδi]; ring
    have hu₁ : uu Z J i₁ v = Z.w (i₁ : ℕ) (br s) + Z.δ (i₁ : ℕ) (br s) * y₁ := by
      rw [hy₁, vis_uu Z hsr, hs, mul_div_cancel₀ _ hδi₁]; ring
    have he : ee Z J i v = Z.δ (i : ℕ) (br s) * ρ := by rw [hρ, mul_div_cancel₀ _ hδi]
    have he₁ : ee Z J i₁ v = Z.δ (i₁ : ℕ) (br s) * ρ₁ := by rw [hρ₁, mul_div_cancel₀ _ hδi₁]
    have h9 : pc Z J i i₁ v x = (z - y₁) / ρ₁ := by
      have h10 := Cyc.phys (Z := Z.toCyc) hsΛ (i : ℕ) (i₁ - i) (y + ρ * x)
      rw [show ((i : ℕ) : ℤ) + ((i₁ - i : ℕ) : ℤ) = (i₁ : ℕ) by omega, c_br Z hsr, hs] at h10
      rw [pc, hu, he, show Z.w (i : ℕ) (br s) + Z.δ (i : ℕ) (br s) * y + Z.δ (i : ℕ) (br s) * ρ * x
        = Z.w (i : ℕ) (br s) + Z.δ (i : ℕ) (br s) * (y + ρ * x) by ring, ← h10, hu₁, he₁]
      field_simp; ring
    have h10 : pc Z J i i₁ v x - x = ((z - (y + ρ * x)) + (y - X (s + Real.log J)) - (y₁ - X (s + Real.log J))
        + (ρ - 1) * x - (ρ₁ - 1) * x) / ρ₁ := by rw [h9]; field_simp; ring
    rw [h10, norm_div, div_le_iff₀ (by linarith)]
    have e1 : ‖(ρ - 1) * x‖ ≤ δ₁ * R' := by rw [norm_mul]; gcongr
    have e2 : ‖(ρ₁ - 1) * x‖ ≤ δ₁ * R' := by rw [norm_mul]; gcongr
    have e3 := norm_sub_le ((z - (y + ρ * x)) + (y - X (s + Real.log J)) - (y₁ - X (s + Real.log J)) + (ρ - 1) * x)
      ((ρ₁ - 1) * x)
    have e4 := norm_add_le ((z - (y + ρ * x)) + (y - X (s + Real.log J)) - (y₁ - X (s + Real.log J))) ((ρ - 1) * x)
    have e5 := norm_sub_le ((z - (y + ρ * x)) + (y - X (s + Real.log J))) (y₁ - X (s + Real.log J))
    have e6 := norm_add_le (z - (y + ρ * x)) (y - X (s + Real.log J))
    have e7 : δ * (1 / 2) ≤ δ * ‖ρ₁‖ := by gcongr
    linarith
  have hall : ∀ x : ℂ, ‖x‖ ≤ R' → ‖pc Z J i i₁ v x - x‖ ≤ δ := by
    intro x hx
    refine maxp (G := fun v => pc Z J i i₁ v x - x) (A := A / J) (by positivity) (fun v hv => ?_) (fun v hv => ?_) ?_
    · rw [le_div_iff₀ hJr] at hv
      have hv' : ‖J * v‖ ≤ A := by rw [hn]; linarith
      obtain ⟨hvr, he, -⟩ := h4 Z hk.2.2 J hJ.2.2 v hv' i₁ hi₁
      have a1 := iter_an_comp Z (i₁ - i) hvr ((uu_an Z J i hvr).add ((ee_an Z J i hvr).mul (analyticAt_const (v := x))))
      exact (((a1.sub (uu_an Z J i₁ hvr)).div (ee_an Z J i₁ hvr) he).sub analyticAt_const).differentiableAt
    · exact hcirc v (by rw [hn, hv, mul_div_cancel₀ _ hJr.ne']) x hx
    · rw [le_div_iff₀ hJr]; rw [hn] at hv; linarith
  intro x hx
  have hx' : ‖x‖ ≤ |R| := hx.trans (le_abs_self R)
  refine ⟨hall x (by linarith), ?_⟩
  have hd := pc_entire Z J i i₁ v
  have h5 := (GeneralMultibrot.UnboundedNearRoot.lip (h := fun x => pc Z J i i₁ v x - x) (hd.sub differentiable_id) hall).1 x hx'
  have h6 : HasDerivAt (fun x => pc Z J i i₁ v x - x) (deriv (pc Z J i i₁ v) x - 1) x :=
    (hd x).hasDerivAt.sub (hasDerivAt_id' x)
  rwa [h6.deriv] at h5

/-- **Proposition 16.5(c)** of [Jas26b], last sentence: `u_{J+1,i}` has the coordinate `O_ε(1/J)` in the chart at the
turn `J`, and `e_{J+1,i}/e_{J,i} = 1 + O_ε(1/J)`. -/
theorem prop_16_5_c (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) :
    ∃ k₀ J₀ : ℕ, ∃ Cε : ℝ, ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ J : ℕ, J₀ ≤ J → ∀ v : ℂ, ‖J * v‖ ≤ 2 * π - ε → ∀ i < Z.n,
      ‖(uu Z (J + 1) i v - uu Z J i v) / ee Z J i v‖ ≤ Cε / J ∧ ‖ee Z (J + 1) i v / ee Z J i v - 1‖ ≤ Cε / J := by
  obtain ⟨k₀, J₀, hJ₀, h⟩ := prop_16_5_a (hReal := hReal) (C := C) (Λ := Λ) hC hS hε hε' 1 one_pos
  have hgc : ContinuousOn (fun p : ℂ × ℂ => g p.1 p.2) (closedBall 0 (2 * π - ε) ×ˢ closedBall 0 1) := by
    have h1 : ContinuousOn (fun p : ℂ × ℂ => Passage.kap p.1) (closedBall 0 (2 * π - ε) ×ˢ closedBall 0 1) :=
      (Passage.kap_diffOn.continuousOn.mono (closedBall_subset_ball (by linarith))).comp continuousOn_fst fun p hp => hp.1
    unfold g
    exact ((h1.mul (by fun_prop)).sub continuousOn_fst).div_const _
  obtain ⟨B, hB⟩ := (((isCompact_closedBall (0 : ℂ) (2 * π - ε)).prod
    (isCompact_closedBall (0 : ℂ) 1)).image_of_continuousOn hgc).isBounded.exists_norm_le
  refine ⟨k₀, J₀, 2 * (B + 1), fun Z hk J hJ v hv i hi => ?_⟩
  obtain ⟨hvr, he, h1⟩ := h Z hk J hJ v hv i hi
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ₀.trans hJ
  have hb : ∀ x : ℂ, ‖x‖ ≤ 1 → ‖rc Z J i v x - x‖ ≤ (B + 1) / J := fun x hx => by
    have h2 := (h1 x hx).1
    have h3 := hB _ (mem_image_of_mem _ (show ((J : ℂ) * v, x) ∈ closedBall (0 : ℂ) (2 * π - ε) ×ˢ closedBall (0 : ℂ) 1
      from ⟨by simpa using hv, by simpa using hx⟩))
    have h4 := norm_add_le (J * (rc Z J i v x - x) - g (J * v) x) (g (J * v) x)
    rw [sub_add_cancel, norm_mul, Complex.norm_natCast] at h4
    simp only at h3
    rw [le_div_iff₀ hJ0]; linarith
  have hstep : ∀ i, (f (Z.ψ (exp v)))^[Z.n] (uu Z J i v) = uu Z (J + 1) i v := fun i => by
    rw [uu, uu, ← Function.iterate_add_apply, show Z.n + (J * Z.n + i) = (J + 1) * Z.n + i by ring]
  have h0 := hb 0 (by simp)
  have h2 := hb 1 (by simp)
  have e0 : rc Z J i v 0 - 0 = (uu Z (J + 1) i v - uu Z J i v) / ee Z J i v := by
    rw [rc, mul_zero, add_zero, sub_zero, hstep]
  have e1 : rc Z J i v 1 = (uu Z (J + 1) (nx Z i) v - uu Z J i v) / ee Z J i v := by
    rw [rc, mul_one, show uu Z J i v + ee Z J i v = uu Z J (nx Z i) v by rw [ee]; ring, hstep]
  have hB1 : 0 ≤ (B + 1) / J := (norm_nonneg _).trans h0
  have hs : 2 * (B + 1) / J = (B + 1) / J + (B + 1) / J := by ring
  refine ⟨by rw [← e0, hs]; linarith, ?_⟩
  have e2 : ee Z (J + 1) i v / ee Z J i v - 1 = (rc Z J i v 1 - 1) - (rc Z J i v 0 - 0) := by
    rw [e0, e1, ee]; ring
  rw [e2, hs]
  exact (norm_sub_le _ _).trans (add_le_add h2 h0)

/-- `X(mv) - X(Jv) = -(1/2πi) log((1-e^{mv})/(1-e^{Jv}))`, with the logarithm that is real at `v = 0`: here
`(1-e^{mv})/(1-e^{Jv}) = (m/J) hq(mv)/hq(Jv)`, and `ell` is the logarithm of `hq` with `ell 0 = 0`. -/
noncomputable def dX (m J : ℕ) (v : ℂ) : ℂ :=
  -(1 / (2 * π * I)) * ((Real.log ((m : ℝ) / J) : ℝ) + ell (m * v) - ell (J * v))

/-- `dX` is the difference of the values of `X` -/
lemma dX_eq {m J : ℕ} (hm : 0 < m) (hJ : 0 < J) (s : ℂ) :
    dX m J (exp s) = X (s + Real.log m) - X (s + Real.log J) := by
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (0 : ℝ) < J := by exact_mod_cast hJ
  unfold dX X
  rw [exp_add, exp_add, ← ofReal_exp, ← ofReal_exp, Real.exp_log h1, Real.exp_log h2, Real.log_div h1.ne' h2.ne',
    ofReal_natCast, ofReal_natCast, mul_comm (exp s), mul_comm (exp s)]
  push_cast; ring

/-- **Proposition 16.5(d)** of [Jas26b], formula (16.3), in every phase (the paper has the phase `0`). -/
theorem prop_16_5_d (hReal : RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 2 * π) {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₀ J₀ : ℕ, 1 ≤ J₀ ∧ ∀ Z : Sat C Λ, k₀ ≤ Z.k → ∀ J : ℕ, J₀ ≤ J → ∀ m : ℕ, θ₁ * J ≤ m → m ≤ θ₂ * J → ∀ v : ℂ,
      (max m J : ℕ) * ‖v‖ ≤ 2 * π - ε → ∀ i < Z.n, ‖(uu Z m i v - uu Z J i v) / ee Z J i v - dX m J v‖ ≤ δ := by
  set A := 2 * π - ε with hA
  have hA0 : 0 < A := by linarith
  have hA2 : A < 2 * π := by linarith
  set r := min 1 (min θ₁ (1 / θ₂)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrθ₁ : r ≤ θ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hrθ₂ : r * θ₂ ≤ 1 := by
    have := (min_le_right 1 (min θ₁ (1 / θ₂))).trans (min_le_right _ _)
    rwa [← hr, le_div_iff₀ hθ₂] at this
  -- the values of `X`
  set K₁ : Set ℂ := (fun p : ℂ × ℝ => p.1 + p.2) '' (ann A A ×ˢ Icc (Real.log r) 0) with hK₁
  have hK₁c : IsCompact K₁ := ((ann_compact A A).prod isCompact_Icc).image (by fun_prop)
  have hK₁s : K₁ ⊆ cover := by
    rintro _ ⟨⟨σ, t⟩, ⟨h1, h2⟩, rfl⟩
    have h3 : σ.re < Real.log (2 * π) := ann_cover hA0 hA2 h1
    show (σ + (t : ℂ)).re < Real.log (2 * π)
    rw [add_re, ofReal_re]; linarith [h2.2]
  obtain ⟨B', hB'⟩ := (hK₁c.image_of_continuousOn (Passage.X_contOn.mono hK₁s)).isBounded.exists_norm_le
  set B := |B'| with hB
  have hB0 : 0 ≤ B := abs_nonneg _
  set δ₁ := min (1 / 2) (δ / (2 * (2 + 2 * B))) with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁1 : δ₁ ≤ 1 / 2 := min_le_left _ _
  have hδ₁2 : δ₁ * (2 * (2 + 2 * B)) ≤ δ := by
    have := min_le_right (1 / 2) (δ / (2 * (2 + 2 * B)))
    rwa [← hδ₁, le_div_iff₀ (by positivity)] at this
  obtain ⟨k₁, J₁, hJ₁, h1⟩ := on_circle (hReal := hReal) (C := C) (Λ := Λ) hC hS hA0 hA2 hr0 hr1 hδ₁0
  obtain ⟨k₃, J₃, hJ₃, h4⟩ := prop_16_5_a (hReal := hReal) (C := C) (Λ := Λ) hC hS hε hε' 0 one_pos
  refine ⟨max k₁ k₃, max J₁ J₃, hJ₁.trans (le_max_left _ _), fun Z hk J hJ m hm1 hm2 v hv i hi => ?_⟩
  simp only [max_le_iff] at hk hJ
  have hJ1 : 1 ≤ J := hJ₁.trans hJ.1
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hmr : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
  have hm0 : 0 < m := by exact_mod_cast hmr
  set N := max m J with hN
  have hNJ : J ≤ N := le_max_right _ _
  have hNm : m ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := hJ1.trans hNJ
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNJr : (J : ℝ) ≤ N := by exact_mod_cast hNJ
  have hNmr : (m : ℝ) ≤ N := by exact_mod_cast hNm
  have hrNm : r * N ≤ m := by
    rcases le_total m J with h | h
    · rw [hN, max_eq_right h]; exact (mul_le_mul_of_nonneg_right hrθ₁ hJr.le).trans hm1
    · rw [hN, max_eq_left h]; exact mul_le_of_le_one_left hmr.le hr1
  have hrNJ : r * N ≤ J := by
    rcases le_total m J with h | h
    · rw [hN, max_eq_right h]; exact mul_le_of_le_one_left hJr.le hr1
    · rw [hN, max_eq_left h]
      calc r * m ≤ r * (θ₂ * J) := by gcongr
        _ = r * θ₂ * J := by ring
        _ ≤ 1 * J := by gcongr
        _ = J := one_mul _
  have hn : ∀ (q : ℕ) (v : ℂ), ‖(q : ℂ) * v‖ = q * ‖v‖ := fun q v => by rw [norm_mul, Complex.norm_natCast]
  have hcirc : ∀ v : ℂ, ‖N * v‖ = A → ‖(uu Z m i v - uu Z J i v) / ee Z J i v - dX m J v‖ ≤ δ := by
    intro v hv
    obtain ⟨s, hs, hvr, hK, h5⟩ := h1 Z hk.1 N (hJ.1.trans hNJ) v hv
    obtain ⟨-, a2⟩ := h5 i hi m hrNm hNm
    obtain ⟨b1, b2⟩ := h5 i hi J hrNJ hNJ
    have hsr : ‖exp s‖ < rad Λ := by rw [hs]; exact hvr
    have hδi := Cyc.δ_ne (Z := Z.toCyc) (br_lt hsr) (i : ℕ)
    have hXb : ∀ q : ℕ, 0 < q → r * N ≤ q → q ≤ N → ‖X (s + Real.log q)‖ ≤ B := fun q hq h6 h7 => by
      refine (hB' _ (mem_image_of_mem X ?_)).trans (le_abs_self _)
      have h8 : (q : ℝ) ≤ N := by exact_mod_cast h7
      have h9 : (0 : ℝ) < q := by exact_mod_cast hq
      refine ⟨(s + Real.log N, Real.log ((q : ℝ) / N)), ⟨hK, ?_, ?_⟩, add_log_div hq hN1 s⟩
      · exact Real.log_le_log hr0 (by rw [le_div_iff₀ hNr]; exact h6)
      · exact Real.log_nonpos (by positivity) (div_le_one_of_le₀ h8 hNr.le)
    have c1 := hXb m hm0 hrNm hNm
    have c2 := hXb J hJ1 hrNJ hNJ
    set y := vis Z.toCyc m i (br s) with hy
    set y₁ := vis Z.toCyc J i (br s) with hy₁
    set ρ := ee Z J i v / Z.δ (i : ℕ) (br s) with hρ
    have hρn : 1 / 2 ≤ ‖ρ‖ := by
      have := norm_sub_norm_le (1 : ℂ) (1 - ρ)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
    have hρ0 : ρ ≠ 0 := fun h => by rw [h, norm_zero] at hρn; linarith
    have hu : uu Z m i v = Z.w (i : ℕ) (br s) + Z.δ (i : ℕ) (br s) * y := by
      rw [hy, vis_uu Z hsr, hs, mul_div_cancel₀ _ hδi]; ring
    have hu₁ : uu Z J i v = Z.w (i : ℕ) (br s) + Z.δ (i : ℕ) (br s) * y₁ := by
      rw [hy₁, vis_uu Z hsr, hs, mul_div_cancel₀ _ hδi]; ring
    have he : ee Z J i v = Z.δ (i : ℕ) (br s) * ρ := by rw [hρ, mul_div_cancel₀ _ hδi]
    have h9 : (uu Z m i v - uu Z J i v) / ee Z J i v - dX m J v = ((y - X (s + Real.log m)) - (y₁ - X (s + Real.log J))
        - (ρ - 1) * (X (s + Real.log m) - X (s + Real.log J))) / ρ := by
      rw [← hs, dX_eq hm0 hJ1, hs, hu, hu₁, he]; field_simp; ring
    rw [h9, norm_div, div_le_iff₀ (by linarith)]
    have e1 : ‖(ρ - 1) * (X (s + Real.log m) - X (s + Real.log J))‖ ≤ δ₁ * (2 * B) := by
      rw [norm_mul]; gcongr
      exact (norm_sub_le _ _).trans (by linarith)
    have e2 := norm_sub_le ((y - X (s + Real.log m)) - (y₁ - X (s + Real.log J)))
      ((ρ - 1) * (X (s + Real.log m) - X (s + Real.log J)))
    have e3 := norm_sub_le (y - X (s + Real.log m)) (y₁ - X (s + Real.log J))
    have e7 : δ * (1 / 2) ≤ δ * ‖ρ‖ := by gcongr
    linarith
  refine maxp (G := fun v => (uu Z m i v - uu Z J i v) / ee Z J i v - dX m J v) (A := A / N) (by positivity)
    (fun v hv => ?_) (fun v hv => ?_) ?_
  · rw [le_div_iff₀ hNr] at hv
    have hv1 : ‖(J : ℂ) * v‖ ≤ A := by rw [hn]; nlinarith [norm_nonneg v]
    have hv2 : ‖(m : ℂ) * v‖ ≤ A := by rw [hn]; nlinarith [norm_nonneg v]
    obtain ⟨hvr, he, -⟩ := h4 Z hk.2 J hJ.2 v hv1 i hi
    have a1 := ((uu_an Z m i hvr).sub (uu_an Z J i hvr)).div (ee_an Z J i hvr) he
    have hell : ∀ q : ℕ, ‖(q : ℂ) * v‖ ≤ A → DifferentiableAt ℂ (fun v => ell (q * v)) v := fun q hq =>
      DifferentiableAt.comp (g := ell) (f := fun v => (q : ℂ) * v) v
        (Passage.ell_diff.differentiableAt (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))) (by fun_prop)
    have a2 : DifferentiableAt ℂ (dX m J) v := (((hell m hv2).const_add _).sub (hell J hv1)).const_mul _
    exact a1.differentiableAt.sub a2
  · exact hcirc v (by rw [hn, hv, mul_div_cancel₀ _ hNr.ne'])
  · rw [le_div_iff₀ hNr]; linarith

end

end GeneralMultibrot.Visits
