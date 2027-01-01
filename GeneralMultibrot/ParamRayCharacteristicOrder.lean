/- Degree-d adaptation from Kaarel Kurik, mandelbrot-mlc, Apache-2.0,
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296; ParamRays.lean
§17.12: characteristic order via actual exterior rays and first-hit sides. -/
module
public import GeneralMultibrot.ParamRayActualArcs
public import GeneralMultibrot.ParamRaySide
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
namespace GeneralMultibrot.ParamRays
variable [Deg : CuspDegree]
open GeneralMultibrot.UnboundedNearRoot (Cyc X₀ f)
open GeneralMultibrot.ElementarySchottkyConsequences (Schottky)
open GeneralMultibrot.UnboundedNearRoot.Cyc (Vert Rays Entry HasGreen sJ)
open GeneralMultibrot.Visits (rad br uu ann)
open GeneralMultibrot.Passage (cover ell hq PassageHyp)
open GeneralMultibrot.ActualParamRayExterior
set_option maxHeartbeats 3500000
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false

def cut (Φ : ℂ→ℂ) (ϑ₀ ϑ₁:ℝ) (r:ℂ) : Set ℂ :=
  (rayG Φ ϑ₀ '' Ioi 0 ∪ rayG Φ ϑ₁ '' Ioi 0)∪{r}
def wake (Φ : ℂ→ℂ) (ϑ₀ ϑ₁:ℝ) (r a:ℂ) : Set ℂ :=
  connectedComponentIn (cut Φ ϑ₀ ϑ₁ r)ᶜ a
theorem rayG_notMem {Φ:ℂ→ℂ} (P:ExtMap Deg.hd Φ) (x:ℝ) {G:ℝ} (hG:0<G) :
    rayG Φ x G∉multibrotSet Deg.d := by
  have h : rayG Φ x G∈Φ '' ({w:ℂ | 1<‖w‖}:Set ℂ) := by
    unfold rayG
    apply mem_image_of_mem
    rw [mem_ofPred_eq,norm_exp]
    simpa using Real.one_lt_exp_iff.mpr hG
  rwa [P.image] at h
theorem green_rayG {Φ:ℂ→ℂ} (P:ExtMap Deg.hd Φ) (x:ℝ) {G:ℝ} (hG:0<G) :
    greenPotential Deg.d (rayG Φ x G) 0=G/(Deg.d:ℝ) := by
  unfold rayG
  have hE : ‖exp ((G:ℂ)+2*π*I*x)‖=Real.exp G := by rw [norm_exp];simp
  rw [P.green _ (by rw [hE];exact Real.one_lt_exp_iff.mpr hG),hE,Real.log_exp]

/-- **The component and its wake.** `H = ψ_H(D)`, `a ∈ H` is the center. All fields PROVED where used (`RecordWire.wk_of`). -/
structure Wk {C Λ : ℝ} (X : Full C Λ) (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ) : Prop where
  /-- ACCEPTED (Douady-Hubbard): `ψ_H` is continuous on the unit disk, with values in `H ⊆ multibrotSet Deg.d` -/
  cont : ContinuousOn X.Y.ψ (ball 0 1)
  sub : X.Y.ψ '' ball 0 1 ⊆ multibrotSet Deg.d
  mem : a ∈ X.Y.ψ '' ball 0 1
  /-- ACCEPTED: the root is on the boundary of the open set `H` -/
  root : X.Y.ψ 1 ∉ X.Y.ψ '' ball 0 1
  /-- ACCEPTED ([Mil00b, Theorem 1.2]): the rays with angles outside `[ϑ₀, ϑ₁]` are not in the wake -/
  out : ∀ x ∈ Ioo ϑ₁ (ϑ₀ + 1), ∀ G : ℝ, 0 < G → rayG Φ x G ∉ wake Φ ϑ₀ ϑ₁ (X.Y.ψ 1) a

namespace Full
variable {C Λ : ℝ}

/-- the critical point has small potential near the root -/
lemma small_green (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) : ∃ k₀ : ℕ, ∀ X : Full C Λ, k₀ ≤ X.k → ∀ D : ℝ, ∃ r > 0, ∀ v : ℂ, ‖v‖ < r →
    ‖v‖ < rad Λ ∧ X.G v 0 < (Deg.d : ℝ) ^ (-D) := by
  obtain ⟨k₀, J₀, hJ₀, H⟩ := green_lt (C := C) (Λ := Λ) hReal hC hS (R₀ := 1) (M := 1) one_pos le_rfl (by linarith [Real.pi_gt_three])
  refine ⟨k₀, fun X hk D => ?_⟩
  obtain ⟨J₁, hJ₁⟩ := exists_nat_gt D
  set J := max J₀ J₁
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ₀.trans (le_max_left J₀ J₁)
  refine ⟨1 / J, by positivity, fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := H X hk J (le_max_left _ _) v (by
    rw [norm_mul, norm_natCast]; rw [lt_div_iff₀ hJ0] at hv; linarith)
  refine ⟨h1, (h2 J (by linarith)).trans_le (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤Deg.d by have:=Deg.hd;omega)) ?_)⟩
  have h3 : (J₁ : ℝ) ≤ J := by exact_mod_cast le_max_right J₀ J₁
  have h4 : (1 : ℝ) ≤ X.n := by exact_mod_cast X.Y.n_pos
  nlinarith

/-- `v ↦ ψ_H(e^v)` near the root -/
noncomputable def Th (X : Full C Λ) (v : ℂ) : ℂ := X.Y.ψ (exp v)

lemma Th_diff (X : Full C Λ) : DifferentiableOn ℂ X.Th (ball 0 (rad Λ)) := fun v hv =>
  (DifferentiableAt.comp (g := X.Y.ψ) v (X.Y.ψ_diff.differentiableAt (isOpen_ball.mem_nhds (Visits.exp_mem (by simpa using hv))))
    differentiableAt_exp).differentiableWithinAt

lemma Th_inj {X : Full C Λ} (hi : InjOn X.Y.ψ (ball 1 (Real.exp Λ))) : InjOn X.Th (ball 0 (rad Λ)) := fun v hv v' hv' h => by
  have g1 : ‖v‖ < rad Λ := by simpa using hv
  have k1 : ‖v'‖ < rad Λ := by simpa using hv'
  have h1 := hi (Visits.exp_mem g1) (Visits.exp_mem k1) h
  have r1 : rad Λ ≤ 1 := min_le_left _ _
  have hpi := Real.pi_gt_three
  have i1 := abs_le.1 (abs_im_le_norm v)
  have i2 := abs_le.1 (abs_im_le_norm v')
  exact exp_inj_of_neg_pi_lt_of_le_pi (by linarith) (by linarith) (by linarith) (by linarith) h1

namespace Good
variable {X : Full C Λ} {J₀ : ℕ} (Q : X.Good J₀)
include Q

lemma sector {d : ℝ} (hd : 2 * (J₀ : ℝ) ≤ d) : 0 < (X.vp true d).im ∧ |(X.vp true d).re| < (X.vp true d).im ∧ (X.vp false d).im < 0 := by
  have hJ0 := (Q _ (floor_le hd)).1.J_pos
  have hpi := Real.pi_gt_three
  have h1 := (Q.facts hd true).2.2.2.2
  have h2 := (Q.facts hd false).2.2.2.2
  set J := ⌊d / 2⌋₊
  have e : ∀ v : ℂ, ((J : ℂ) * v).re = J * v.re ∧ ((J : ℂ) * v).im = J * v.im := fun v => by
    rw [← ofReal_natCast, re_ofReal_mul, im_ofReal_mul]; exact ⟨rfl, rfl⟩
  have pt : (pm true).re = 0 ∧ (pm true).im = π := by simp [pm]
  have pf : (pm false).im = -π := by simp [pm]
  have a1 := (abs_re_le_norm _).trans_lt h1
  have a2 := abs_lt.1 ((abs_im_le_norm _).trans_lt h1)
  have a3 := abs_lt.1 ((abs_im_le_norm _).trans_lt h2)
  rw [sub_re, (e _).1, pt.1, sub_zero, abs_mul, abs_of_pos hJ0] at a1
  rw [sub_im, (e _).2, pt.2] at a2
  rw [sub_im, (e _).2, pf] at a3
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h; nlinarith
  · by_contra! h
    have := mul_le_mul_of_nonneg_left h hJ0.le
    linarith [a2.1]
  · by_contra! h; nlinarith [a3.2]

/-- a stretch of the arc `c⁺` that crosses a low horizontal line, and is met by the line only there -/
lemma stretch {r : ℝ → ℝ} (hr : ∀ d, 0 < r d) : ∃ d₁ d₂ y : ℝ, 2 * (J₀ : ℝ) ≤ d₁ ∧ d₁ < d₂ ∧ 0 < y ∧ 2 * y < r d₁ ∧
    (∀ d ∈ Icc d₁ d₂, (X.vp true d₂).im ≤ (X.vp true d).im ∧ (X.vp true d).im ≤ (X.vp true d₁).im) ∧
    y < (X.vp true d₁).im ∧ ∀ d, d₂ ≤ d → (X.vp true d).im < y := by
  have hc : ContinuousOn (fun d => (X.vp true d).im) (Ici (2 * (J₀ : ℝ))) := continuous_im.comp_continuousOn (Q.cont true)
  have hl : Tendsto (fun d => (X.vp true d).im) atTop (𝓝 0) := (continuous_im.tendsto 0).comp (Q.vp_zero true)
  have below : ∀ t : ℝ, 0 < t → ∀ D, ∃ D' ≥ D, ∀ d, D' ≤ d → (X.vp true d).im < t := fun t ht D => by
    obtain ⟨E, hE⟩ := eventually_atTop.1 (hl.eventually_lt_const ht)
    exact ⟨max D E, le_max_left _ _, fun d hd => hE d ((le_max_right _ _).trans hd)⟩
  -- the maximum
  obtain ⟨d₁, h1, h2⟩ : ∃ d₁, 2 * (J₀ : ℝ) ≤ d₁ ∧ ∀ d, 2 * (J₀ : ℝ) ≤ d → (X.vp true d).im ≤ (X.vp true d₁).im := by
    obtain ⟨D, hD, hD'⟩ := below _ (Q.sector le_rfl).1 (2 * J₀)
    obtain ⟨d₁, h1, h2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hD) (hc.mono Icc_subset_Ici_self)
    refine ⟨d₁, h1.1, fun d hd => ?_⟩
    rcases le_total d D with h | h
    · exact h2 ⟨hd, h⟩
    · exact (hD' d h).le.trans (h2 ⟨le_rfl, hD⟩)
  have p1 := (Q.sector h1).1
  set y := min (r d₁ / 4) ((X.vp true d₁).im / 2) with hy
  have hr1 := hr d₁
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ r d₁ / 4 := min_le_left _ _
  have hy2 : y ≤ (X.vp true d₁).im / 2 := min_le_right _ _
  obtain ⟨D₀, hD₀, hD₀'⟩ := below y hy0 d₁
  obtain ⟨e, he, he'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hD₀) (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 h1)))
  obtain ⟨D₂, hD₂, hD₂'⟩ := below _ (Q.sector (h1.trans he.1)).1 D₀
  obtain ⟨d₂, hd₂, hd₂'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (hD₀.trans hD₂))
    (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 h1)))
  have hlt : (X.vp true d₂).im < (X.vp true e).im := (hd₂' ⟨hD₀.trans hD₂, le_rfl⟩ : (X.vp true d₂).im ≤ (X.vp true D₂).im).trans_lt (hD₂' _ le_rfl)
  have hDd : D₀ < d₂ := by
    by_contra! h
    exact absurd (he' ⟨hd₂.1, h⟩ : (X.vp true e).im ≤ (X.vp true d₂).im) (not_le.2 hlt)
  exact ⟨d₁, d₂, y, h1, hD₀.trans_lt hDd, hy0, by linarith, fun d hd => ⟨hd₂' ⟨hd.1, hd.2.trans hd₂.2⟩, h2 d (h1.trans hd.1)⟩, by linarith,
    fun d hd => hD₀' d (hDd.le.trans hd)⟩

variable {Φ : ℂ → ℂ} {ϑ₀ ϑ₁ : ℝ} {a : ℂ} (P : Par X Φ ϑ₀ ϑ₁) (Wa : Wk X Φ ϑ₀ ϑ₁ a)
  (hsm : ∀ D : ℝ, ∃ r > 0, ∀ v : ℂ, ‖v‖ < r → ‖v‖ < rad Λ ∧ X.G v 0 < (Deg.d : ℝ) ^ (-D))
include P Wa hsm

/-- **Proposition 17.12**, for one component: `c⁺` does not lie on the ray of the larger angle. -/
theorem not_large (hp : ∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt true d = rayPt Φ X.n ϑ₁ d)
    (hm : ∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt false d = rayPt Φ X.n ϑ₀ d) : False := by
  have hpi := Real.pi_gt_three
  have hn : (0 : ℝ) < X.n := by exact_mod_cast X.Y.n_pos
  choose r hr hr' using fun d : ℝ => hsm (X.n * d)
  obtain ⟨d₁, d₂, y, h1, h12, hy, hyr, hmono, hy1, hy2⟩ := Q.stretch hr
  -- depth and potential
  set dep : ℝ → ℝ := fun G => (1 - Real.logb (Deg.d:ℝ) G) / X.n with hdep
  have hdepG : ∀ G : ℝ, 0 < G → (Deg.d : ℝ) ^ (1 - X.n * dep G) = G := fun G hG => by
    rw [hdep]; simp only; rw [mul_div_cancel₀ _ hn.ne', sub_sub_cancel, Real.rpow_logb (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)) (by exact_mod_cast (show Deg.d≠1 by have:=Deg.hd;omega)) hG]
  have hray : ∀ x G : ℝ, 0 < G → rayG Φ x G = rayPt Φ X.n x (dep G) := fun x G hG => by rw [rayPt, hdepG G hG]
  have hvp : ∀ b d, 2 * (J₀ : ℝ) ≤ d → X.vp b d ∈ ball (0 : ℂ) (rad Λ) := fun b d hd => by simpa using (Q.facts hd b).1
  set g : ℝ → ℝ := fun d => (Deg.d : ℝ) ^ (1 - X.n * d) with hg
  have hg0 : ∀ d, 0 < g d := fun d => by simp only [hg]; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)) _
  have hglt : ∀ {d d' : ℝ}, g d ≤ g d' ↔ d' ≤ d := fun {d d'} => by
    simp only [hg]; rw [Real.rpow_le_rpow_left_iff (by exact_mod_cast (show 1<Deg.d by have:=Deg.hd;omega)), sub_le_sub_iff_left, mul_le_mul_iff_right₀ hn]
  have hgdep : ∀ G : ℝ, 0 < G → g (dep G) = G := hdepG
  -- the conformal map `V`
  set Θ := X.Th
  set Bl := ball (0 : ℂ) (rad Λ) with hBl
  have hΘd : DifferentiableOn ℂ Θ Bl := X.Th_diff
  have hΘi : InjOn Θ Bl := Th_inj P.inj
  set W := Function.invFunOn Θ Bl
  have hΩ : IsOpen (Θ '' Bl) := by
    rw [isOpen_iff_mem_nhds]
    rintro - ⟨v, hv, rfl⟩
    filter_upwards [(Side.inv_at isOpen_ball hΘd hΘi hv).2] with z hz using ⟨_, hz.1, hz.2⟩
  set pr : ℂ → ℂ := fun L => Φ (exp (L + 2 * π * I * ϑ₁)) with hpr
  have hexp1 : ∀ L : ℂ, 0 < L.re → 1 < ‖exp (L + 2 * π * I * ϑ₁)‖ := fun L hL => by
    rw [norm_exp, Real.one_lt_exp_iff]
    have : (2 * π * I * ϑ₁ : ℂ).re = 0 := by simp
    rw [add_re, this, add_zero]; exact hL
  have hprd : DifferentiableOn ℂ pr {L | 0 < L.re} := fun L hL =>
    (DifferentiableAt.comp (g := Φ) (f := fun L : ℂ => exp (L + 2 * π * I * ϑ₁)) L
      (P.ext.diff.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds (hexp1 L hL))) (by fun_prop)).differentiableWithinAt
  have hre : IsOpen {L : ℂ | 0 < L.re} := isOpen_lt continuous_const continuous_re
  set U : Set ℂ := ({L : ℂ | 0 < L.re} ∩ pr ⁻¹' (Θ '' Bl)) ∩ {L | |L.im| < 1} with hU
  have hUo : IsOpen U := (hprd.continuousOn.isOpen_inter_preimage hre hΩ).inter (isOpen_lt (by fun_prop) continuous_const)
  set V : ℂ → ℂ := fun L => W (pr L) with hV
  have hΘV : ∀ L ∈ U, V L ∈ Bl ∧ Θ (V L) = pr L := fun L hL => by
    have h : pr L ∈ Θ '' Bl := hL.1.2
    exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hVd : DifferentiableOn ℂ V U := fun L hL => by
    obtain ⟨v, hv, hvL⟩ : pr L ∈ Θ '' Bl := hL.1.2
    obtain ⟨c1, c2⟩ := Side.inv_at isOpen_ball hΘd hΘi hv
    have c3 : W (Θ v) = v := hΘi.leftInvOn_invFunOn hv
    have c4 : HasDerivAt W (deriv Θ v)⁻¹ (Θ v) := HasDerivAt.of_local_left_inverse c1
      (by change HasDerivAt Θ _ (W (Θ v)); rw [c3]; exact (hΘd.differentiableAt (isOpen_ball.mem_nhds hv)).hasDerivAt)
      (GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hΘd hΘi hv) (c2.mono fun z hz => hz.2)
    rw [hvL] at c4
    exact (DifferentiableAt.comp (g := W) (f := pr) L c4.differentiableAt (hprd.differentiableAt (hre.mem_nhds hL.1.1))).differentiableWithinAt
  have hVi : InjOn V U := fun L hL L' hL' h => by
    have e1 : pr L = pr L' := by rw [← (hΘV L hL).2, ← (hΘV L' hL').2, h]
    have e2 := P.ext.inj (hexp1 L hL.1.1) (hexp1 L' hL'.1.1) e1
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 e2
    have e3 : L = L' + ((m * (2 * π) : ℝ) : ℂ) * I := by push_cast; linear_combination hm
    have e4 := congrArg im e3
    rw [add_im, im_ofReal_mul, I_im, mul_one] at e4
    have i1 := abs_lt.1 (show |L.im| < 1 from hL.2)
    have i2 := abs_lt.1 (show |L'.im| < 1 from hL'.2)
    have e5 : m = 0 := by
      have u1 : (m : ℝ) < 1 := by by_contra! h; nlinarith
      have u2 : (-1 : ℝ) < m := by by_contra! h; nlinarith
      have u1' : m < 1 := by exact_mod_cast u1
      have u2' : -1 < m := by exact_mod_cast u2
      omega
    rw [e3, e5]; simp
  have hreal : ∀ d, 2 * (J₀ : ℝ) ≤ d → pr (g d) = Θ (X.vp true d) := fun d hd => (hp d hd).symm
  have hVg : ∀ d, 2 * (J₀ : ℝ) ≤ d → V (g d) = X.vp true d := fun d hd => by
    rw [hV]; simp only; rw [hreal d hd]; exact hΘi.leftInvOn_invFunOn (hvp true d hd)
  have hgU : ∀ d, 2 * (J₀ : ℝ) ≤ d → ((g d : ℝ) : ℂ) ∈ U := fun d hd =>
    ⟨⟨by simpa using hg0 d, by rw [mem_preimage, hreal d hd]; exact mem_image_of_mem _ (hvp true d hd)⟩, by simp⟩
  have hs : ∀ s ∈ Icc (g d₂) (g d₁), dep s ∈ Icc d₁ d₂ ∧ g (dep s) = s := fun s hs => by
    have hs0 := (hg0 _).trans_le hs.1
    have e := hgdep s hs0
    rw [← e] at hs
    exact ⟨⟨hglt.1 hs.2, hglt.1 hs.1⟩, e⟩
  have h2 : 2 * (J₀ : ℝ) ≤ d₂ := h1.trans h12.le
  obtain ⟨x₁, hx₁, G₁, hG₁, hVG₁, hno, hnear⟩ := Side.first_hit (V := V) (U := U) hUo hVd hVi (g₀ := g d₂) (g₁ := g d₁) (y := y) (xp := -y) (xq := y)
    (lt_of_not_ge fun h => absurd (hglt.1 h) (not_le.2 h12))
    (fun s hs' => by obtain ⟨k1, k2⟩ := hs s hs'; rw [← k2]; exact hgU _ (h1.trans k1.1))
    (fun s hs' => by obtain ⟨k1, k2⟩ := hs s hs'; rw [← k2, hVg _ (h1.trans k1.1), hVg _ h2]; exact (hmono _ k1).1)
    (fun s hs' => by obtain ⟨k1, k2⟩ := hs s hs'; rw [← k2, hVg _ (h1.trans k1.1), hVg _ h1]; exact (hmono _ k1).2)
    (by rw [hVg _ h2]; exact hy2 _ le_rfl) (by rw [hVg _ h1]; exact hy1)
    (fun s hs' => by
      obtain ⟨k1, k2⟩ := hs s hs'; rw [← k2, hVg _ (h1.trans k1.1)]
      have := abs_lt.1 (Q.sector (h1.trans k1.1)).2.1; linarith [this.1])
    (fun s hs' => by
      obtain ⟨k1, k2⟩ := hs s hs'; rw [← k2, hVg _ (h1.trans k1.1)]
      have := abs_lt.1 (Q.sector (h1.trans k1.1)).2.1; linarith [this.2])
  -- the horizontal segment
  have hzim : ∀ x : ℝ, ((x : ℂ) + y * I).im = y := fun x => by simp
  have hzre : ∀ x : ℝ, ((x : ℂ) + y * I).re = x := fun x => by simp
  have hzn : ∀ x ∈ Ico (-y) x₁, ‖(x : ℂ) + y * I‖ < r d₁ := fun x hx => by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hy.le]
    have : |x| ≤ y := abs_le.2 ⟨hx.1, (hx.2.trans hx₁.2).le⟩
    linarith
  have hzB : ∀ x ∈ Ico (-y) x₁, (x : ℂ) + y * I ∈ Bl := fun x hx => by simpa [hBl] using (hr' d₁ _ (hzn x hx)).1
  have offray : ∀ x ∈ Ico (-y) x₁, ∀ G : ℝ, 0 < G → ∀ b : Bool, ∀ t : ℝ, (∀ d : ℝ, 2 * (J₀ : ℝ) ≤ d → X.cpt b d = rayPt Φ X.n t d) →
      Θ (x + y * I) ≠ rayG Φ t G := fun x hx G hG b t ht h => by
    have k1 : G / (Deg.d:ℝ) = X.G (x+y*I) 0 := by
      have k2 := green_rayG P.ext t hG
      rw [← h] at k2
      exact k2.symm
    have k3 := (hr' d₁ _ (hzn x hx)).2
    rw [← k1] at k3
    have k4 : G < g d₁ := by
      have : g d₁ = (Deg.d:ℝ) * (Deg.d : ℝ) ^ (-(X.n * d₁)) := by
        simp only [hg]; rw [sub_eq_add_neg, Real.rpow_add (by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)), Real.rpow_one]
      rw [this]
      have hdP : (0:ℝ)<Deg.d := by exact_mod_cast (show 0<Deg.d by have:=Deg.hd;omega)
      simpa [mul_comm] using (div_lt_iff₀ hdP).mp k3
    have k5 : d₁ ≤ dep G := by rw [← hglt, hgdep G hG]; exact k4.le
    rw [hray t G hG, ← ht _ (h1.trans k5)] at h
    have k6 : (x : ℂ) + y * I = X.vp b (dep G) := hΘi (hzB x hx) (hvp b _ (h1.trans k5)) h
    cases b with
    | false =>
      have k7 := (Q.sector (h1.trans k5)).2.2
      rw [← k6, hzim] at k7; linarith
    | true =>
      rcases le_total (dep G) d₂ with k8 | k8
      · refine hno x hx (g (dep G)) ⟨hglt.2 k8, hglt.2 k5⟩ ?_
        rw [hVg _ (h1.trans k5), k6]
      · have k7 := hy2 _ k8
        rw [← k6, hzim] at k7; linarith
  have hH : IsPreconnected (X.Y.ψ '' ball 0 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image _ Wa.cont
  have hwake : ∀ x ∈ Ico (-y) x₁, Θ (x + y * I) ∈ wake Φ ϑ₀ ϑ₁ (X.Y.ψ 1) a := fun x hx => by
    set S : Set ℂ := (fun x' : ℝ => Θ (x' + y * I)) '' Icc (-y) x with hSd
    have hsub : ∀ x' ∈ Icc (-y) x, x' ∈ Ico (-y) x₁ := fun x' hx' => ⟨hx'.1, hx'.2.trans_lt hx.2⟩
    have hSc : IsPreconnected S := by
      refine isPreconnected_Icc.image _ fun x' hx' => ?_
      exact (ContinuousAt.comp (g := Θ) (f := fun x' : ℝ => (x' : ℂ) + y * I)
        (hΘd.differentiableAt (isOpen_ball.mem_nhds (hzB x' (hsub x' hx')))).continuousAt (by fun_prop)).continuousWithinAt
    have hmem0 : Θ ((-y : ℝ) + y * I) ∈ X.Y.ψ '' ball 0 1 := ⟨_, by
      rw [mem_ball_zero_iff, norm_exp, hzre, Real.exp_lt_one_iff]; linarith, rfl⟩
    have hun : IsPreconnected (X.Y.ψ '' ball 0 1 ∪ S) := hH.union _ hmem0 (mem_image_of_mem (fun x' : ℝ => Θ (x' + y * I)) ⟨le_rfl, hx.1⟩) hSc
    refine hun.subset_connectedComponentIn (Or.inl Wa.mem) ?_ (Or.inr (mem_image_of_mem (fun x' : ℝ => Θ (x' + y * I)) ⟨hx.1, le_rfl⟩))
    rintro z (hz | ⟨x', hx', rfl⟩) hzc
    · rcases hzc with (⟨G, hG, rfl⟩ | ⟨G, hG, rfl⟩) | h
      · exact rayG_notMem P.ext _ hG (Wa.sub hz)
      · exact rayG_notMem P.ext _ hG (Wa.sub hz)
      · rw [mem_singleton_iff] at h; exact Wa.root (h ▸ hz)
    · rcases hzc with (⟨G, hG, h⟩ | ⟨G, hG, h⟩) | h
      · exact offray x' (hsub x' hx') G hG false ϑ₀ hm h.symm
      · exact offray x' (hsub x' hx') G hG true ϑ₁ hp h.symm
      · rw [mem_singleton_iff] at h
        have k0 : Θ 0 = X.Y.ψ 1 := by show X.Y.ψ (exp 0) = _; rw [exp_zero]
        have k1 := hΘi (hzB x' (hsub x' hx')) (mem_ball_self Visits.rad_pos) (h.trans k0.symm)
        have k2 := congrArg im k1
        rw [hzim, zero_im] at k2; linarith
  -- near the first hit
  obtain ⟨k1, k2⟩ := hs G₁ (Ioo_subset_Icc_self hG₁)
  have hG₁U : (G₁ : ℂ) ∈ U := by rw [← k2]; exact hgU _ (h1.trans k1.1)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hUo _ hG₁U
  have hgap : 0 < ϑ₀ + 1 - ϑ₁ := by linarith [P.width_lt]
  obtain ⟨x, hx, L, hL1, hL2, hL3⟩ := hnear (min ε (2 * π * (ϑ₀ + 1 - ϑ₁))) (by positivity)
  have hLU : L ∈ U := hεU (by rw [mem_ball_iff_norm]; exact hL1.trans_le (min_le_left _ _))
  have hLi : L.im < 2 * π * (ϑ₀ + 1 - ϑ₁) := by
    have := (le_abs_self _).trans_lt ((abs_im_le_norm (L - G₁)).trans_lt (hL1.trans_le (min_le_right _ _)))
    simpa using this
  have e1 := (hΘV L hLU).2
  rw [hL3] at e1
  have e2 : pr L = rayG Φ (ϑ₁ + L.im / (2 * π)) L.re := by
    rw [hpr, rayG]; simp only
    congr 2
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    conv_lhs => rw [← re_add_im L]
    push_cast; field_simp; ring
  have := hwake x hx
  rw [e1, e2] at this
  refine Wa.out _ ⟨by linarith [div_pos hL2 (by positivity : 0 < 2 * π)], ?_⟩ _ hLU.1.1 this
  have : L.im / (2 * π) < ϑ₀ + 1 - ϑ₁ := by rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

end Good

/-- **Proposition 17.12**, with 17.11(c). For `k ≥ k₀` and `d ≥ K₀U`, `c⁺(d)` is the point of depth `nd` on the parameter ray of the
smaller angle `ϑ₀`, and `c⁻(d)` the one on the ray of `ϑ₁`. `w⁺` is the portrait ray of angle `2^{n-1}ϑ₀`, `w⁻` the one of angle
`2^{n-1}ϑ₁`; `f(w⁺)` has the angle `ϑ₀` and the edge `(w_{1-h}, w_1)` (the edge of the ray `j` starts at `edge + j`). -/
theorem prop_17_12 (hReal : Visits.RealVisitLaw C Λ) (hC : 0 < C) (hS : Schottky) {𝓒 : Set (GeneralMultibrot.UnboundedNearRoot.Cyc.Sat C Λ)} (hE : Entry 𝓒) :
    ∃ (k₀ : ℕ) (K₀ : ℝ), 1 ≤ K₀ ∧ ∀ X : Full C Λ, X.sat ∈ 𝓒 → k₀ ≤ X.k → ∀ (Φ : ℂ → ℂ) (ϑ₀ ϑ₁ : ℝ) (a : ℂ), Par X Φ ϑ₀ ϑ₁ →
      Wk X Φ ϑ₀ ϑ₁ a →
      (∀ d : ℝ, K₀ * X.U ≤ d → X.cpt true d = rayPt Φ X.n ϑ₀ d ∧ X.cpt false d = rayPt Φ X.n ϑ₁ d) ∧
      (∃ m : ℤ, X.θ (X.ix true) = (Deg.d : ℝ) ^ (X.n - 1) * ϑ₀ + m) ∧ (∃ m : ℤ, X.θ (X.ix false) = (Deg.d : ℝ) ^ (X.n - 1) * ϑ₁ + m) ∧
      (∃ m : ℤ, X.θ (X.ix true + 1) = ϑ₀ + m) ∧ X.sat.edge + (X.ix true + 1) = 1 - X.Y.h := by
  obtain ⟨k₀, K₀, hK₀, H⟩ := exists_good hReal hC hS hE
  obtain ⟨k₁, H1⟩ := small_green (C := C) (Λ := Λ) hReal hC hS
  refine ⟨max k₀ k₁, K₀, hK₀, fun X hX hk Φ ϑ₀ ϑ₁ a P Wa => ?_⟩
  obtain ⟨J₀, Q, -, hJ₀⟩ := H X hX ((le_max_left _ _).trans hk)
  obtain ⟨ang, h1, h2⟩ := Q.arcs P
  rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have ht := h2 true
    have hf := h2 false
    rw [e1] at ht
    rw [e2] at hf
    refine ⟨fun d hd => ⟨ht.1 d (hJ₀.trans hd), hf.1 d (hJ₀.trans hd)⟩, ht.2, hf.2, ?_, ?_⟩
    · obtain ⟨m, hm⟩ := ht.2
      obtain ⟨m', hm'⟩ := X.angle_succ (X.ix true)
      obtain ⟨A, hA⟩ := P.per₀
      have hn : 1 ≤ X.n := X.Y.n_pos
      have e : (Deg.d : ℝ) ^ X.n = (Deg.d:ℝ) * (Deg.d : ℝ) ^ (X.n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
      refine ⟨A + (Deg.d:ℤ) * m + m', ?_⟩
      rw [hm', hm]; push_cast; linear_combination hA - ϑ₀ * e
    · have := X.ix_edge true
      simp only [ite_true] at this
      linarith
  · refine (Q.not_large P Wa (H1 X ((le_max_right _ _).trans hk)) ?_ ?_).elim
    · have := (h2 true).1; rwa [e1] at this
    · have := (h2 false).1; rwa [e2] at this

end Full
end GeneralMultibrot.ParamRays
