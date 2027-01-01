/-
Degree-free obstructions to invariant quadratic differentials for
polynomial limits.  The double pole obstruction is local and uses the
exact ramification order, not a simple-root or quadratic assumption.
-/
module
public import GeneralMultibrot.UnboundedNearNeutralExtraction
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section
noncomputable section
namespace GeneralMultibrot
open Filter Topology Set Function Metric
set_option maxHeartbeats 1000000

/-- A nonzero preimage of a double pole is itself a double pole under the
quadratic differential pullback, regardless of ramification. -/
theorem double_pole_pullback_obstruction {g Q : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hg : AnalyticAt ℂ g a) (ha : g a = 0)
    (ho : analyticOrderAt g a = n + 1)
    (hQ0 : MeromorphicAt Q 0) (horder : meromorphicOrderAt Q 0 = (-2 : ℤ))
    (hQa : AnalyticAt ℂ Q a)
    (hinv : Q =ᶠ[𝓝[≠] a] (Q ∘ g) * (deriv g)^2) : False := by
  have hnc : ¬ EventuallyConst g (𝓝 a) := by
    rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top]
    simpa [ha, ho]
  have hQg : MeromorphicAt Q (g a) := ha ▸ hQ0
  have hc := hQg.meromorphicOrderAt_comp hg hnc
  have hd := analyticOrderAt_deriv_of_pos hg ho
  have hm1 : meromorphicOrderAt (Q ∘ g) a = ((-2 : ℤ) * (n + 1 : ℕ) : ℤ) := by
    rw [hc, ha, horder]
    have hs : analyticOrderAt (fun x => g x - 0) a = ((n + 1 : ℕ) : ENat) := by
      simpa using ho
    rw [hs, ENat.map_natCast, WithTop.coe_mul]
  have hm2 : meromorphicOrderAt (deriv g) a = (n : ℤ) := by
    rw [hg.deriv.meromorphicOrderAt_eq, hd, ENat.map_natCast]
  have hprod := meromorphicOrderAt_mul
      (hQg.comp_analyticAt hg) (hg.deriv.meromorphicAt.pow 2)
  rw [meromorphicOrderAt_pow hg.deriv.meromorphicAt, hm2, hm1] at hprod
  have hcontra := (meromorphicOrderAt_congr hinv).trans hprod
  have hnon := hQa.meromorphicOrderAt_nonneg
  rw [hcontra] at hnon
  have hc2 : (((-2 : ℤ) * (↑(n + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) +
      (↑(2 : ℤ) : WithTop ℤ) * (n : ℤ) = (-2 : ℤ) := by
    have hi : (-2 : ℤ) * (↑(n + 1 : ℕ) : ℤ) + 2 * (n : ℤ) = -2 := by omega
    exact_mod_cast hi
  change 0 ≤ (((-2 : ℤ) * (↑(n + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ) +
      (↑(2 : ℤ) : WithTop ℤ) * (n : ℤ) at hnon
  rw [hc2] at hnon
  change (↑(0 : ℤ) : WithTop ℤ) ≤ ↑(-2 : ℤ) at hnon
  have hi := WithTop.coe_le_coe.mp hnon
  omega

open Polynomial

/-- Every polynomial of degree at least two fixing zero simply has
a nonzero preimage of zero. -/
theorem polynomial_nonzero_preimage (P : Polynomial ℂ) (hdeg : 2 ≤ P.natDegree)
    (h0 : P.eval 0 = 0) (hder : P.derivative.eval 0 ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ P.eval a = 0 := by
  have hdvd : X ∣ P := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
  obtain ⟨R, hR⟩ := hdvd
  have hR0 : R.eval 0 ≠ 0 := by
    simpa [hR, derivative_mul] using hder
  have hRn : R ≠ 0 := by intro h; simp [h] at hR0
  have hdegree := natDegree_mul (X_ne_zero (R := ℂ)) hRn
  rw [← hR, natDegree_X] at hdegree
  have hRd : R.degree ≠ 0 := by
    rw [degree_eq_natDegree hRn]
    have h : R.natDegree ≠ 0 := by omega
    exact_mod_cast h
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root R hRd
  have hae : R.eval a = 0 := ha
  refine ⟨a, ?_, ?_⟩
  · intro h; exact hR0 (h ▸ hae)
  · simp [hR, hae]

/-- Polynomial double-pole invariance is impossible in every degree >=2. -/
theorem polynomial_no_single_double_pole (P : Polynomial ℂ) (Q : ℂ → ℂ)
    (hdeg : 2 ≤ P.natDegree) (h0 : P.eval 0 = 0)
    (hd : P.derivative.eval 0 ≠ 0)
    (hQ0 : MeromorphicAt Q 0) (horder : meromorphicOrderAt Q 0 = (-2 : ℤ))
    (hQa : ∀ a ≠ 0, AnalyticAt ℂ Q a)
    (hinv : ∀ a ≠ 0, Q =ᶠ[𝓝[≠] a] (Q ∘ P.eval) * (deriv P.eval)^2) : False := by
  obtain ⟨a, ha, hPa⟩ := polynomial_nonzero_preimage P hdeg h0 hd
  have hP : AnalyticOnNhd ℂ P.eval univ := AnalyticOnNhd.eval_polynomial P
  have hPa' := hP a (mem_univ a)
  have hn0 : analyticOrderAt P.eval a ≠ 0 := hPa'.analyticOrderAt_ne_zero.mpr hPa
  have hnt : analyticOrderAt P.eval a ≠ ⊤ := by
    intro ht
    have he : P.eval =ᶠ[𝓝 a] (0 : ℂ → ℂ) := analyticOrderAt_eq_top.mp ht
    have heq : P.eval = (0 : ℂ → ℂ) := hP.eq_of_eventuallyEq (fun z hz => analyticAt_const) he
    apply hd
    simpa [heq] using (P.hasDerivAt 0).deriv.symm
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hnt
  have hm0 : m ≠ 0 := by intro h; apply hn0; simpa [h] using hm.symm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  exact double_pole_pullback_obstruction hPa' hPa (by simpa [Nat.cast_succ] using hm.symm)
    hQ0 horder (hQa a ha) (hinv a ha)

/-- An invariant affine differential would have to vanish to order at
least two at a critical point.  Its two coefficients therefore vanish. -/
theorem polynomial_no_affine_differential (P : Polynomial ℂ) (A B : ℂ)
    (hdeg : 2 ≤ P.natDegree)
    (hinv : ∀ z, A + B*z = (A+B*P.eval z)*(deriv P.eval z)^2) :
    A = 0 ∧ B = 0 := by
  have hn : 1 ≤ P.derivative.natDegree := by rw [natDegree_derivative]; omega
  have hp : P.derivative ≠ 0 := by
    intro h; simp [h] at hn
  have hdd : P.derivative.degree ≠ 0 := by
    rw [degree_eq_natDegree hp]
    exact_mod_cast (show P.derivative.natDegree ≠ 0 by omega)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root P.derivative hdd
  have hz : deriv P.eval a = 0 := (P.hasDerivAt a).deriv.trans ha
  have hval : A + B*a = 0 := by simpa [hz] using hinv a
  have hP : AnalyticAt ℂ P.eval a := (AnalyticOnNhd.eval_polynomial P) a (mem_univ a)
  have hP' := hP.deriv.differentiableAt.hasDerivAt
  have hx : HasDerivAt (fun z => A+B*P.eval z) (B*deriv P.eval a) a :=
    ((P.hasDerivAt a).const_mul B).const_add A |>.congr_deriv (by rw [(P.hasDerivAt a).deriv])
  have hright := hx.mul (hP'.pow 2)
  have hright0 : HasDerivAt (fun z => (A+B*P.eval z)*(deriv P.eval z)^2) 0 a := by
    convert hright using 1
    simp only [hz, mul_zero, zero_mul]
    norm_num
  have hleft : HasDerivAt (fun z => A+B*z) B a := by
    simpa using ((hasDerivAt_id a).const_mul B).const_add A
  have hb : B = 0 := hleft.unique (hright0.congr_of_eventuallyEq (Eventually.of_forall fun z => hinv z))
  exact ⟨by simpa [hb] using hval, hb⟩

/-- Positive real limit of the triangle defect forces genuine local
pullback invariance at a neutral fixed point.  The normalized germ
is adapted from Kurik, MLC/NoTwins.lean and MLC/LemmaA2.lean,
commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0). -/
theorem unit_multiplier_positive_pullback {q h K : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hq : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x ^ 2 * q x)
    (hne : ¬ ∀ᶠ x in 𝓝 (0 : ℂ), h x = 0) (hK : AnalyticAt ℂ K 0) (hK0 : K 0 = 0) (hK1 : ‖deriv K 0‖ = 1)
    (hr : ∀ᶠ x in 𝓝[≠] (0 : ℂ), (q (K x) * deriv K x ^ 2 / q x).im = 0 ∧ 0 ≤ (q (K x) * deriv K x ^ 2 / q x).re) :
    ∀ᶠ x in 𝓝[≠] (0 : ℂ), q (K x) * deriv K x ^ 2 = q x := by
  obtain ⟨k, g, hg, hg0, hhg⟩ := hh.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hne
  -- `K x = x κ x`
  obtain ⟨κ, hκ, hKκ⟩ : ∃ κ : ℂ → ℂ, AnalyticAt ℂ κ 0 ∧ ∀ᶠ x in 𝓝 (0 : ℂ), K x = x * κ x := by
    have h1 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt K 0 := by
      rw [Nat.cast_one, Order.one_le_iff_ne_zero, ne_eq, hK.analyticOrderAt_eq_zero, not_not]; exact hK0
    obtain ⟨κ, hκ, he⟩ := (natCast_le_analyticOrderAt hK).1 h1
    exact ⟨κ, hκ, he.mono fun x hx => by simpa using hx⟩
  have hdK : ∀ᶠ x in 𝓝 (0 : ℂ), deriv K x = κ x + x * deriv κ x := by
    filter_upwards [hKκ.eventually_nhds, hκ.eventually_analyticAt] with x hx hx'
    rw [EventuallyEq.deriv_eq hx]
    have h1 : deriv (fun x => x * κ x) x = _ := ((hasDerivAt_id' x).mul hx'.differentiableAt.hasDerivAt).deriv
    rw [h1, one_mul]
  have hκ1 : κ 0 = deriv K 0 := by have := hdK.self_of_nhds; simpa using this.symm
  have hκn : ‖κ 0‖ = 1 := hκ1 ▸ hK1
  have hκ0 : κ 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hκn]; norm_num)
  have hKc : Tendsto K (𝓝 0) (𝓝 0) := by simpa [hK0] using hK.continuousAt.tendsto
  have hκne : ∀ᶠ x in 𝓝 (0 : ℂ), κ x ≠ 0 := hκ.continuousAt.eventually_ne hκ0
  have hKp : Tendsto K (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hKc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hKκ.filter_mono nhdsWithin_le_nhds, hκne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2 h3
    show K x ≠ 0
    rw [h1]; exact mul_ne_zero h3 h2
  -- the quotient
  set ρ : ℂ → ℂ := fun x => κ x ^ k * g (K x) * deriv K x ^ 2 / (κ x ^ 2 * g x) with hρ
  have hgK : AnalyticAt ℂ (fun x => g (K x)) 0 := AnalyticAt.comp (g := g) (by rwa [hK0]) hK
  have hden : κ 0 ^ 2 * g 0 ≠ 0 := mul_ne_zero (pow_ne_zero _ hκ0) hg0
  have hρa : AnalyticAt ℂ ρ 0 := (((hκ.pow k).mul hgK).mul (hK.deriv.pow 2)).div ((hκ.pow 2).mul hg) hden
  have hρnorm : ‖ρ 0‖ = 1 := by
    simp [hρ, hK0, norm_div, norm_mul, norm_pow, hκn, hK1, norm_ne_zero_iff.2 hg0]
  have hgne : ∀ᶠ x in 𝓝 (0 : ℂ), g x ≠ 0 := hg.continuousAt.eventually_ne hg0
  have hqg : ∀ᶠ x in 𝓝[≠] (0 : ℂ), q x = x ^ k * g x / x ^ 2 := by
    filter_upwards [hq, hhg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2 h3
    have h3 : x ≠ 0 := h3
    rw [eq_div_iff (pow_ne_zero 2 h3), mul_comm, ← h1, h2]; simp
  have hρq : ∀ᶠ x in 𝓝[≠] (0 : ℂ), ρ x = q (K x) * deriv K x ^ 2 / q x := by
    filter_upwards [hqg, hKp.eventually hqg, hKκ.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      hκne.filter_mono nhdsWithin_le_nhds, hgne.filter_mono nhdsWithin_le_nhds] with x h1 h2 h3 h4 h5 h6
    have h4 : x ≠ 0 := h4
    rw [h1, h2]
    simp only [hρ]
    have : K x ^ k = x ^ k * κ x ^ k := by rw [h3, mul_pow]
    rw [this]
    have h7 : K x ^ 2 = x ^ 2 * κ x ^ 2 := by rw [h3, mul_pow]
    rw [h7]; field_simp
  have hρreal : ∀ᶠ x in 𝓝[≠] (0 : ℂ), (ρ x).im = 0 ∧ 0 ≤ (ρ x).re := by
    filter_upwards [hρq, hr] with x hx hy
    rw [hx]; exact hy
  have hρc := hρa.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have hi : (ρ 0).im = 0 := tendsto_nhds_unique
    (Complex.continuous_im.continuousAt.tendsto.comp hρc)
    (tendsto_const_nhds.congr' (hρreal.mono fun x hx => hx.1.symm))
  have hnon : 0 ≤ (ρ 0).re := ge_of_tendsto
    (Complex.continuous_re.continuousAt.tendsto.comp hρc) (hρreal.mono fun x hx => hx.2)
  have hρ0 : ρ 0 = 1 := by
    have he : ρ 0 = ((ρ 0).re : ℂ) := Complex.ext (by simp) (by simpa using hi)
    rw [he, Complex.norm_real, Real.norm_of_nonneg hnon] at hρnorm
    rw [he, hρnorm]; norm_num
  have him : ∀ᶠ x in 𝓝 (0 : ℂ), (ρ x).im = 0 := by
    have hz := hρreal.mono fun x hx => hx.1
    rw [eventually_nhdsWithin_iff] at hz
    filter_upwards [hz] with x hx
    by_cases h : x = 0
    · simpa [h] using hi
    · exact hx h
  have hρ1 := GeneralMultibrot.Levin.analyticAt_eventually_eq_of_im_zero hρa him
  rw [hρ0] at hρ1
  filter_upwards [hρ1.filter_mono nhdsWithin_le_nhds, hρq, hqg,
      hgne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x h1 h2 h3 h4 hx
  have hx0 : x ≠ 0 := hx
  have hqx : q x ≠ 0 := by rw [h3]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hx0) h4) (pow_ne_zero _ hx0)
  have he : q (K x) * deriv K x ^ 2 / q x = 1 := h2.symm.trans h1
  exact (div_eq_iff hqx).1 he |>.trans (one_mul _)

/-- A local meromorphic differential identity propagates to every
punctured neighborhood. Adapted from Kurik NoTwins.pull_identity. -/
theorem polynomial_pullback_identity_global (P : Polynomial ℂ) (Q : ℂ → ℂ)
    (hQ : ∀ x, MeromorphicAt Q x)
    (h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), Q (P.eval w) * deriv P.eval w^2 = Q w) :
    ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, Q (P.eval w) * deriv P.eval w^2 = Q w := by
  let D := fun w => Q (P.eval w) * deriv P.eval w^2 - Q w
  have hmer : MeromorphicOn D univ := fun z hz => by
    have ha : AnalyticAt ℂ P.eval z := (AnalyticOnNhd.eval_polynomial P) z (mem_univ z)
    have hQp : MeromorphicAt (Q ∘ (fun x : ℂ => P.eval x)) z :=
      (hQ (P.eval z)).comp_analyticAt (g := fun x : ℂ => P.eval x) ha
    exact (hQp.mul (ha.deriv.meromorphicAt.pow 2)).sub (hQ z)
  have h0 : meromorphicOrderAt D 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [h] with w hw
    change Q (P.eval w) * deriv P.eval w^2 - Q w = 0
    rw [hw, sub_self]
  intro z
  have htop := hmer.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (mem_univ 0) (mem_univ z) h0
  rw [meromorphicOrderAt_eq_top_iff] at htop
  filter_upwards [htop] with w hw
  exact sub_eq_zero.1 hw

/-- A finite normalized meromorphic limit with a retained double pole
cannot be invariant under a nonlinear polynomial. -/
theorem polynomial_double_pole_limit_obstruction (P : Polynomial ℂ) (Q h : ℂ → ℂ)
    (hdeg : 2 ≤ P.natDegree) (hP0 : P.eval 0 = 0)
    (hd : P.derivative.eval 0 ≠ 0)
    (hQa : ∀ a ≠ 0, AnalyticAt ℂ Q a)
    (hh : AnalyticAt ℂ h 0) (hh0 : h 0 ≠ 0)
    (hQ : ∀ᶠ x in 𝓝[≠] (0 : ℂ), h x = x^2*Q x)
    (hinv : ∀ᶠ w in 𝓝[≠] (0 : ℂ), Q (P.eval w) * deriv P.eval w^2 = Q w) : False := by
  have he : Q =ᶠ[𝓝[≠] (0 : ℂ)] (fun x => x^(-2 : ℤ)*h x) := by
    filter_upwards [hQ, self_mem_nhdsWithin] with x hx hne
    have hn : x ≠ 0 := hne
    rw [zpow_neg, hx]
    field_simp
  have hmer : MeromorphicAt Q 0 := ((MeromorphicAt.id (0 : ℂ)).zpow (-2) |>.mul hh.meromorphicAt).congr he.symm
  have hor : meromorphicOrderAt Q 0 = (-2 : ℤ) := by
    apply (meromorphicOrderAt_eq_int_iff hmer).2
    refine ⟨h, hh, hh0, ?_⟩
    filter_upwards [he] with z hz
    simpa only [sub_zero, smul_eq_mul] using hz
  have hmerall : ∀ a, MeromorphicAt Q a := fun a => by
    by_cases ha : a = 0
    · simpa [ha] using hmer
    · exact (hQa a ha).meromorphicAt
  exact polynomial_no_single_double_pole P Q hdeg hP0 hd hmer hor hQa
    (fun a ha => (polynomial_pullback_identity_global P Q hmerall hinv a).mono fun x hx => hx.symm)

/-- An affine (possibly initially only punctured) limit cannot give a
nonzero invariant differential. -/
theorem polynomial_local_affine_limit_obstruction (P : Polynomial ℂ) (Q : ℂ → ℂ) (A B : ℂ)
    (hdeg : 2 ≤ P.natDegree) (hP0 : P.eval 0 = 0)
    (hd : P.derivative.eval 0 ≠ 0) (hn : A ≠ 0 ∨ B ≠ 0)
    (hQ : ∀ a ≠ 0, Q a = A+B*a)
    (hinv : ∀ᶠ w in 𝓝[≠] (0 : ℂ), Q (P.eval w) * deriv P.eval w^2 = Q w) : False := by
  let F := fun w : ℂ => A+B*w
  have he : ∀ᶠ w in 𝓝[≠] (0 : ℂ), P.eval w ≠ 0 := by
    have ht := (P.hasDerivAt 0).eventually_ne hd (c := P.eval 0)
    rwa [hP0] at ht
  have hF : ∀ᶠ w in 𝓝[≠] (0 : ℂ), F (P.eval w) * deriv P.eval w^2 = F w := by
    filter_upwards [hinv, he, self_mem_nhdsWithin] with w hw hne hne'
    rw [hQ _ hne, hQ _ hne'] at hw
    exact hw
  have hall := polynomial_pullback_identity_global P F
      (fun a => (show AnalyticAt ℂ F a by dsimp [F]; fun_prop).meromorphicAt) hF
  have hp : ∀ a, A+B*a = (A+B*P.eval a)*deriv P.eval a^2 := by
    intro a
    have ha : AnalyticAt ℂ P.eval a := (AnalyticOnNhd.eval_polynomial P) a (mem_univ a)
    have hc : ContinuousAt (fun x => F (P.eval x)*deriv P.eval x^2) a :=
      ((show ContinuousAt F (P.eval a) by dsimp [F]; fun_prop).comp (f := fun x : ℂ => P.eval x) ha.continuousAt).mul
        (ha.deriv.continuousAt.pow 2)
    have hf : ContinuousAt F a := by dsimp [F]; fun_prop
    exact (tendsto_nhds_unique
      (hc.tendsto.mono_left nhdsWithin_le_nhds)
      ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ((hall a).mono fun w hw => hw.symm))).symm
  exact hn.elim (fun h => h (polynomial_no_affine_differential P A B hdeg hp).1)
    (fun h => h (polynomial_no_affine_differential P A B hdeg hp).2)

open UnboundedNearNeutralExtraction

/-- For isolated normalized cycle phases, any meromorphic limit with
one remaining pole and uniformly nonzero double-pole coefficient
is incompatible with a nonlinear polynomial return (also when the
mass normalization diverges, giving an affine rather than a polar
limit). No restriction on the degree of the limiting polynomial. -/
theorem isolated_phase_polynomial_limit_obstruction {ι : Type*} {𝒰 : Ultrafilter ι}
    {κ : ι → Type} [∀ n, Fintype (κ n)] {e : ∀ n, κ n → ℂ}
    {w : ι → ℂ} {a : ∀ n, κ n → ℂ} {σ : ℝ} {N : ι → ℝ} {q : ℂ → ℂ}
    (L : PLim 𝒰 e w a ({0} : Set ℂ) σ N q)
    (hσ : 0 < σ) (i₀ : ∀ n, κ n) (h0 : ∀ n, e n (i₀ n) = 0)
    (hlow : ∃ k > 0, ∀ᶠ n in 𝒰, k ≤ ‖w n‖)
    (P : Polynomial ℂ) (hdeg : 2 ≤ P.natDegree)
    (hP0 : P.eval 0 = 0) (hP1 : ‖P.derivative.eval 0‖ = 1)
    (hreal : ∀ᶠ x in 𝓝[≠] (0 : ℂ),
      (q (P.eval x)*deriv P.eval x^2/q x).im = 0 ∧
      0 ≤ (q (P.eval x)*deriv P.eval x^2/q x).re) : False := by
  have hsep : ∀ x ∈ ({0} : Set ℂ), ∀ y ∈ ({0} : Set ℂ),
      x ≠ y → σ ≤ ‖x-y‖ := by simp
  obtain ⟨h, hh, hq, hne⟩ := L.germ hσ i₀ h0 (by simp) hsep
    (let ⟨k,hk,hk'⟩ := hlow; ⟨k,hk,hk'.mono fun n hn => Or.inl hn⟩)
  have hP : AnalyticOnNhd ℂ P.eval univ := AnalyticOnNhd.eval_polynomial P
  have hP' := (P.hasDerivAt 0).deriv
  have hu : ‖deriv P.eval 0‖ = 1 := hP' ▸ hP1
  have hd : P.derivative.eval 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hP1]; norm_num)
  have hinv := unit_multiplier_positive_pullback hh hq hne (hP 0 (mem_univ _)) hP0 hu hreal
  by_cases hN : Tendsto N 𝒰 atTop
  · obtain ⟨A,B,hn,hq'⟩ := L.affine hN
    exact polynomial_local_affine_limit_obstruction P q A B hdeg hP0 hd hn
      (fun x hx => hq' x hx) hinv
  · obtain ⟨M,hM⟩ := (bdd_or_atTop 𝒰 N).resolve_right hN
    obtain ⟨H,Hd,Hq,Hlim,_⟩ := L.pole 0 (by simp) i₀ (by simp only [h0]; exact tendsto_const_nhds)
    have ha : AnalyticAt ℂ H 0 := Hd.analyticAt (ball_mem_nhds _ (by positivity : 0 < σ/4))
    have hev : ∀ᶠ x in 𝓝[≠] (0 : ℂ), H x = x^2*q x := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) (by positivity : 0<σ/4)),
        self_mem_nhdsWithin] with x hx hx'
      simpa using Hq x hx hx'
    have hH0 : H 0 ≠ 0 := by
      intro hzero
      rw [hzero] at Hlim
      obtain ⟨k,hk,hk'⟩ := hlow
      obtain ⟨n0,hn0⟩ := hM.exists
      have hMpos : 0<M := by linarith [L.one_le n0]
      obtain ⟨n,hn1,hn2,hn3⟩ := ((Metric.tendsto_nhds.1 Hlim (k/M) (by positivity)).and
        (hk'.and hM)).exists
      have hNpos : 0<N n := by linarith [L.one_le n]
      have hnc : ‖(N n : ℂ)‖ = N n := by rw [Complex.norm_real,Real.norm_of_nonneg hNpos.le]
      rw [dist_zero_right, norm_div, hnc, div_lt_div_iff₀ hNpos hMpos] at hn1
      nlinarith
    have hQa : ∀ a ≠ 0, AnalyticAt ℂ q a := fun a ha =>
      L.diff.analyticAt (isClosed_singleton.isOpen_compl.mem_nhds ha)
    exact polynomial_double_pole_limit_obstruction P q H hdeg hP0 hd hQa ha hH0 hev hinv

end GeneralMultibrot
