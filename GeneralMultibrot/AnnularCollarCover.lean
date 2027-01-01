/-
Private general-degree Multibrot annular collar formalization. The analytic
local-collar interface is inspired by Kaarel Kurik, mandelbrot-mlc pinned
revision 1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/FunnelFacts.lean,
MLC/WdB.lean (actual covering and low-collar marking); Apache-2.0.
The actual collar covering below is derived from a periodic holomorphic strip
parametrization with fibers modulo integer deck shifts. This is distinct
from constructing a uniformization of a specified physical annulus or
selecting which physical end corresponds to the lower strip end.
-/
module
public import GeneralMultibrot.AnnularMarking
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Analysis.Complex.CoveringMap

@[expose] public section

open Set Filter Topology Complex Metric
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularTurnLift GeneralMultibrot.AnnularMarking

namespace GeneralMultibrot.AnnularCollarCover

/-- Integral deck translation action on the actual vertical strip. -/
@[instance_reducible] def deckAction (h : ℝ) : AddAction ℤ (verticalStrip h) where
  vadd n z := ⟨(z : ℂ) + (n : ℂ) * I, strip_add_int_deck z.2 n⟩
  zero_vadd z := Subtype.ext (by change (z : ℂ) + ((0 : ℤ) : ℂ) * I = z; simp)
  add_vadd n m z := Subtype.ext (by
    change (z : ℂ) + ((n + m : ℤ) : ℂ) * I = ((z : ℂ) + (m : ℂ) * I) + (n : ℂ) * I
    push_cast
    ring)

/-- All signed deck translations preserve a periodic strip map. -/
lemma strip_period_int {h : ℝ} {P : ℂ → ℂ}
    (hp : ∀ z ∈ verticalStrip h, P (z + I) = P z)
    {z : ℂ} (hz : z ∈ verticalStrip h) (n : ℤ) : P (z + (n : ℂ) * I) = P z := by
  have hnat : ∀ {z : ℂ}, z ∈ verticalStrip h → ∀ (j : ℕ), P (z + (j : ℂ) * I) = P z := by
    intro z hz j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show z + ((j + 1 : ℕ) : ℂ) * I = (z + (j : ℂ) * I) + I by push_cast; ring,
        hp _ (strip_add_nat_deck hz j), ih]
  cases n with
  | ofNat j => simpa using hnat hz j
  | negSucc j =>
    have hz' := strip_add_int_deck hz (Int.negSucc j)
    have e := hnat hz' (j + 1)
    have he : z + (Int.negSucc j : ℂ) * I + ((j + 1 : ℕ) : ℂ) * I = z := by push_cast; ring
    rw [he] at e
    exact e.symm

/-- Actual local open mapping consequence of the nonzero derivative, for an
    arbitrary open subset U of the strip. -/
lemma strip_holo_image_open {h : ℝ} {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (verticalStrip h))
    (hderiv : ∀ z ∈ verticalStrip h, deriv P z ≠ 0)
    {U : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ verticalStrip h) : IsOpen (P '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have ha := hP.analyticAt ((strip_open h).mem_nhds (hsub hz))
  rw [← ha.hasStrictDerivAt.map_nhds_eq (hderiv z (hsub hz))]
  exact image_mem_map (hU.mem_nhds hz)

/-- The restriction of P to the strip, with its *actual* image as codomain,
    is an open quotient map. -/
lemma strip_image_isQuotientMap {h : ℝ} {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (verticalStrip h))
    (hderiv : ∀ z ∈ verticalStrip h, deriv P z ≠ 0) :
    IsQuotientMap (fun z : verticalStrip h => (⟨P z, mem_image_of_mem P z.2⟩ : P '' verticalStrip h)) := by
  let f : verticalStrip h → P '' verticalStrip h := fun z => ⟨P z, mem_image_of_mem P z.2⟩
  have hcont : Continuous f := (continuousOn_iff_continuous_domRestrict.1 hP.continuousOn).subtype_mk _
  have hsurj : Function.Surjective f := by
    rintro ⟨w, z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, rfl⟩
  have hopen : IsOpenMap f := by
    intro U hU
    obtain ⟨O, hO, hEq⟩ := isOpen_induced_iff.mp hU
    have hOO : IsOpen (verticalStrip h ∩ O) := (strip_open h).inter hO
    have him : IsOpen (P '' (verticalStrip h ∩ O)) := strip_holo_image_open hP hderiv hOO inter_subset_left
    have he : f '' U = Subtype.val ⁻¹' (P '' (verticalStrip h ∩ O)) := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, ⟨z.2, by rw [← hEq] at hz; exact hz⟩, rfl⟩
      · rintro ⟨z, hz, hw⟩
        exact ⟨⟨z, hz.1⟩, by rw [← hEq]; exact hz.2, Subtype.ext hw⟩
    rw [he]
    exact him.preimage continuous_subtype_val
  exact hopen.isQuotientMap hcont hsurj

/-- Actual low-collar covering from holomorphy, noncritical derivative,
    period I, and fiber uniqueness modulo deck translation. The ℤ-action
    has disjoint translates of a small metric ball, so the restricted open
    quotient map is a true covering. No covering assertion is postulated. -/
theorem strip_cover_of_periodic_holo {h : ℝ} (hh : 0 < h) {P : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P (verticalStrip h))
    (hderiv : ∀ z ∈ verticalStrip h, deriv P z ≠ 0)
    (hper : ∀ z ∈ verticalStrip h, P (z + I) = P z)
    (hFib : ∀ u ∈ verticalStrip h, ∀ v ∈ verticalStrip h,
      P u = P v → ∃ n : ℤ, v = u + (n : ℂ) * I) :
    AnnularStripCover h (P '' verticalStrip h) P := by
  let : AddAction ℤ (verticalStrip h) := deckAction h
  let f : verticalStrip h → P '' verticalStrip h := fun z => ⟨P z, mem_image_of_mem P z.2⟩
  have hq : IsAddQuotientCoveringMap f ℤ := by
    refine ⟨strip_image_isQuotientMap hP hderiv, ⟨?_⟩, ?_, ?_⟩
    · intro n
      change Continuous (fun z : verticalStrip h => (⟨(z : ℂ) + (n : ℂ) * I, _⟩ : verticalStrip h))
      exact (continuous_subtype_val.add continuous_const).subtype_mk _
    · intro u v
      constructor
      · intro he
        obtain ⟨n, hn⟩ := hFib v v.2 u u.2 (congrArg Subtype.val he).symm
        exact ⟨n, Subtype.ext hn.symm⟩
      · rintro ⟨n, rfl⟩
        exact Subtype.ext (strip_period_int hper v.2 n)
    · intro z
      refine ⟨Metric.ball z (1 / 4 : ℝ), Metric.ball_mem_nhds z (by norm_num), ?_⟩
      intro n hn
      rcases hn with ⟨v, ⟨u, hu, huv⟩, hv⟩
      have hdist : dist (v : ℂ) (u : ℂ) = |(n : ℝ)| := by
        have he : (v : ℂ) = (u : ℂ) + (n : ℂ) * I := (congrArg Subtype.val huv).symm
        rw [dist_eq_norm, he, add_sub_cancel_left, norm_mul, norm_intCast, norm_I, mul_one]
      have hu' : dist (u : ℂ) (z : ℂ) < 1 / 4 := hu
      have hv' : dist (v : ℂ) (z : ℂ) < 1 / 4 := hv
      have htri := dist_triangle (v : ℂ) (z : ℂ) (u : ℂ)
      rw [hdist, dist_comm (z : ℂ) (u : ℂ)] at htri
      obtain ⟨hneg, hpos⟩ := abs_lt.mp (show |(n : ℝ)| < 1 by linarith)
      have hneg' : (-1 : ℤ) < n := by exact_mod_cast hneg
      have hpos' : n < 1 := by exact_mod_cast hpos
      omega
  exact ⟨hh, fun z hz => mem_image_of_mem _ hz, hq.isCoveringMap, hP, hderiv, hper⟩


/-! A conformal parametrization of a concrete round annulus produces exactly
an annular collar cover. Its marked physical winding is separate: it is not
a consequence of holomorphy alone (the annulus admits an end-exchanging
holomorphic inversion). -/

/-- Unit-deck-period round annulus of modulus h. -/
def roundAnnulus (h : ℝ) : Set ℂ := {w | 1 < ‖w‖ ∧ ‖w‖ < Real.exp (2 * Real.pi * h)}

/-- Normalized actual complex exponential. -/
noncomputable def annularExp (s : ℂ) : ℂ := exp (2 * (Real.pi : ℂ) * s)

lemma roundAnnulus_open (h : ℝ) : IsOpen (roundAnnulus h) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma annularExp_maps {h : ℝ} {s : ℂ} (hs : s ∈ verticalStrip h) : annularExp s ∈ roundAnnulus h := by
  have he : ((2 * (Real.pi : ℂ)) * s).re = 2 * Real.pi * s.re := by simp
  have hp : 0 < 2 * Real.pi := by positivity
  have h1 : 0 < s.re := hs.1
  have h2 : s.re < h := hs.2
  change 1 < ‖annularExp s‖ ∧ ‖annularExp s‖ < Real.exp (2 * Real.pi * h)
  rw [annularExp, Complex.norm_exp, he]
  exact ⟨Real.one_lt_exp_iff.mpr (mul_pos hp h1), Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left h2 hp)⟩

/-- The physical image of the strip is the whole round annulus, not a sector
    or artificial choice of an argument. -/
theorem annularExp_image (h : ℝ) : annularExp '' verticalStrip h = roundAnnulus h := by
  apply Set.Subset.antisymm
  · rintro w ⟨s, hs, he⟩
    rw [← he]
    exact annularExp_maps hs
  intro w hw
  have h1 : 1 < ‖w‖ := hw.1
  have h2 : ‖w‖ < Real.exp (2 * Real.pi * h) := hw.2
  have hn : 0 < ‖w‖ := lt_trans zero_lt_one h1
  have hw0 : w ≠ 0 := norm_pos_iff.mp hn
  have hp' : 0 < 2 * Real.pi := by positivity
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hp'.ne'
  let s := log w / (2 * (Real.pi : ℂ))
  have hsre : s.re = Real.log ‖w‖ / (2 * Real.pi) := by
    dsimp [s]
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      div_ofReal_re, log_re]
  have hlog1 : 0 < Real.log ‖w‖ := Real.log_pos h1
  have hlog2 : Real.log ‖w‖ < 2 * Real.pi * h := by
    calc
      Real.log ‖w‖ < Real.log (Real.exp (2 * Real.pi * h)) := Real.log_lt_log hn h2
      _ = _ := Real.log_exp _
  have hs : s ∈ verticalStrip h := by
    change 0 < s.re ∧ s.re < h
    rw [hsre]
    exact ⟨div_pos hlog1 hp', (div_lt_iff₀ hp').mpr (by rwa [mul_comm])⟩
  refine ⟨s, hs, ?_⟩
  unfold annularExp s
  rw [show 2 * (Real.pi : ℂ) * (log w / (2 * (Real.pi : ℂ))) = log w by field_simp, exp_log hw0]

lemma annularExp_period (s : ℂ) : annularExp (s + I) = annularExp s := by
  unfold annularExp
  rw [mul_add, exp_add, exp_two_pi_mul_I, mul_one]

/-- Full complex fibers of the normalized exponential are precisely integer
    deck translates, globally. -/
lemma annularExp_eq_imp_deck {z w : ℂ} (he : annularExp z = annularExp w) :
    ∃ n : ℤ, w = z + (n : ℂ) * I := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp he.symm
  have hp0 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hp0
  refine ⟨n, mul_left_cancel₀ hp ?_⟩
  linear_combination hn

lemma annularExp_deriv (s : ℂ) :
    HasDerivAt annularExp ((2 * (Real.pi : ℂ)) * annularExp s) s := by
  change HasDerivAt (fun z : ℂ => exp (2 * (Real.pi : ℂ) * z)) _ s
  simpa [Function.comp_def, annularExp, mul_comm] using
    (Complex.hasDerivAt_exp (2 * (Real.pi : ℂ) * s)).comp s
      ((hasDerivAt_id s).const_mul (2 * (Real.pi : ℂ)))

lemma annularExp_deriv_ne (s : ℂ) : deriv annularExp s ≠ 0 := by
  rw [(annularExp_deriv s).deriv]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact mul_ne_zero (mul_ne_zero (by norm_num) hp) (exp_ne_zero _)

/-- Concrete exact round annular covering in the Mathlib covering-map sense. -/
theorem round_annular_strip_cover {h : ℝ} (hh : 0 < h) : AnnularStripCover h (roundAnnulus h) annularExp := by
  rw [← annularExp_image]
  exact strip_cover_of_periodic_holo hh (fun s _ => (annularExp_deriv s).differentiableAt.differentiableWithinAt)
    (fun s _ => annularExp_deriv_ne s) (fun s _ => annularExp_period s)
    (fun _ _ _ _ => annularExp_eq_imp_deck)

/-- A conformal equivalence supplied on a concrete collar annulus, onto its
    actual physical region Y, yields a universal-strip covering with precise
    fibers modulo the deck period. The holomorphic nonzero-derivative and
    bijective hypotheses are explicit; conformal end/winding orientation is
    deliberately not asserted by this theorem. -/
theorem strip_cover_of_conformal_annulus {h : ℝ} (hh : 0 < h) {Y : Set ℂ} {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (roundAnnulus h))
    (hφd : ∀ w ∈ roundAnnulus h, deriv φ w ≠ 0)
    (hφbij : BijOn φ (roundAnnulus h) Y) :
    AnnularStripCover h Y (φ ∘ annularExp) ∧
      ∀ u ∈ verticalStrip h, ∀ v ∈ verticalStrip h,
        (φ ∘ annularExp) u = (φ ∘ annularExp) v → ∃ n : ℤ, v = u + (n : ℂ) * I := by
  let P := φ ∘ annularExp
  have hEd : DifferentiableOn ℂ annularExp (verticalStrip h) :=
    fun s _ => (annularExp_deriv s).differentiableAt.differentiableWithinAt
  have hP : DifferentiableOn ℂ P (verticalStrip h) := hφ.comp hEd (fun _ hs => annularExp_maps hs)
  have hderiv : ∀ s ∈ verticalStrip h, deriv P s ≠ 0 := by
    intro s hs
    have hd := (hφ.differentiableAt ((roundAnnulus_open h).mem_nhds (annularExp_maps hs))).hasDerivAt
    have H := hd.comp s (annularExp_deriv s)
    change deriv (φ ∘ annularExp) s ≠ 0
    rw [H.deriv]
    exact mul_ne_zero (hφd _ (annularExp_maps hs)) (by simpa [(annularExp_deriv s).deriv] using annularExp_deriv_ne s)
  have hper : ∀ s ∈ verticalStrip h, P (s + I) = P s := fun s _ => by
    change φ (annularExp (s + I)) = φ (annularExp s)
    rw [annularExp_period]
  have hFib : ∀ u ∈ verticalStrip h, ∀ v ∈ verticalStrip h, P u = P v → ∃ n : ℤ, v = u + (n : ℂ) * I :=
    fun u hu v hv he => annularExp_eq_imp_deck (hφbij.injOn (annularExp_maps hu) (annularExp_maps hv) he)
  have him : P '' verticalStrip h = Y := by
    dsimp [P]
    rw [image_comp, annularExp_image]
    exact hφbij.image_eq
  exact ⟨him ▸ strip_cover_of_periodic_holo hh hP hderiv hper hFib, hFib⟩

/-- The actual loop P(s₀+tI) is literally the conformal image of a positively
    parameterized round circle. A provided *physical* winding witness for
    that circle therefore becomes the relevant normalized-strip winding
    witness, without asserting that the chosen conformal map preserves the
    required physical lower end. -/
theorem physical_circle_winding_transport {φ : ℂ → ℂ} {s₀ q : ℂ} {e : ℕ} {L : ℝ → ℂ}
    (W : WindingWitness (fun t : ℝ => φ (annularExp s₀ * exp (2 * (Real.pi : ℂ) * ((t : ℂ) * I)))) q e L) :
    WindingWitness (fun t : ℝ => (φ ∘ annularExp) (s₀ + (t : ℂ) * I)) q e L := by
  refine ⟨W.cont, ?_, W.delta⟩
  intro t ht
  have e := W.log_eq t ht
  simpa [Function.comp_def, annularExp, mul_add, exp_add] using e

end GeneralMultibrot.AnnularCollarCover
