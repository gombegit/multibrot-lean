/-
Private general-degree Multibrot Galois-cover completion.
The local puncture model is independently derived from covering-space lifting
and the actual deck lattice, rather than postulated as part of the
ramification data. Geometric context: Kahn–Lyubich, Quasi-additivity law
in conformal geometry, §§4.6–4.7 (the filled-up Galois cover).
-/
module
public import GeneralMultibrot.AnnularCollarCover
public import Mathlib.GroupTheory.Archimedean

@[expose] public section

open Set Filter Topology Complex
open GeneralMultibrot.AnnularCollarCover

namespace GeneralMultibrot.CyclicPunctureFilling

def leftHalf : Set ℂ := {s | s.re < 0}

def punctDisk : Set ℂ := {w | 0 < ‖w‖ ∧ ‖w‖ < 1}

lemma leftHalf_open : IsOpen leftHalf := isOpen_lt Complex.continuous_re continuous_const

lemma leftHalf_convex : Convex ℝ leftHalf := convex_halfSpace_lt Complex.reLm.isLinear 0

lemma punct_exp_iff (z : ℂ) : annularExp z ∈ punctDisk ↔ z ∈ leftHalf := by
  change 0 < ‖annularExp z‖ ∧ ‖annularExp z‖ < 1 ↔ z.re < 0
  have hp : 0 < 2 * Real.pi := by positivity
  rw [annularExp, Complex.norm_exp, show ((2 * (Real.pi : ℂ)) * z).re = 2 * Real.pi * z.re by simp]
  simp only [Real.exp_pos, true_and, Real.exp_lt_one_iff]
  constructor <;> intro H
  · exact neg_of_mul_neg_right H hp.le
  · exact mul_neg_of_pos_of_neg hp H

noncomputable def halfExp (z : leftHalf) : punctDisk :=
  ⟨annularExp z, (punct_exp_iff z).2 z.2⟩

theorem halfExp_cover : IsCoveringMap halfExp := by
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by exact mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have hf : IsCoveringMapOn annularExp punctDisk := by
    have h := Complex.isCoveringMapOn_exp.comp_homeomorph (Homeomorph.mulLeft₀ _ hp)
    have h' : punctDisk ⊆ ({0}ᶜ : Set ℂ) := by
      intro w hw
      exact mem_compl_singleton_iff.2 (norm_pos_iff.1 hw.1)
    exact (show IsCoveringMapOn annularExp {0}ᶜ from h).mono h'
  have he : leftHalf = annularExp ⁻¹' punctDisk := by ext z; exact (punct_exp_iff z).symm
  convert hf.isCoveringMap_restrictPreimage.comp_homeomorph (Homeomorph.setCongr he) using 1
  ext z
  rfl

theorem halfExp_surjective : Function.Surjective halfExp := by
  intro w
  have hw0 : (w : ℂ) ≠ 0 := norm_pos_iff.1 w.2.1
  let z := log (w : ℂ) / (2 * (Real.pi : ℂ))
  have hp : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)
  have he : annularExp z = w := by
    unfold annularExp z
    rw [show 2 * (Real.pi : ℂ) * (log (w : ℂ) / (2 * (Real.pi : ℂ))) = log (w : ℂ) by field_simp, exp_log hw0]
  have hz : z ∈ leftHalf := (punct_exp_iff z).1 (he ▸ w.2)
  exact ⟨⟨z, hz⟩, Subtype.ext he⟩

/-- Integer turn in the actual simply connected logarithmic half-plane. -/
def translate (n : ℤ) (z : leftHalf) : leftHalf :=
  ⟨(z : ℂ) + (n : ℂ) * I, by
    change ((z : ℂ) + (n : ℂ) * I).re < 0
    have hz : (z : ℂ).re < 0 := z.2
    simpa only [add_re, mul_re, intCast_re, intCast_im, I_re, I_im, mul_zero, zero_mul, sub_self, add_zero] using hz⟩

lemma translate_continuous (n : ℤ) : Continuous (translate n) :=
  (continuous_subtype_val.add continuous_const).subtype_mk _

@[simp] lemma translate_zero (z : leftHalf) : translate 0 z = z := by
  apply Subtype.ext
  simp [translate]

lemma translate_add (n m : ℤ) (z : leftHalf) :
    translate n (translate m z) = translate (n + m) z := by
  apply Subtype.ext
  simp [translate, Int.cast_add]
  ring

lemma translate_exp (n : ℤ) (z : leftHalf) : halfExp (translate n z) = halfExp z := by
  apply Subtype.ext
  change annularExp ((z : ℂ) + (n : ℂ) * I) = annularExp z
  unfold annularExp
  rw [mul_add, exp_add, show 2 * (Real.pi : ℂ) * ((n : ℂ) * I) = (n : ℂ) * (2 * (Real.pi : ℂ) * I) by ring]
  rw [Complex.exp_int_mul, exp_two_pi_mul_I, one_zpow, mul_one]

lemma halfExp_fiber {u v : leftHalf} (he : halfExp u = halfExp v) :
    ∃ n : ℤ, v = translate n u := by
  obtain ⟨n, h⟩ := annularExp_eq_imp_deck (congrArg Subtype.val he)
  exact ⟨n, Subtype.ext h⟩

variable {E : Type*} [TopologicalSpace E] {g : E → punctDisk}

/-- Lifts with the chosen point, and the lift is an actual surjective local
homeomorphism onto the connected component E. -/
theorem universal_lift [PathConnectedSpace E] (hg : IsCoveringMap g)
    (z₀ : leftHalf) (e₀ : E) (he₀ : g e₀ = halfExp z₀) :
    ∃ T : C(leftHalf, E), T z₀ = e₀ ∧ g ∘ T = halfExp ∧
      Function.Surjective T ∧ IsLocalHomeomorph T := by
  have : ContractibleSpace leftHalf := leftHalf_convex.contractibleSpace ⟨z₀, z₀.2⟩
  have : LocallyPathConnectedSpace leftHalf := leftHalf_open.locallyPathConnectedSpace
  obtain ⟨T, ⟨h0,hT⟩, -⟩ := hg.existsUnique_continuousMap_lifts
    ⟨halfExp, halfExp_cover.continuous⟩ z₀ e₀ he₀
  change g ∘ T = halfExp at hT
  refine ⟨T,h0,hT,?_,IsLocalHomeomorph.of_comp (hT ▸ halfExp_cover.isLocalHomeomorph)
    hg.isLocalHomeomorph T.continuous⟩
  intro e
  let P := PathConnectedSpace.somePath e₀ e
  let Q : C(unitInterval, punctDisk) := (⟨g, hg.continuous⟩ : C(E,punctDisk)).comp P.toContinuousMap
  have hQ0 : Q 0 = halfExp z₀ := by simpa [Q] using he₀
  let L := halfExp_cover.liftPath Q z₀ hQ0
  have hL : halfExp ∘ L = Q := halfExp_cover.liftPath_lifts Q z₀ hQ0
  have hL0 : L 0 = z₀ := halfExp_cover.liftPath_zero Q z₀ hQ0
  have hs : (T ∘ L) = P := by
    refine hg.eq_of_comp_eq (T.continuous.comp L.continuous) P.continuous ?_ 0 ?_
    · rw [← Function.comp_assoc, hT, hL]
      rfl
    · simp [Function.comp_apply,hL0,h0]
  exact ⟨L 1, by simpa using congrFun hs 1⟩

/-- Equality at one point promotes the integral shift to a global period:
this is actual covering uniqueness, not an arbitrary dynamical equation. -/
theorem period_of_equality (hg : IsCoveringMap g) (T : C(leftHalf,E))
    (hT : g ∘ T = halfExp) (n : ℤ) (z : leftHalf)
    (he : T (translate n z) = T z) :
    ∀ w, T (translate n w) = T w := by
  have : PreconnectedSpace leftHalf := isPreconnected_iff_preconnectedSpace.1 leftHalf_convex.isPreconnected
  have H : T ∘ translate n = T := hg.eq_of_comp_eq
    (T.continuous.comp (translate_continuous n)) T.continuous
    (by rw [← Function.comp_assoc,hT]; exact funext (translate_exp n)) z he
  exact congrFun H

/-- The actual deck subgroup of a connected finite punctured-disk cover. -/
def periods (T : leftHalf → E) : AddSubgroup ℤ where
  carrier := {n | ∀ w, T (translate n w) = T w}
  zero_mem' := by simp
  add_mem' := by
    intro n m hn hm w
    rw [← translate_add]
    exact (hn _).trans (hm _)
  neg_mem' := by
    intro n hn w
    have h := hn (translate (-n) w)
    rwa [translate_add, add_neg_cancel, translate_zero, eq_comm] at h

omit [TopologicalSpace E] in
lemma period_mem (T : leftHalf → E) (n : ℤ) :
    n ∈ periods T ↔ ∀ w, T (translate n w) = T w := Iff.rfl

/-- A finite actual fiber forces a positive deck period. -/
theorem exists_pos_period (hg : IsCoveringMap g) (T : C(leftHalf,E))
    (hT : g ∘ T = halfExp) (z₀ : leftHalf)
    [Finite (g ⁻¹' {halfExp z₀})] :
    ∃ r : ℕ, 0 < r ∧ (r : ℤ) ∈ periods T := by
  classical
  let F : ℕ → g ⁻¹' {halfExp z₀} := fun n => ⟨T (translate (n : ℤ) z₀), by
    change g (T (translate (n : ℤ) z₀)) = halfExp z₀
    exact (congrFun hT _).trans (translate_exp _ _)⟩
  have hn : ¬ Function.Injective F := fun he => by
    have : Finite ℕ := Finite.of_injective F he
    exact not_finite ℕ
  obtain ⟨n,m,he,hnm⟩ := Function.not_injective_iff.mp hn
  have hneq : (n : ℤ) ≠ (m : ℤ) := by exact_mod_cast hnm
  have he' : T (translate ((m : ℤ) - n) (translate n z₀)) = T (translate n z₀) := by
    rw [translate_add, sub_add_cancel]
    exact (congrArg Subtype.val he).symm
  have hp : (m : ℤ) - n ∈ periods T := period_of_equality hg T hT _ _ he'
  by_cases hs : 0 < (m : ℤ) - n
  · refine ⟨((m : ℤ) - n).toNat, by omega, ?_⟩
    rwa [Int.toNat_of_nonneg hs.le]
  · have hh : 0 < (n : ℤ) - m := by omega
    refine ⟨((n : ℤ) - m).toNat, by omega, ?_⟩
    rw [Int.toNat_of_nonneg hh.le]
    exact (show (n : ℤ) - m = -((m : ℤ) - n) by ring) ▸ (periods T).neg_mem hp

/-- The exact deck subgroup comes from its least positive period r, not
from a chosen bound for the size of a global polynomial iterate. -/
theorem exists_period_generator (hg : IsCoveringMap g) (T : C(leftHalf,E))
    (hT : g ∘ T = halfExp) (z₀ : leftHalf)
    [Finite (g ⁻¹' {halfExp z₀})] :
    ∃ r : ℕ, 0 < r ∧ periods T = AddSubgroup.zmultiples (r : ℤ) := by
  classical
  let h := exists_pos_period hg T hT z₀
  let r := Nat.find h
  have hr := Nat.find_spec h
  refine ⟨r,hr.1, (AddSubgroup.zmultiples_eq_of_isLeast_mem_and_pos (H := periods T)
    (a := (r : ℤ)) ?_).symm⟩
  refine ⟨⟨hr.2, by exact_mod_cast hr.1⟩, ?_⟩
  intro n hn
  have hn0 : 0 < n := hn.2
  have hn' : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0.le
  have hm : r ≤ n.toNat := Nat.find_min' h ⟨by omega, by simpa only [hn'] using hn.1⟩
  omega

/-- Full actual fibers of the lift consist exactly of lattice translates by
r, where r is the true cyclic ramification period. -/
theorem lift_fiber_iff (hg : IsCoveringMap g) (T : C(leftHalf,E))
    (hT : g ∘ T = halfExp) {r : ℕ}
    (hr : periods T = AddSubgroup.zmultiples (r : ℤ)) (u v : leftHalf) :
    T u = T v ↔ ∃ n : ℤ, v = translate (n * (r : ℤ)) u := by
  constructor
  · intro he
    have hbase : halfExp u = halfExp v := by
      rw [← hT, Function.comp_apply, Function.comp_apply, he]
    obtain ⟨n, rfl⟩ := halfExp_fiber hbase
    have hp : n ∈ periods T := period_of_equality hg T hT n u he.symm
    rw [hr, AddSubgroup.mem_zmultiples_iff] at hp
    obtain ⟨k,hk⟩ := hp
    exact ⟨k, by rw [← hk]; simp⟩
  · rintro ⟨n,rfl⟩
    have hp : n * (r : ℤ) ∈ periods T := by
      rw [hr, AddSubgroup.mem_zmultiples_iff]
      exact ⟨n, by simp⟩
    exact (hp u).symm

/-- The cyclic period r equals the actual sheet count above the marked
basepoint; all fibers of the finite cover then have this same cardinality. -/
theorem period_eq_sheet_count (hg : IsCoveringMap g) (T : C(leftHalf,E))
    (hT : g ∘ T = halfExp) (hTs : Function.Surjective T) {r : ℕ}
    (hr : 0 < r) (hperiod : periods T = AddSubgroup.zmultiples (r : ℤ))
    (z₀ : leftHalf) : Nat.card (g ⁻¹' {halfExp z₀}) = r := by
  classical
  let F : Fin r → g ⁻¹' {halfExp z₀} := fun j =>
    ⟨T (translate (j : ℤ) z₀), (congrFun hT _).trans (translate_exp _ _)⟩
  have hF : Function.Bijective F := by
    constructor
    · intro j k h
      have h' : T (translate (j : ℤ) z₀) = T (translate (k : ℤ) z₀) :=
        congrArg Subtype.val h
      obtain ⟨n,hn⟩ := (lift_fiber_iff hg T hT hperiod _ _).mp h'
      rw [translate_add] at hn
      have he := congrArg (fun z : leftHalf => (z : ℂ).im) hn
      simp only [translate, add_im, mul_im, intCast_re, intCast_im, I_re, I_im, mul_one,
        zero_mul, mul_zero, add_zero, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        add_re, mul_re, natCast_re, natCast_im, sub_zero] at he
      have he' : (k : ℤ) = n * (r : ℤ) + (j : ℤ) := by
        exact_mod_cast (show ((k : ℕ) : ℝ) = (n : ℝ) * r + (j : ℕ) by linarith)
      have hk : (k : ℤ) < (r : ℤ) := by exact_mod_cast k.isLt
      have hj : (j : ℤ) < (r : ℤ) := by exact_mod_cast j.isLt
      have hz : n * (r : ℤ) = 0 := by
        by_cases hp : 0 ≤ n
        · by_cases hp' : n = 0
          · simp [hp']
          · have H : (1 : ℤ) ≤ n := by omega
            have H' := mul_le_mul_of_nonneg_right H (show 0 ≤ (r : ℤ) by positivity)
            omega
        · have H : n ≤ -1 := by omega
          have H' := mul_le_mul_of_nonneg_right H (show 0 ≤ (r : ℤ) by positivity)
          omega
      apply Fin.ext
      omega
    · intro e
      obtain ⟨z,hz⟩ := hTs (e : E)
      have he : halfExp z₀ = halfExp z := by
        rw [← congrFun hT z]
        change halfExp z₀ = g (T z)
        rw [hz]
        exact e.2.symm
      obtain ⟨n,rfl⟩ := halfExp_fiber he
      let m : ℤ := n % (r : ℤ)
      have hm0 : 0 ≤ m := Int.emod_nonneg _ (by exact_mod_cast hr.ne')
      have hm1 : m < (r : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hr)
      let j : Fin r := ⟨m.toNat,by omega⟩
      refine ⟨j,Subtype.ext ?_⟩
      change T (translate (j : ℤ) z₀) = e
      rw [← hz]
      apply (lift_fiber_iff hg T hT hperiod _ _).mpr
      refine ⟨n / (r : ℤ), ?_⟩
      rw [translate_add]
      congr 1
      have hj : (j : ℤ) = m := Int.toNat_of_nonneg hm0
      rw [hj]
      exact (Int.ediv_mul_add_emod n (r : ℤ)).symm
  simpa only [Nat.card_fin] using (Nat.card_congr (Equiv.ofBijective F hF)).symm

/-- Positive radial scaling is a genuine homeomorphism of the half-plane. -/
noncomputable def scaleHalf (r : ℕ) (hr : 0 < r) : leftHalf ≃ₜ leftHalf where
  toFun z := ⟨(r : ℂ) * (z : ℂ), by
    change ((r : ℂ) * (z : ℂ)).re < 0
    rw [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hr) z.2⟩
  invFun z := ⟨((((r : ℝ)⁻¹ : ℝ) : ℂ) * (z : ℂ)), by
    change ((((r : ℝ)⁻¹ : ℝ) : ℂ) * (z : ℂ)).re < 0
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (by exact_mod_cast hr)) z.2⟩
  left_inv z := by
    apply Subtype.ext
    change (((r : ℝ)⁻¹ : ℝ) : ℂ) * ((r : ℂ) * (z : ℂ)) = z
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hr.ne'), one_mul]
  right_inv z := by
    apply Subtype.ext
    change (r : ℂ) * ((((r : ℝ)⁻¹ : ℝ) : ℂ) * (z : ℂ)) = z
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hr.ne'), one_mul]
  continuous_toFun := (continuous_const.mul continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.mul continuous_subtype_val).subtype_mk _

lemma scaleHalf_apply (r : ℕ) (hr : 0 < r) (z : leftHalf) :
    ((scaleHalf r hr z : leftHalf) : ℂ) = (r : ℂ) * (z : ℂ) := rfl

lemma scaleHalf_symm_apply (r : ℕ) (hr : 0 < r) (z : leftHalf) :
    (((scaleHalf r hr).symm z : leftHalf) : ℂ) = (z : ℂ) / (r : ℂ) := by
  change (((r : ℝ)⁻¹ : ℝ) : ℂ) * (z : ℂ) = (z : ℂ) / (r : ℂ)
  push_cast
  rw [div_eq_mul_inv,mul_comm]

/-- This exact model quotient has deck lattice rℤ, and is an actual
covering, not a guessed parameterization of the source. -/
noncomputable def scaledExp (r : ℕ) (hr : 0 < r) : leftHalf → punctDisk :=
  halfExp ∘ (scaleHalf r hr).symm

lemma scaledExp_cover (r : ℕ) (hr : 0 < r) : IsCoveringMap (scaledExp r hr) :=
  halfExp_cover.comp_homeomorph (scaleHalf r hr).symm

lemma scaledExp_surjective (r : ℕ) (hr : 0 < r) : Function.Surjective (scaledExp r hr) :=
  halfExp_surjective.comp (scaleHalf r hr).symm.surjective

lemma scaledExp_fiber_iff (r : ℕ) (hr : 0 < r) (u v : leftHalf) :
    scaledExp r hr u = scaledExp r hr v ↔
      ∃ n : ℤ, v = translate (n * (r : ℤ)) u := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor
  · intro h
    obtain ⟨n, hn⟩ := halfExp_fiber h
    have hn' := congrArg Subtype.val hn
    simp only [scaleHalf_symm_apply, translate] at hn'
    refine ⟨n, Subtype.ext ?_⟩
    change (v : ℂ) = (u : ℂ) + ((n * (r : ℤ) : ℤ) : ℂ) * I
    push_cast
    field_simp at hn'
    linear_combination hn'
  · rintro ⟨n,rfl⟩
    have hn : (scaleHalf r hr).symm (translate (n * (r : ℤ)) u) =
      translate n ((scaleHalf r hr).symm u) := by
      apply Subtype.ext
      simp only [scaleHalf_symm_apply, translate]
      push_cast
      field_simp
    exact ((congrArg halfExp hn).trans (translate_exp n _)).symm

/-- Two actual open quotient maps with exactly the same fibers give a
homeomorphism of their quotient spaces. -/
theorem quotient_homeomorph {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {f : A → B} {j : A → C}
    (hf : IsQuotientMap f) (hj : IsQuotientMap j)
    (hFib : ∀ a a', f a = f a' ↔ j a = j a') :
    ∃ e : B ≃ₜ C, e ∘ f = j := by
  classical
  let F : B → C := fun b => j (Classical.choose (hf.surjective b))
  have H (a : A) : F (f a) = j a := (hFib _ _).mp (Classical.choose_spec (hf.surjective (f a)))
  have he : Function.Bijective F := by
    refine ⟨?_,?_⟩
    · intro b b' hb
      obtain ⟨a,rfl⟩ := hf.surjective b
      obtain ⟨a',rfl⟩ := hf.surjective b'
      rw [H,H] at hb
      exact (hFib _ _).mpr hb
    · intro c
      obtain ⟨a,rfl⟩ := hj.surjective c
      exact ⟨f a,H a⟩
  let e : B ≃ C := Equiv.ofBijective F he
  have hc : e ∘ f = j := funext H
  have hc' : e.symm ∘ j = f := funext fun a => by
    rw [Function.comp_apply, ← congrFun hc a, Function.comp_apply, Equiv.symm_apply_apply]
  exact ⟨⟨e, hf.continuous_iff.mpr (hc ▸ hj.continuous),
    hj.continuous_iff.mpr (hc' ▸ hf.continuous)⟩, hc⟩

lemma scaledExp_power (r : ℕ) (hr : 0 < r) (z : leftHalf) :
    ((scaledExp r hr z : punctDisk) : ℂ) ^ r = halfExp z := by
  change annularExp (((scaleHalf r hr).symm z : leftHalf) : ℂ) ^ r =
    annularExp (z : ℂ)
  rw [scaleHalf_symm_apply, annularExp, annularExp, ← Complex.exp_nat_mul]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  congr 1
  field_simp

/-- Every connected finite covering of a punctured disk is genuinely
homeomorphic, over that disk, to the power-map model z ↦ z^r. This produces
the local coordinate needed for analytic filling of an actual unbranched
Galois cover. There is no simply connectedness assumption on E. -/
theorem connected_puncture_power_model [PathConnectedSpace E]
    (hg : IsCoveringMap g) (z₀ : leftHalf) (e₀ : E)
    (he₀ : g e₀ = halfExp z₀) [Finite (g ⁻¹' {halfExp z₀})] :
    ∃ r : ℕ, 0 < r ∧ Nat.card (g ⁻¹' {halfExp z₀}) = r ∧ ∃ ψ : punctDisk ≃ₜ E,
      ∀ w : punctDisk, (g (ψ w) : ℂ) = (w : ℂ)^r := by
  obtain ⟨T,hT0,hT,hTs,hTl⟩ := universal_lift hg z₀ e₀ he₀
  obtain ⟨r,hr,hperiod⟩ := exists_period_generator hg T hT z₀
  have hj := (scaledExp_cover r hr).isQuotientMap (scaledExp_surjective r hr)
  have hq := hTl.isOpenMap.isQuotientMap T.continuous hTs
  obtain ⟨ψ,hψ⟩ := quotient_homeomorph hj hq fun u v =>
    (scaledExp_fiber_iff r hr u v).trans (lift_fiber_iff hg T hT hperiod u v).symm
  refine ⟨r,hr,period_eq_sheet_count hg T hT hTs hr hperiod z₀,ψ,?_⟩
  intro w
  obtain ⟨z,rfl⟩ := scaledExp_surjective r hr w
  have he := congrFun hψ z
  change ψ (scaledExp r hr z) = T z at he
  rw [he]
  exact (congrArg Subtype.val (congrFun hT z)).trans (scaledExp_power r hr z).symm

/-! ## Actual local analytic completion

The puncture completion has a single added point. Its entire disk chart
has the power-map projection, and this projection is unramified on its
overlap with the old covering surface. -/

def unitDisk : Set ℂ := {w | ‖w‖ < 1}

lemma unitDisk_open : IsOpen unitDisk := isOpen_lt continuous_norm continuous_const

def diskZero : unitDisk := ⟨0, by simp [unitDisk]⟩

def punctInclusion (z : punctDisk) : unitDisk := ⟨z, z.2.2⟩

lemma punctInclusion_openEmbedding : IsOpenEmbedding punctInclusion := by
  let s : Set unitDisk := {z | z ≠ diskZero}
  have hs : IsOpen s := isOpen_compl_iff.mpr isClosed_singleton
  let e : punctDisk ≃ₜ s := {
    toFun := fun z => ⟨punctInclusion z, fun he => (norm_pos_iff.mp z.2.1) (congrArg Subtype.val he)⟩
    invFun := fun z => ⟨(z : unitDisk), by
      refine ⟨norm_pos_iff.mpr ?_,(z : unitDisk).2⟩
      exact fun he => z.2 (Subtype.ext he)⟩
    left_inv := fun z => Subtype.ext rfl
    right_inv := fun z => Subtype.ext (Subtype.ext rfl)
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.subtype_mk (fun z : punctDisk => z.2.2)
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_subtype_val
  }
  exact hs.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

lemma punctInclusion_range : Set.range punctInclusion = ({diskZero}ᶜ : Set unitDisk) := by
  ext z
  constructor
  · rintro ⟨w,rfl⟩
    exact fun h => (norm_pos_iff.mp w.2.1) (congrArg Subtype.val h)
  · intro hz
    refine ⟨⟨z, norm_pos_iff.mpr ?_, z.2⟩,Subtype.ext rfl⟩
    exact fun he => hz (Subtype.ext he)

/-- The actual filled local chart embeds the old covering component, and
the chart is the whole punctured disk plus exactly one point. -/
theorem local_completion_embedding (ψ : punctDisk ≃ₜ E) :
    IsOpenEmbedding (punctInclusion ∘ ψ.symm) ∧
      Set.range (punctInclusion ∘ ψ.symm) = ({diskZero}ᶜ : Set unitDisk) := by
  exact ⟨punctInclusion_openEmbedding.comp ψ.symm.isOpenEmbedding,
    by rw [Set.range_comp, ψ.symm.range_coe, image_univ, punctInclusion_range]⟩

/-- The actual extension agrees with the original cover on the old chart,
is globally holomorphic in the local filling coordinate, and has nonzero
derivative at every old point. The center has the exact power model. -/
theorem local_analytic_completion (hg : IsCoveringMap g) [PathConnectedSpace E]
    (z₀ : leftHalf) (e₀ : E) (he₀ : g e₀ = halfExp z₀)
    [Finite (g ⁻¹' {halfExp z₀})] :
    ∃ r : ℕ, 0 < r ∧ Nat.card (g ⁻¹' {halfExp z₀}) = r ∧
      ∃ j : E → unitDisk, IsOpenEmbedding j ∧
        Set.range j = ({diskZero}ᶜ : Set unitDisk) ∧
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 0 = 0 ∧
          MapsTo F unitDisk unitDisk ∧ (∀ z, F z = z^r) ∧
          (∀ e, F (j e) = g e) ∧
          (∀ z ≠ 0, deriv F z ≠ 0) := by
  obtain ⟨r,hr,hcard,ψ,hψ⟩ := connected_puncture_power_model hg z₀ e₀ he₀
  obtain ⟨hj,hjr⟩ := local_completion_embedding ψ
  refine ⟨r,hr,hcard,punctInclusion ∘ ψ.symm,hj,hjr,(fun z => z^r),
    differentiable_id.pow r,zero_pow hr.ne',?_,fun _ => rfl,?_,?_⟩
  · intro z hz
    change ‖z^r‖ < 1
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hr.ne'
  · intro e
    have h := hψ (ψ.symm e)
    simpa [punctInclusion] using h.symm
  · intro z hz
    rw [(hasDerivAt_pow r z).deriv]
    exact mul_ne_zero (by exact_mod_cast hr.ne') (pow_ne_zero _ hz)

end GeneralMultibrot.CyclicPunctureFilling
