/-
This file gives a general-degree transfer of the analytic normalization and
boundary deformation argument in Kaarel Kurik, mandelbrot-mlc,
MLC/TnEE.lean §§conj_quad, disk and MLC/LyA.lean §2,
commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
The singleton critical-value fiber, arbitrary d-fold fiber counts, and
Liouville polynomial-growth proof replace the degree-two fold normal form.
-/
module

public import GeneralMultibrot.BoettcherPulledRoots
public import GeneralMultibrot.UnicriticalNormalization
public import GeneralMultibrot.PolynomialCovering
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

/-! # Actual global rigidity transfer in arbitrary degree.

A normalized plane homeomorphism that straightens the pulled-back map
holomorphically off its critical point necessarily yields exactly the
original degree unicritical monic family. Bounded orbit preservation and
open mapping therefore give constancy of the parameter of a deformation
through a boundary parameter. Existence of a quasiconformal limit, the
measurable Riemann mapping theorem, and holomorphy of the Beltrami quotient
are separate analytic prerequisites; they are not postulated as rigidity.
-/

open Set Filter Topology Metric Complex Function Polynomial Asymptotics
open scoped Polynomial
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PowerCovering

namespace GeneralMultibrot.RigidityGlobalTransfer

/-- The actual conjugate by a plane homeomorphism. -/
noncomputable def conjugateIter (d : ℕ) (c : ℂ) (H : ℂ ≃ₜ ℂ) (z : ℂ) : ℂ := H (criticalIter d c (H.symm z))

theorem continuous_conjugateIter (d : ℕ) (c : ℂ) (H : ℂ ≃ₜ ℂ) : Continuous (conjugateIter d c H) := by
  unfold conjugateIter
  exact H.continuous.comp (((continuous_id.pow d).add continuous_const).comp H.symm.continuous)

theorem tendsto_homeomorph_cobounded (H : ℂ ≃ₜ ℂ) :
    Tendsto H (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  simpa only [Metric.cobounded_eq_cocompact] using (isProperMap_iff_tendsto_cocompact.mp H.isProperMap).2

theorem tendsto_criticalIter_cobounded (d : ℕ) (hd : 0 < d) (c : ℂ) :
    Tendsto (criticalIter d c) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
  have h := (tendsto_homeomorph_cobounded (Homeomorph.addRight c)).comp
    (tendsto_pow_cobounded_cobounded (α := ℂ) hd.ne')
  exact h.congr fun z => rfl

theorem eventually_ne_zero_cobounded : ∀ᶠ z : ℂ in Bornology.cobounded ℂ, z ≠ 0 := by
  have hn : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  exact (hn.eventually_gt_atTop 0).mono fun _ hz => norm_pos_iff.mp hz

theorem tendsto_criticalIter_ratio_one (d : ℕ) (hd : 0 < d) (c : ℂ) :
    Tendsto (fun z : ℂ => criticalIter d c z / z ^ d) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hInv := (tendsto_inv₀_cobounded (α := ℂ)).comp
    (tendsto_pow_cobounded_cobounded (α := ℂ) hd.ne')
  have hlim : Tendsto (fun z : ℂ => 1 + c * (z ^ d)⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
    have hInv' : Tendsto (fun z : ℂ => (z ^ d)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) :=
      hInv.congr fun _ => rfl
    simpa only [mul_zero, add_zero] using (hInv'.const_mul c).const_add 1
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_zero_cobounded] with z hz
  unfold criticalIter
  field_simp

/-- Entire conjugate has monic degree-d growth, deduced solely from
    normalization of the homeomorphism and actual original dynamics. -/
theorem conjugate_ratio_tendsto_one (d : ℕ) (hd : 0 < d) (c : ℂ) (H : ℂ ≃ₜ ℂ)
    (hH : Tendsto (fun z : ℂ => H z / z) (Bornology.cobounded ℂ) (𝓝 1)) :
    Tendsto (fun z => conjugateIter d c H z / z ^ d) (Bornology.cobounded ℂ) (𝓝 1) := by
  have h1 : Tendsto (fun z => H (criticalIter d c z) / criticalIter d c z)
      (Bornology.cobounded ℂ) (𝓝 1) := (hH.comp (tendsto_criticalIter_cobounded d hd c)).congr fun _ => rfl
  have h2 := tendsto_criticalIter_ratio_one d hd c
  have h3 := (h1.mul h2).div (hH.pow d) (by simp)
  have hlim : Tendsto (fun z => conjugateIter d c H (H z) / (H z) ^ d)
      (Bornology.cobounded ℂ) (𝓝 1) := by
    refine (show Tendsto (fun z => (H (criticalIter d c z) / criticalIter d c z) *
      (criticalIter d c z / z ^ d) / (H z / z) ^ d) (Bornology.cobounded ℂ) (𝓝 1) from by
        have h3' : Tendsto (fun z => (H (criticalIter d c z) / criticalIter d c z) *
          (criticalIter d c z / z ^ d) / (H z / z) ^ d) (Bornology.cobounded ℂ) (𝓝 (1 * 1 / 1 ^ d)) :=
          h3.congr fun _ => rfl
        simpa only [mul_one, one_pow, div_one] using h3').congr' ?_
    filter_upwards [eventually_ne_zero_cobounded,
      (tendsto_criticalIter_cobounded d hd c).eventually (eventually_ne_zero_cobounded),
      (tendsto_homeomorph_cobounded H).eventually (eventually_ne_zero_cobounded)]
      with z hz hfz hHz
    simp only [conjugateIter, H.symm_apply_apply, div_pow]
    field_simp
  have hl := hlim.comp (tendsto_homeomorph_cobounded H.symm)
  exact hl.congr fun z => by simp

/-- Under topological conjugacy, the unique root of the critical-value
    equation is the image of the critical point. -/
theorem conjugate_critical_fiber {d : ℕ} (hd : 0 < d) {c : ℂ} {H : ℂ ≃ₜ ℂ} {w : ℂ} :
    conjugateIter d c H w = H c ↔ w = H 0 := by
  constructor
  · intro he
    have h := H.injective he
    change (H.symm w) ^ d + c = c at h
    have h0 : (H.symm w) ^ d = 0 := by linear_combination h
    have hs : H.symm w = 0 := (pow_eq_zero_iff hd.ne').1 h0
    rw [← H.apply_symm_apply w, hs]
  · rintro rfl
    simp [conjugateIter, criticalIter, zero_pow hd.ne']

set_option maxHeartbeats 1000000 in
/-- A normalized holomorphic conjugate, even if holomorphy is initially
    known only outside the critical point, forces exactly the polynomial
    z^d+H(c). No degree or monicity hypothesis is made on the conjugate. -/
theorem normalized_conjugate_eq (d : ℕ) (hd : 2 ≤ d) (c : ℂ) (H : ℂ ≃ₜ ℂ)
    (h0 : H 0 = 0)
    (hH : Tendsto (fun z : ℂ => H z / z) (Bornology.cobounded ℂ) (𝓝 1))
    (hhol : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (conjugateIter d c H) w) :
    ∀ w : ℂ, conjugateIter d c H w = criticalIter d (H c) w := by
  have hdpos : 0 < d := by omega
  let G := conjugateIter d c H
  have hGdiff : Differentiable ℂ G := by
    intro w
    by_cases hw : w = 0
    · subst w
      apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (continuous_conjugateIter d c H).continuousAt).differentiableAt
      filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ) (a := (0 : ℂ))] with z hz
      exact hhol z hz
    · exact hhol w hw
  have hnorm := conjugate_ratio_tendsto_one d hdpos c H hH
  have hBig : G =O[Bornology.cobounded ℂ] (fun z : ℂ => z ^ d) :=
    isBigO_of_div_tendsto_nhds ((eventually_ne_zero_cobounded).mono fun z hz h =>
      False.elim (pow_ne_zero _ hz h)) 1 hnorm
  obtain ⟨P,hPdeg,hP⟩ := hGdiff.exists_eq_polynomial_eval_of_isBigO_pow hBig
  let Q : ℂ[X] := P - C (H c)
  have hQeval : ∀ w : ℂ, Q.eval w = G w - H c := by
    intro w
    change (P - C (H c)).eval w = _
    rw [eval_sub, eval_C, hP]
  have hQroot : ∀ w : ℂ, Q.IsRoot w ↔ w = 0 := by
    intro w
    rw [IsRoot.def,hQeval,sub_eq_zero]
    change conjugateIter d c H w = H c ↔ w = 0
    rw [conjugate_critical_fiber hdpos, h0]
  have hQnz : Q ≠ 0 := by
    intro he
    exact one_ne_zero ((hQroot 1).1 (by simp [he]))
  let m := Q.natDegree
  let a := Q.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr hQnz
  have hroots : Q.roots = Multiset.replicate Q.roots.card (0 : ℂ) :=
    Multiset.eq_replicate_card.2 fun w hw => (hQroot w).1 ((mem_roots hQnz).1 hw)
  have hQform : Q = C a * X ^ m := by
    calc
      Q = C Q.leadingCoeff * (Q.roots.map (X - C ·)).prod := (IsAlgClosed.splits Q).eq_prod_roots
      _ = C a * X ^ Q.roots.card := by
        rw [hroots, Multiset.map_replicate, Multiset.prod_replicate, C_0, sub_zero, Multiset.card_replicate]
      _ = _ := by rw [← (IsAlgClosed.splits Q).natDegree_eq_card_roots]
  have hGform : ∀ w : ℂ, G w = a * w ^ m + H c := by
    intro w
    have hf := congrArg (Polynomial.eval w) hQform
    rw [hQeval,eval_mul,eval_C,eval_pow,eval_X] at hf
    linear_combination hf
  have hmpos : 0 < m := by
    by_contra! hm
    have hm0 : m = 0 := by omega
    have hz := congrArg (Polynomial.eval 0) hQform
    rw [show Q.eval 0 = 0 from (hQroot 0).2 rfl,eval_mul,eval_pow,eval_C,eval_X,hm0,pow_zero,mul_one] at hz
    exact ha hz.symm
  let y := H (1+c)
  have hy : y ≠ H c := fun h => one_ne_zero (add_right_cancel (show 1+c=0+c from (H.injective h).trans (zero_add c).symm))
  let e1 : {z : ℂ // criticalIter d c z = 1+c} ≃ {w : ℂ // G w = y} :=
    { toFun := fun z => ⟨H z.1, by change conjugateIter d c H (H z.1) = _; rw [conjugateIter,H.symm_apply_apply,z.2]⟩
      invFun := fun w => ⟨H.symm w.1, H.injective w.2⟩
      left_inv := fun z => Subtype.ext (H.symm_apply_apply z.1)
      right_inv := fun w => Subtype.ext (H.apply_symm_apply w.1) }
  let e2 : {w : ℂ // G w = y} ≃ {w : ℂ // w ^ m = (y-H c)/a} :=
    Equiv.subtypeEquivRight (by intro w; rw [hGform,eq_div_iff ha,mul_comm (w^m) a,eq_sub_iff_add_eq])
  have hcard := Nat.card_congr (e1.trans e2)
  rw [criticalIter_fiber_natCard d hdpos c (1+c) (by simp),
    powerFiber_natCard m hmpos ((y-H c)/a) (div_ne_zero (sub_ne_zero.mpr hy) ha)] at hcard
  have hm : m = d := hcard.symm
  have hlim : Tendsto (fun z : ℂ => G z / z ^ d) (Bornology.cobounded ℂ) (𝓝 a) := by
    have hp := (tendsto_inv₀_cobounded (α := ℂ)).comp (tendsto_pow_cobounded_cobounded (α := ℂ) hdpos.ne')
    refine (show Tendsto (fun z : ℂ => a + H c * (z ^ d)⁻¹) (Bornology.cobounded ℂ) (𝓝 a) from by
      have hp' : Tendsto (fun z : ℂ => (z ^ d)⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := hp.congr fun _ => rfl
      simpa only [mul_zero,add_zero] using (hp'.const_mul (H c)).const_add a).congr' ?_
    filter_upwards [eventually_ne_zero_cobounded] with z hz
    rw [hGform,hm]
    field_simp
  have ha1 : a = 1 := tendsto_nhds_unique hlim hnorm
  intro w
  change G w = criticalIter d (H c) w
  rw [hGform, hm, ha1, one_mul]
  rfl

/-- The normalized straightening conjugates the actual dynamics to a
    parameter read off at the original critical value. -/
theorem normalized_conjugacy (d : ℕ) (hd : 2 ≤ d) (c : ℂ) (H : ℂ ≃ₜ ℂ)
    (h0 : H 0 = 0)
    (hH : Tendsto (fun z : ℂ => H z / z) (Bornology.cobounded ℂ) (𝓝 1))
    (hhol : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (conjugateIter d c H) w) :
    ∀ z : ℂ, H (criticalIter d c z) = criticalIter d (H c) (H z) := by
  intro z
  have h := normalized_conjugate_eq d hd c H h0 hH hhol (H z)
  simpa only [conjugateIter,H.symm_apply_apply] using h

/-- For an actual global conjugacy, finite iterates are conjugated exactly. -/
theorem iterate_conjugacy {d : ℕ} {c c' : ℂ} {H : ℂ ≃ₜ ℂ}
    (h : ∀ z : ℂ, H (criticalIter d c z) = criticalIter d c' (H z)) (n : ℕ) (z : ℂ) :
    H ((criticalIter d c)^[n] z) = (criticalIter d c')^[n] (H z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h, ih]

theorem bounded_image_homeomorph (H : ℂ ≃ₜ ℂ) {A : Set ℂ} (hA : Bornology.IsBounded A) :
    Bornology.IsBounded (H '' A) :=
  ((hA.isCompact_closure.image H.continuous).isBounded).subset (image_mono subset_closure)

/-- The actual bounded-orbit locus is preserved by every plane conjugacy. -/
theorem filledJulia_image_conjugacy {d : ℕ} {c c' : ℂ} {H : ℂ ≃ₜ ℂ}
    (h : ∀ z : ℂ, H (criticalIter d c z) = criticalIter d c' (H z)) :
    H '' filledJuliaSet d c = filledJuliaSet d c' := by
  ext w
  constructor
  · rintro ⟨z,hz,rfl⟩
    change Bornology.IsBounded (range fun n : ℕ => (criticalIter d c')^[n] (H z))
    have hbd := bounded_image_homeomorph H (show Bornology.IsBounded (range fun n : ℕ => (criticalIter d c)^[n] z) from hz)
    apply hbd.subset
    rintro u ⟨n,rfl⟩
    exact ⟨_,⟨n,rfl⟩,iterate_conjugacy h n z⟩
  · intro hw
    refine ⟨H.symm w, ?_, H.apply_symm_apply w⟩
    change Bornology.IsBounded (range fun n : ℕ => (criticalIter d c)^[n] (H.symm w))
    have hbd := bounded_image_homeomorph H.symm (show Bornology.IsBounded (range fun n : ℕ => (criticalIter d c')^[n] w) from hw)
    apply hbd.subset
    rintro u ⟨n,rfl⟩
    refine ⟨_,⟨n,rfl⟩,?_⟩
    rw [Homeomorph.symm_apply_eq, iterate_conjugacy h, H.apply_symm_apply]

/-- Fixing the critical point carries the actual parameter boundedness, not
    just the local dynamical subset, from one parameter to the other. -/
theorem mem_multibrot_iff_of_conjugacy {d : ℕ} {c c' : ℂ} {H : ℂ ≃ₜ ℂ}
    (h0 : H 0 = 0) (h : ∀ z : ℂ, H (criticalIter d c z) = criticalIter d c' (H z)) :
    c ∈ multibrotSet d ↔ c' ∈ multibrotSet d := by
  rw [mem_multibrotSet_iff_zero_mem_filled,mem_multibrotSet_iff_zero_mem_filled,
    ← filledJulia_image_conjugacy h]
  have hm : (0 : ℂ) ∈ filledJuliaSet d c ↔ H 0 ∈ H '' filledJuliaSet d c := H.injective.mem_set_image.symm
  simpa only [h0] using hm

/-- A conjugacy on the escaping basin extends by continuity whenever the
    actual filled Julia set has empty interior. -/
theorem global_conjugacy_from_dense_exterior {d : ℕ} {c c' : ℂ} {H : ℂ → ℂ}
    (hH : Continuous H) (hK : interior (filledJuliaSet d c) = ∅)
    (he : ∀ z ∉ filledJuliaSet d c, H (criticalIter d c z) = criticalIter d c' (H z)) :
    ∀ z : ℂ, H (criticalIter d c z) = criticalIter d c' (H z) := by
  let A : Set ℂ := {z | H (criticalIter d c z) = criticalIter d c' (H z)}
  have hf : Continuous (criticalIter d c) := (continuous_id.pow d).add continuous_const
  have hg : Continuous (criticalIter d c') := (continuous_id.pow d).add continuous_const
  have hAc : IsClosed A := isClosed_eq (hH.comp hf) (hg.comp hH)
  have hsub : (filledJuliaSet d c)ᶜ ⊆ A := he
  have hcl : closure ((filledJuliaSet d c)ᶜ) = univ := by rw [closure_compl,hK,compl_empty]
  have hfA : univ ⊆ A := by rw [← hcl]; exact closure_minimal hsub hAc
  exact fun z => hfA (mem_univ z)

/-- In Phase D a pointwise limit of comparison maps agreeing with the actual
    exterior conjugacy beyond vanishing Green cutoffs has the same global
    conjugacy. Compactness providing a continuous limit is kept explicit. -/
theorem global_conjugacy_from_shrinking_green_cutoff {d : ℕ} (hd : 2 ≤ d) {c c' : ℂ}
    {H B : ℂ → ℂ} {A : ℕ → ℂ → ℂ} {τ : ℕ → ℝ}
    (hH : Continuous H) (hK : interior (filledJuliaSet d c) = ∅)
    (hB : ∀ z ∉ filledJuliaSet d c, B (criticalIter d c z) = criticalIter d c' (B z))
    (hcut : ∀ n z, τ n < greenPotential d c z → A n z = B z)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hlim : ∀ z : ℂ, Tendsto (fun n => A n z) atTop (𝓝 (H z))) :
    ∀ z : ℂ, H (criticalIter d c z) = criticalIter d c' (H z) := by
  have hmatch : ∀ z ∉ filledJuliaSet d c, H z = B z := by
    intro z hz
    have hp := greenPotential_pos_of_not_mem_filled hd hz
    have he : (fun n => A n z) =ᶠ[atTop] (fun _ : ℕ => B z) :=
      (hτ.eventually (Iio_mem_nhds hp)).mono fun n hn => hcut n z hn
    exact tendsto_nhds_unique_of_eventuallyEq (hlim z) tendsto_const_nhds he
  apply global_conjugacy_from_dense_exterior hH hK
  intro z hz
  have hf : criticalIter d c z ∉ filledJuliaSet d c := by
    intro hh
    exact hz (by rw [← preimage_filledJuliaSet hd c]; exact hh)
  rw [hmatch _ hz, hmatch _ hf, hB z hz]

/-- Boundary no-motion conclusion under the explicitly given analytic
    family of normalized straightening homeomorphisms. The parameter map
    is their action on the original critical value, not an assumed map into M. -/
theorem boundary_parameter_const_of_normalized_deformation (d : ℕ) (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ frontier (multibrotSet d)) {r : ℝ} (hr : 0 < r) (H : ℂ → ℂ ≃ₜ ℂ)
    (hinit : H 0 c = c)
    (hzero : ∀ t ∈ ball (0 : ℂ) r, H t 0 = 0)
    (hinf : ∀ t ∈ ball (0 : ℂ) r, Tendsto (fun z : ℂ => H t z / z) (Bornology.cobounded ℂ) (𝓝 1))
    (hhol : ∀ t ∈ ball (0 : ℂ) r, ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (conjugateIter d c (H t)) w)
    (hparam : DifferentiableOn ℂ (fun t => H t c) (ball 0 r)) :
    ∀ t ∈ ball 0 r, H t c = c := by
  have hcM : c ∈ multibrotSet d := (isClosed_multibrotSet d).frontier_subset hc
  have hm : MapsTo (fun t => H t c) (ball 0 r) (multibrotSet d) := by
    intro t ht
    have hconj := normalized_conjugacy d hd c (H t) (hzero t ht) (hinf t ht) (hhol t ht)
    exact (mem_multibrot_iff_of_conjugacy (hzero t ht) hconj).1 hcM
  have hc0 : (fun t => H t c) 0 ∈ frontier (multibrotSet d) := by simpa only [hinit] using hc
  have h := GeneralMultibrot.UnicriticalNormalization.multibrot_boundary_analytic_deformation_constant d
    (hparam.analyticOnNhd isOpen_ball) (convex_ball 0 r).isPreconnected isOpen_ball hm (mem_ball_self hr) hc0
  exact fun t ht => (h t ht).trans hinit

/-- A plane conjugacy of unicritical degree at least two preserves the
    unique critical point and critical value. This is deduced from the
    actual distinct-root fiber count, not from differentiability of H. -/
theorem conjugacy_preserves_critical {d : ℕ} (hd : 2 ≤ d) {c c' : ℂ} {H : ℂ ≃ₜ ℂ}
    (h : ∀ z : ℂ, H (criticalIter d c z) = criticalIter d c' (H z)) : H 0 = 0 ∧ H c = c' := by
  have hdpos : 0 < d := by omega
  have heq : ∀ w : ℂ, conjugateIter d c H w = criticalIter d c' w := by
    intro w
    simpa only [conjugateIter,H.apply_symm_apply] using h (H.symm w)
  have hf : ∀ w : ℂ, criticalIter d c' w = H c ↔ w = H 0 := fun w => by
    rw [← heq w, conjugate_critical_fiber hdpos]
  let e : {w : ℂ // criticalIter d c' w = H c} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨H 0, (hf _).2 rfl⟩
      left_inv := fun w => Subtype.ext (((hf w.1).1 w.2).symm)
      right_inv := fun _ => rfl }
  have hcard : Nat.card {w : ℂ // criticalIter d c' w = H c} = 1 := by
    rw [Nat.card_congr e]; exact Nat.card_unique
  have hc' : H c = c' := by
    by_contra hn
    rw [criticalIter_fiber_natCard d hdpos c' (H c) hn] at hcard
    omega
  have hzero := (hf (H 0)).2 rfl
  rw [hc',criticalIter] at hzero
  have hp : (H 0)^d = 0 := by linear_combination hzero
  exact ⟨(pow_eq_zero_iff hdpos.ne').1 hp,hc'⟩

/-- Translate the principal solution so that its image of 0 is 0. -/
noncomputable def centerHomeomorph (E : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ := E.trans (Homeomorph.subRight (E 0))

@[simp] theorem centerHomeomorph_apply (E : ℂ ≃ₜ ℂ) (z : ℂ) :
    centerHomeomorph E z = E z - E 0 := rfl

@[simp] theorem centerHomeomorph_zero (E : ℂ ≃ₜ ℂ) : centerHomeomorph E 0 = 0 := by simp

/-- Principal normalization E(z)-z→0 implies the centered ratio normalization. -/
theorem center_ratio_tendsto_one (E : ℂ ≃ₜ ℂ)
    (hinf : Tendsto (fun z : ℂ => E z - z) (Bornology.cobounded ℂ) (𝓝 0)) :
    Tendsto (fun z : ℂ => centerHomeomorph E z / z) (Bornology.cobounded ℂ) (𝓝 1) := by
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hlim : Tendsto (fun z : ℂ => 1 + (E z - z - E 0) * z⁻¹) (Bornology.cobounded ℂ) (𝓝 1) := by
    simpa only [mul_zero,add_zero] using ((hinf.sub_const (E 0)).mul hinv).const_add 1
  refine hlim.congr' ?_
  filter_upwards [eventually_ne_zero_cobounded] with z hz
  rw [centerHomeomorph_apply]
  field_simp
  ring

theorem conjugateIter_centerHomeomorph (d : ℕ) (c : ℂ) (E : ℂ ≃ₜ ℂ) (z : ℂ) :
    conjugateIter d c (centerHomeomorph E) z = conjugateIter d c E (z + E 0) - E 0 := rfl

/-- A principal Beltrami deformation through a boundary parameter cannot
    move the centered critical value, provided the actual principal
    solutions form holomorphic evaluation maps and straighten the conjugate
    off their image of the critical point. These are the precise remaining
    MRMT/holomorphic-quotient inputs, not an assumed rigidity theorem. -/
theorem principal_deformation_boundary_no_motion (d : ℕ) (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ frontier (multibrotSet d)) {r : ℝ} (hr : 0 < r) (E : ℂ → ℂ ≃ₜ ℂ)
    (hinit : ∀ z : ℂ, E 0 z = z)
    (hinf : ∀ t ∈ ball (0 : ℂ) r, Tendsto (fun z : ℂ => E t z - z) (Bornology.cobounded ℂ) (𝓝 0))
    (hhol : ∀ t ∈ ball (0 : ℂ) r, ∀ w : ℂ, w ≠ E t 0 → DifferentiableAt ℂ (conjugateIter d c (E t)) w)
    (hparam : ∀ z : ℂ, DifferentiableOn ℂ (fun t => E t z) (ball 0 r)) :
    ∀ t ∈ ball 0 r, E t c - E t 0 = c := by
  let H : ℂ → ℂ ≃ₜ ℂ := fun t => centerHomeomorph (E t)
  have h0 : H 0 c = c := by simp [H,hinit]
  have hHhol : ∀ t ∈ ball (0 : ℂ) r, ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ (conjugateIter d c (H t)) w := by
    intro t ht w hw
    have hw' : w + E t 0 ≠ E t 0 := by intro he; exact hw (by linear_combination he)
    have hD := hhol t ht (w + E t 0) hw'
    have hT : DifferentiableAt ℂ (fun u : ℂ => u+ E t 0) w := differentiableAt_id.add_const _
    have hC : DifferentiableAt ℂ (fun u => conjugateIter d c (E t) (u+E t 0)-E t 0) w :=
      (hD.comp w hT).sub_const _
    have heq : conjugateIter d c (H t) =
        (fun u => conjugateIter d c (E t) (u+E t 0)-E t 0) :=
      funext (conjugateIter_centerHomeomorph d c (E t))
    rwa [heq]
  exact boundary_parameter_const_of_normalized_deformation d hd hc hr H h0
    (fun t _ => centerHomeomorph_zero (E t)) (fun t ht => center_ratio_tendsto_one (E t) (hinf t ht))
    hHhol ((hparam c).sub (hparam 0))

/-- At time one, an actual global conjugacy arising from such a principal
    deformation cannot change a boundary parameter. -/
theorem principal_deformation_endpoint_rigidity (d : ℕ) (hd : 2 ≤ d) {c c' : ℂ}
    (hc : c ∈ frontier (multibrotSet d)) {r : ℝ} (hr : 1 < r) (E : ℂ → ℂ ≃ₜ ℂ)
    (hinit : ∀ z : ℂ, E 0 z = z)
    (hinf : ∀ t ∈ ball (0 : ℂ) r, Tendsto (fun z : ℂ => E t z - z) (Bornology.cobounded ℂ) (𝓝 0))
    (hhol : ∀ t ∈ ball (0 : ℂ) r, ∀ w : ℂ, w ≠ E t 0 → DifferentiableAt ℂ (conjugateIter d c (E t)) w)
    (hparam : ∀ z : ℂ, DifferentiableOn ℂ (fun t => E t z) (ball 0 r))
    (hend : ∀ z : ℂ, E 1 (criticalIter d c z) = criticalIter d c' (E 1 z)) : c = c' := by
  have he := conjugacy_preserves_critical hd hend
  have hm := principal_deformation_boundary_no_motion d hd hc (by linarith) E hinit hinf hhol hparam
    1 (by rw [mem_ball_zero_iff,norm_one]; exact hr)
  rw [he.1,he.2,sub_zero] at hm
  exact hm.symm

end GeneralMultibrot.RigidityGlobalTransfer
