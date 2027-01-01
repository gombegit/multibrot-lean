module

public import GeneralMultibrot.FilledJulia
public import GeneralMultibrot.PolynomialCovering

noncomputable section

@[expose] public section

/-! # Exact exterior and equipotential coverings of the actual family

The Green potential used here is the previously constructed actual
escape-rate limit. The functional equation and the exact finite
critical-value sets give unramified coverings on high-potential sets.
No connectivity of the Multibrot set or the filled Julia set, no
Böttcher map, and no local connectivity theorem are assumed.
-/

open Set Topology Function
open GeneralMultibrot.PolynomialCovering

namespace GeneralMultibrot.ExteriorCovering

/-- The actual set of points with Green potential in a prescribed set I.
This permits both open superlevel/band sets and exact equipotentials. -/
def greenSet (d : ℕ) (c : ℂ) (I : Set ℝ) : Set ℂ :=
  greenPotential d c ⁻¹' I

abbrev greenSuperlevel (d : ℕ) (c : ℂ) (s : ℝ) : Set ℂ :=
  greenSet d c (Ioi s)

abbrev greenBand (d : ℕ) (c : ℂ) (s t : ℝ) : Set ℂ :=
  greenSet d c (Ioo s t)

abbrev greenLevel (d : ℕ) (c : ℂ) (s : ℝ) : Set ℂ :=
  greenSet d c {s}

theorem greenSet_isOpen {d : ℕ} (hd : 2 ≤ d) (c : ℂ) {I : Set ℝ}
    (hI : IsOpen I) : IsOpen (greenSet d c I) := by
  have hp : Continuous (fun z : ℂ => (c, z)) := continuous_const.prodMk continuous_id
  exact hI.preimage ((continuous_greenPotential d hd).comp hp)

theorem greenSet_isClosed {d : ℕ} (hd : 2 ≤ d) (c : ℂ) {I : Set ℝ}
    (hI : IsClosed I) : IsClosed (greenSet d c I) := by
  have hp : Continuous (fun z : ℂ => (c, z)) := continuous_const.prodMk continuous_id
  exact hI.preimage ((continuous_greenPotential d hd).comp hp)


/-- The actual potential tends to arbitrarily large values in the plane:
the explicit Green/log error proves that a sufficiently large positive
real point has potential above any given threshold. -/
theorem greenPotential_exists_gt {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (s : ℝ) :
    ∃ z : ℂ, s < greenPotential d c z := by
  let C := Real.log (1 + ‖c‖)
  let t := max s 0 + C + 1
  have hC : 0 ≤ C := Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _))
  have ht : 0 < t := by
    dsimp [t]
    linarith [le_max_right s 0]
  let z : ℂ := (Real.exp t : ℂ)
  have hl : logPlus z = t := by
    change Real.log (max 1 ‖(Real.exp t : ℂ)‖) = t
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      max_eq_right (Real.one_le_exp_iff.mpr ht.le), Real.log_exp]
  have he := greenPotential_error d hd c z
  have hlog := (le_abs_self (logPlus z - greenPotential d c z)).trans he
  rw [hl] at hlog
  refine ⟨z, ?_⟩
  change t - greenPotential d c z ≤ C at hlog
  dsimp [t] at hlog
  linarith [le_max_left s 0]

/-- In particular no superlevel target at finite height is empty. -/
theorem greenSuperlevel_nonempty {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (s : ℝ) :
    (greenSuperlevel d c s).Nonempty :=
  greenPotential_exists_gt hd c s

/-- Every height at or above the critical point's potential is attained,
by continuity on the connected ambient plane, between 0 and a point of
strictly higher potential. No connectivity of M or Julia sets is used. -/
theorem greenLevel_nonempty_of_ge_critical {d : ℕ} (hd : 2 ≤ d) (c : ℂ) {s : ℝ}
    (hs : greenPotential d c 0 ≤ s) :
    (greenLevel d c s).Nonempty := by
  obtain ⟨z, hz⟩ := greenPotential_exists_gt hd c s
  have hp : Continuous (fun w : ℂ => (c, w)) := continuous_const.prodMk continuous_id
  have hG : Continuous (fun w : ℂ => greenPotential d c w) := by
    change Continuous ((fun p : ℂ × ℂ => greenPotential d p.1 p.2) ∘
      (fun w : ℂ => (c, w)))
    exact (continuous_greenPotential d hd).comp hp
  obtain ⟨w, hw⟩ := intermediate_value_univ₂ (X := ℂ) (α := ℝ)
    (a := (0 : ℂ)) (b := z) (f := fun w => greenPotential d c w)
    (g := fun _ => s) hG continuous_const hs hz.le
  refine ⟨w, ?_⟩
  change greenPotential d c w = s
  exact hw

/-- A nondegenerate open band whose lower height bounds the critical
point's height is likewise nonempty. -/
theorem greenBand_nonempty_of_ge_critical {d : ℕ} (hd : 2 ≤ d) (c : ℂ)
    {s t : ℝ} (hs : greenPotential d c 0 ≤ s) (hst : s < t) :
    (greenBand d c s t).Nonempty := by
  obtain ⟨z, hz⟩ := greenLevel_nonempty_of_ge_critical hd c
    (s := (s + t) / 2) (by linarith)
  have hz' : greenPotential d c z = (s + t) / 2 := hz
  refine ⟨z, ?_⟩
  change s < greenPotential d c z ∧ greenPotential d c z < t
  rw [hz']
  exact ⟨by linarith, by linarith⟩

/-- A Green-potential set with upper bound t is geometrically bounded by
an explicit closed ball, using the verified Green/log error. -/
theorem greenSet_subset_closedBall {d : ℕ} (hd : 2 ≤ d) (c : ℂ)
    {I : Set ℝ} {t : ℝ} (hI : ∀ s ∈ I, s ≤ t) :
    greenSet d c I ⊆ Metric.closedBall 0 (Real.exp (t + Real.log (1 + ‖c‖))) := by
  intro z hz
  rw [mem_closedBall_zero_iff]
  have hp := hI (greenPotential d c z) hz
  have he := greenPotential_error d hd c z
  have hlog : logPlus z ≤ t + Real.log (1 + ‖c‖) :=
    by linarith [le_abs_self (logPlus z - greenPotential d c z)]
  exact (le_max_right _ _).trans
    ((Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖))).mp hlog)

/-- The Green map is proper in the compact-preimage sense. In particular
each exact equipotential is compact, without knowing its topology. -/
theorem isCompact_greenSet {d : ℕ} (hd : 2 ≤ d) (c : ℂ) {I : Set ℝ}
    (hI : IsCompact I) : IsCompact (greenSet d c I) := by
  obtain ⟨t, ht⟩ := hI.bddAbove
  exact (isCompact_closedBall 0 (Real.exp (t + Real.log (1 + ‖c‖)))).of_isClosed_subset
    (greenSet_isClosed hd c hI.isClosed) (greenSet_subset_closedBall hd c ht)

theorem isCompact_greenLevel {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (s : ℝ) :
    IsCompact (greenLevel d c s) :=
  isCompact_greenSet hd c isCompact_singleton

/-- Exact preimage rescaling for every potential set, not just intervals. -/
theorem iterate_preimage_greenSet {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ)
    (I : Set ℝ) :
    (criticalIter d c)^[n] ⁻¹' greenSet d c I =
      greenSet d c ((fun t : ℝ => (d : ℝ) ^ n * t) ⁻¹' I) := by
  ext z
  change greenPotential d c ((criticalIter d c)^[n] z) ∈ I ↔
    (d : ℝ) ^ n * greenPotential d c z ∈ I
  rw [greenPotential_iterate d hd]

theorem iterate_preimage_greenSuperlevel {d : ℕ} (hd : 2 ≤ d) (c : ℂ)
    (n : ℕ) (s : ℝ) :
    (criticalIter d c)^[n] ⁻¹' greenSuperlevel d c s =
      greenSuperlevel d c (s / (d : ℝ) ^ n) := by
  have hpow : 0 < (d : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < d)) _
  ext z
  change s < greenPotential d c ((criticalIter d c)^[n] z) ↔
    s / (d : ℝ) ^ n < greenPotential d c z
  rw [greenPotential_iterate d hd, div_lt_iff₀ hpow, mul_comm]

theorem iterate_preimage_greenBand {d : ℕ} (hd : 2 ≤ d) (c : ℂ)
    (n : ℕ) (s t : ℝ) :
    (criticalIter d c)^[n] ⁻¹' greenBand d c s t =
      greenBand d c (s / (d : ℝ) ^ n) (t / (d : ℝ) ^ n) := by
  have hpow : 0 < (d : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < d)) _
  ext z
  change s < greenPotential d c ((criticalIter d c)^[n] z) ∧
    greenPotential d c ((criticalIter d c)^[n] z) < t ↔
    s / (d : ℝ) ^ n < greenPotential d c z ∧
      greenPotential d c z < t / (d : ℝ) ^ n
  rw [greenPotential_iterate d hd, div_lt_iff₀ hpow, lt_div_iff₀ hpow,
    mul_comm ((d : ℝ) ^ n)]

theorem iterate_preimage_greenLevel {d : ℕ} (hd : 2 ≤ d) (c : ℂ)
    (n : ℕ) (s : ℝ) :
    (criticalIter d c)^[n] ⁻¹' greenLevel d c s =
      greenLevel d c (s / (d : ℝ) ^ n) := by
  have hp : (d : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : d ≠ 0))
  ext z
  change greenPotential d c ((criticalIter d c)^[n] z) = s ↔
    greenPotential d c z = s / (d : ℝ) ^ n
  rw [greenPotential_iterate d hd, eq_div_iff hp, mul_comm]

/-- Each actual critical orbit point has exactly d^j times the potential
of the critical point. -/
theorem greenPotential_criticalOrbit (d : ℕ) (hd : 2 ≤ d) (c : ℂ) (j : ℕ) :
    greenPotential d c (criticalOrbit d c j) =
      (d : ℝ) ^ j * greenPotential d c 0 :=
  greenPotential_iterate d hd c 0 j

/-- Every critical value of the actual nth iterate lies at or below the
critical potential d^n G(c,0). -/
theorem criticalValueSet_green_le {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ)
    {w : ℂ} (hw : w ∈ criticalValueSet d c n) :
    greenPotential d c w ≤ (d : ℝ) ^ n * greenPotential d c 0 := by
  obtain ⟨j, hj, rfl⟩ := hw
  rw [greenPotential_criticalOrbit d hd]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd1 hj.2)
    (greenPotential_nonneg d hd c 0)

/-- For n≥1 the bound is attained by the actual last critical orbit point.
There is no loss in the threshold used for the high-potential covering. -/
theorem criticalValueSet_top_green {d : ℕ} (hd : 2 ≤ d) (c : ℂ) {n : ℕ}
    (hn : 0 < n) :
    ∃ w ∈ criticalValueSet d c n,
      greenPotential d c w = (d : ℝ) ^ n * greenPotential d c 0 :=
  ⟨criticalOrbit d c n, ⟨n, ⟨hn, le_rfl⟩, rfl⟩, greenPotential_criticalOrbit d hd c n⟩

theorem not_mem_criticalValueSet_of_green_gt {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ)
    {w : ℂ} (hw : (d : ℝ) ^ n * greenPotential d c 0 < greenPotential d c w) :
    w ∉ criticalValueSet d c n :=
  fun h => (not_lt_of_ge (criticalValueSet_green_le hd c n h)) hw

/-- Every actual Green-potential set strictly above the top critical value
is a regular target set for the full nth-iterate covering. -/
theorem iterate_isCoveringMapOn_greenSet {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ)
    {I : Set ℝ} (hI : ∀ s ∈ I, (d : ℝ) ^ n * greenPotential d c 0 < s) :
    IsCoveringMapOn (criticalIter d c)^[n] (greenSet d c I) :=
  (iterate_isCoveringMapOn hd c n).mono
    (fun z hz => not_mem_criticalValueSet_of_green_gt hd c n (hI (greenPotential d c z) hz))

theorem iterate_isCoveringMapOn_greenSuperlevel {d : ℕ} (hd : 2 ≤ d)
    (c : ℂ) (n : ℕ) {s : ℝ}
    (hs : (d : ℝ) ^ n * greenPotential d c 0 ≤ s) :
    IsCoveringMapOn (criticalIter d c)^[n] (greenSuperlevel d c s) :=
  iterate_isCoveringMapOn_greenSet hd c n (fun _ hu => hs.trans_lt hu)

theorem iterate_isCoveringMapOn_greenBand {d : ℕ} (hd : 2 ≤ d)
    (c : ℂ) (n : ℕ) {s t : ℝ}
    (hs : (d : ℝ) ^ n * greenPotential d c 0 ≤ s) :
    IsCoveringMapOn (criticalIter d c)^[n] (greenBand d c s t) :=
  iterate_isCoveringMapOn_greenSet hd c n (fun _ hu => hs.trans_lt hu.1)

theorem iterate_isCoveringMapOn_greenLevel {d : ℕ} (hd : 2 ≤ d)
    (c : ℂ) (n : ℕ) {s : ℝ}
    (hs : (d : ℝ) ^ n * greenPotential d c 0 < s) :
    IsCoveringMapOn (criticalIter d c)^[n] (greenLevel d c s) :=
  iterate_isCoveringMapOn_greenSet hd c n (fun _ hu => (mem_singleton_iff.mp hu).symm ▸ hs)

/-- Restriction of an actual nth iterate to the precisely rescaled
Green-potential preimage set. -/
def iterateGreenRestriction {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ) (I : Set ℝ) :
    greenSet d c ((fun t : ℝ => (d : ℝ) ^ n * t) ⁻¹' I) → greenSet d c I :=
  (greenSet d c I).restrictPreimage ((criticalIter d c)^[n]) ∘
    Homeomorph.setCongr (iterate_preimage_greenSet hd c n I).symm

@[simp] theorem iterateGreenRestriction_val {d : ℕ} (hd : 2 ≤ d) (c : ℂ)
    (n : ℕ) (I : Set ℝ)
    (z : greenSet d c ((fun t : ℝ => (d : ℝ) ^ n * t) ⁻¹' I)) :
    (iterateGreenRestriction hd c n I z : ℂ) = (criticalIter d c)^[n] z := rfl

theorem iterateGreenRestriction_isCovering {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ)
    {I : Set ℝ} (hI : ∀ s ∈ I, (d : ℝ) ^ n * greenPotential d c 0 < s) :
    IsCoveringMap (iterateGreenRestriction hd c n I) :=
  (iterate_isCoveringMapOn_greenSet hd c n hI).isCoveringMap_restrictPreimage.comp_homeomorph
    (Homeomorph.setCongr (iterate_preimage_greenSet hd c n I).symm)

/-- Restricting a map to the entire preimage of a target set does not
change its fibers over that set. -/
def restrictedFiberEquiv {E F : Type*} (f : E → F) {A : Set E} {B : Set F}
    (hA : f ⁻¹' B = A) (q : A → B) (hq : ∀ z : A, (q z : F) = f z)
    (w : B) :
    {z : A // q z = w} ≃ {z : E // f z = (w : F)} where
  toFun z := ⟨z.1, (hq z.1).symm.trans (congrArg Subtype.val z.2)⟩
  invFun z :=
    have hz : z.1 ∈ A := by
      rw [← hA]
      change f z.1 ∈ B
      rw [z.2]
      exact w.2
    ⟨⟨z.1, hz⟩, Subtype.ext ((hq ⟨z.1, hz⟩).trans z.2)⟩
  left_inv z := Subtype.ext (Subtype.ext rfl)
  right_inv z := Subtype.ext rfl

/-- Every point of a Green-potential target has a preimage in its
precisely rescaled preimage set, regardless of the critical heights. -/
theorem iterateGreenRestriction_surjective {d : ℕ} (hd : 2 ≤ d)
    (c : ℂ) (n : ℕ) (I : Set ℝ) :
    Surjective (iterateGreenRestriction hd c n I) := by
  intro w
  obtain ⟨z, hz⟩ := (criticalIter_surjective d (by omega) c).iterate n (w : ℂ)
  have hz' : z ∈ greenSet d c ((fun t : ℝ => (d : ℝ) ^ n * t) ⁻¹' I) := by
    rw [← iterate_preimage_greenSet hd c n I]
    change (criticalIter d c)^[n] z ∈ greenSet d c I
    rw [hz]
    exact w.2
  exact ⟨⟨z, hz'⟩, Subtype.ext hz⟩

/-- The actual restricted exterior iterate has d^n sheets over every
point of its regular Green-potential target, including exact levels. -/
theorem iterateGreenRestriction_fiber_natCard {d : ℕ} (hd : 2 ≤ d)
    (c : ℂ) (n : ℕ) {I : Set ℝ}
    (hI : ∀ s ∈ I, (d : ℝ) ^ n * greenPotential d c 0 < s)
    (w : greenSet d c I) :
    Nat.card {z // iterateGreenRestriction hd c n I z = w} = d ^ n := by
  exact (Nat.card_congr (restrictedFiberEquiv ((criticalIter d c)^[n])
    (iterate_preimage_greenSet hd c n I) (iterateGreenRestriction hd c n I)
    (iterateGreenRestriction_val hd c n I) w)).trans
      (iterate_fiber_natCard (by omega) c n w
        (not_mem_criticalValueSet_of_green_gt hd c n (hI (greenPotential d c w) w.2)))


/-! # Actual basin of infinity for bounded critical orbit

For c in the Multibrot set, all the actual postcritical values have zero
potential. The entire exterior of its filled Julia set is then a regular
target for every iterate, with degree d^n. The assertions are set-theoretic
and covering-theoretic; they do not assume the exterior or its boundary is
locally connected. -/

/-- The actual filled Julia exterior equals the positive Green-potential
set, without requiring c to have bounded critical orbit. -/
theorem filledJuliaSet_compl_eq_greenSuperlevel {d : ℕ} (hd : 2 ≤ d) (c : ℂ) :
    (filledJuliaSet d c)ᶜ = greenSuperlevel d c 0 := by
  ext z
  change z ∉ filledJuliaSet d c ↔ 0 < greenPotential d c z
  constructor
  · exact greenPotential_pos_of_not_mem_filled hd
  · intro h hp
    exact h.ne' (greenPotential_zero_of_mem_filled hd hp)

/-- Every iterate has exactly the actual basin as its full preimage of
that basin, even when c is outside the Multibrot set. -/
theorem iterate_preimage_basin {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ) :
    (criticalIter d c)^[n] ⁻¹' (filledJuliaSet d c)ᶜ = (filledJuliaSet d c)ᶜ := by
  rw [filledJuliaSet_compl_eq_greenSuperlevel hd c,
    iterate_preimage_greenSuperlevel hd c n 0, zero_div]

/-- At c in the Multibrot set, every external value is a regular value
of every actual iterate. -/
theorem iterate_isCoveringMapOn_basin {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ multibrotSet d) (n : ℕ) :
    IsCoveringMapOn (criticalIter d c)^[n] (filledJuliaSet d c)ᶜ := by
  rw [filledJuliaSet_compl_eq_greenSuperlevel hd c]
  exact iterate_isCoveringMapOn_greenSuperlevel hd c n
    (by rw [greenPotential_zero_of_mem hd hc, mul_zero])

theorem basin_avoids_criticalValues {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ multibrotSet d) (n : ℕ) {w : ℂ} (hw : w ∉ filledJuliaSet d c) :
    w ∉ criticalValueSet d c n :=
  not_mem_criticalValueSet_of_green_gt hd c n
    (by simpa [greenPotential_zero_of_mem hd hc] using greenPotential_pos_of_not_mem_filled hd hw)

theorem iterate_basin_fiber_natCard {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ multibrotSet d) (n : ℕ) {w : ℂ} (hw : w ∉ filledJuliaSet d c) :
    Nat.card {z : ℂ // (criticalIter d c)^[n] z = w} = d ^ n :=
  iterate_fiber_natCard (by omega) c n w (basin_avoids_criticalValues hd hc n hw)

/-- The actual self-map of the basin of infinity, with its relative
topology. -/
def basinIterate {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ) :
    (↑((filledJuliaSet d c)ᶜ : Set ℂ)) → (↑((filledJuliaSet d c)ᶜ : Set ℂ)) :=
  ((filledJuliaSet d c)ᶜ).restrictPreimage ((criticalIter d c)^[n]) ∘
    Homeomorph.setCongr (iterate_preimage_basin hd c n).symm

@[simp] theorem basinIterate_val {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ)
    (z : (↑((filledJuliaSet d c)ᶜ : Set ℂ))) :
    (basinIterate hd c n z : ℂ) = (criticalIter d c)^[n] z := rfl

/-- The entire basin of infinity is an unramified covering of itself
under every iterate, when the critical orbit is bounded. -/
theorem basinIterate_isCovering {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ multibrotSet d) (n : ℕ) :
    IsCoveringMap (basinIterate hd c n) :=
  (iterate_isCoveringMapOn_basin hd hc n).isCoveringMap_restrictPreimage.comp_homeomorph
    (Homeomorph.setCongr (iterate_preimage_basin hd c n).symm)

theorem basinIterate_surjective {d : ℕ} (hd : 2 ≤ d) (c : ℂ) (n : ℕ) :
    Surjective (basinIterate hd c n) := by
  intro w
  obtain ⟨z, hz⟩ := (criticalIter_surjective d (by omega) c).iterate n (w : ℂ)
  have hz' : z ∈ (filledJuliaSet d c)ᶜ := by
    rw [← iterate_preimage_basin hd c n]
    change (criticalIter d c)^[n] z ∈ (filledJuliaSet d c)ᶜ
    rw [hz]
    exact w.2
  exact ⟨⟨z, hz'⟩, Subtype.ext hz⟩

/-- Exact degree d^n of the actual self-cover of the basin, on its
relative topology rather than on a polynomial zero set with multiplicity. -/
theorem basinIterate_fiber_natCard {d : ℕ} (hd : 2 ≤ d) {c : ℂ}
    (hc : c ∈ multibrotSet d) (n : ℕ)
    (w : (↑((filledJuliaSet d c)ᶜ : Set ℂ))) :
    Nat.card {z // basinIterate hd c n z = w} = d ^ n :=
  (Nat.card_congr (restrictedFiberEquiv ((criticalIter d c)^[n])
    (iterate_preimage_basin hd c n) (basinIterate hd c n)
    (basinIterate_val hd c n) w)).trans
      (iterate_basin_fiber_natCard hd hc n w.2)

/-! # Moving external targets and actual inverse branches -/

/-- Every actual nth preimage of w has the exactly divided Green potential,
including when w is a critical value. -/
theorem greenPotential_of_iterate_preimage {d : ℕ} (hd : 2 ≤ d)
    (c : ℂ) (n : ℕ) {z w : ℂ} (hz : (criticalIter d c)^[n] z = w) :
    greenPotential d c z = greenPotential d c w / (d : ℝ) ^ n := by
  have hn : (d : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by omega : d ≠ 0))
  apply (eq_div_iff hn).mpr
  rw [mul_comm, ← greenPotential_iterate d hd, hz]

theorem preimage_green_gt_critical {d : ℕ} (hd : 2 ≤ d)
    (c : ℂ) (n : ℕ) {z w : ℂ}
    (hz : (criticalIter d c)^[n] z = w)
    (hw : (d : ℝ) ^ n * greenPotential d c 0 < greenPotential d c w) :
    greenPotential d c 0 < greenPotential d c z := by
  have hn : 0 < (d : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < d)) _
  rw [greenPotential_of_iterate_preimage hd c n hz, lt_div_iff₀ hn, mul_comm]
  exact hw

section Moving

variable {Y : Type*} [TopologicalSpace Y]

/-- Continuously lift a moving high-potential marked target through the
actual nth iterate at continuously moving c. Its lifted Green potential
is divided by d^n, so it stays strictly above the critical point's
potential. This is the precise threshold needed for high-potential
inverse-branch constructions, even for c outside the Multibrot set. -/
theorem lift_moving_green_iterate {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {A : Set Y} {c g : ℝ × Y → ℂ}
    (hc : ContinuousOn c (Icc 0 1 ×ˢ A))
    (hg : ContinuousOn g (Icc 0 1 ×ˢ A))
    (hhigh : ∀ x ∈ Icc 0 1 ×ˢ A,
      (d : ℝ) ^ n * greenPotential d (c x) 0 < greenPotential d (c x) (g x))
    {r₀ : Y → ℂ} (hr₀ : ContinuousOn r₀ A)
    (hinit : ∀ z ∈ A, (criticalIter d (c (0, z)))^[n] (r₀ z) = g (0, z)) :
    ∃ r : ℝ × Y → ℂ, ContinuousOn r (Icc 0 1 ×ˢ A) ∧
      (∀ x ∈ Icc 0 1 ×ˢ A, (criticalIter d (c x))^[n] (r x) = g x) ∧
      (∀ z ∈ A, r (0, z) = r₀ z) ∧
      ∀ x ∈ Icc 0 1 ×ˢ A,
        greenPotential d (c x) (r x) = greenPotential d (c x) (g x) / (d : ℝ) ^ n ∧
          greenPotential d (c x) 0 < greenPotential d (c x) (r x) := by
  obtain ⟨r, hr, hvalue, hstart⟩ :=
    lift_moving_parameter_iterate (by omega : 0 < d) n hc hg
      (fun x hx => not_mem_criticalValueSet_of_green_gt hd (c x) n (hhigh x hx)) hr₀ hinit
  exact ⟨r, hr, hvalue, hstart, fun x hx =>
    ⟨greenPotential_of_iterate_preimage hd (c x) n (hvalue x hx),
      preimage_green_gt_critical hd (c x) n (hvalue x hx) (hhigh x hx)⟩⟩

/-- Uniqueness of the moving high-potential lift on its actual domain. -/
theorem lift_moving_green_iterate_unique {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {A : Set Y} {c g r r' : ℝ × Y → ℂ}
    (hc : ContinuousOn c (Icc 0 1 ×ˢ A))
    (hr : ContinuousOn r (Icc 0 1 ×ˢ A))
    (hr' : ContinuousOn r' (Icc 0 1 ×ˢ A))
    (hvalue : ∀ x ∈ Icc 0 1 ×ˢ A, (criticalIter d (c x))^[n] (r x) = g x)
    (hvalue' : ∀ x ∈ Icc 0 1 ×ˢ A, (criticalIter d (c x))^[n] (r' x) = g x)
    (hhigh : ∀ x ∈ Icc 0 1 ×ˢ A,
      (d : ℝ) ^ n * greenPotential d (c x) 0 < greenPotential d (c x) (g x))
    (hstart : ∀ z ∈ A, r (0, z) = r' (0, z)) :
    EqOn r r' (Icc 0 1 ×ˢ A) :=
  lift_moving_parameter_iterate_unique (by omega : 0 < d) n hc hr hr' hvalue hvalue'
    (fun x hx => not_mem_criticalValueSet_of_green_gt hd (c x) n (hhigh x hx)) hstart

/-- When every moving parameter lies in the Multibrot set, arbitrary
moving external target values admit continuous actual iterate lifts in
their respective exterior basins. No lower positive threshold beyond
externality itself is needed in this case. -/
theorem lift_moving_basin_iterate {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {A : Set Y} {c g : ℝ × Y → ℂ}
    (hc : ContinuousOn c (Icc 0 1 ×ˢ A))
    (hg : ContinuousOn g (Icc 0 1 ×ˢ A))
    (hM : ∀ x ∈ Icc 0 1 ×ˢ A, c x ∈ multibrotSet d)
    (hExt : ∀ x ∈ Icc 0 1 ×ˢ A, g x ∉ filledJuliaSet d (c x))
    {r₀ : Y → ℂ} (hr₀ : ContinuousOn r₀ A)
    (hinit : ∀ z ∈ A, (criticalIter d (c (0, z)))^[n] (r₀ z) = g (0, z)) :
    ∃ r : ℝ × Y → ℂ, ContinuousOn r (Icc 0 1 ×ˢ A) ∧
      (∀ x ∈ Icc 0 1 ×ˢ A, (criticalIter d (c x))^[n] (r x) = g x) ∧
      (∀ z ∈ A, r (0, z) = r₀ z) ∧
      ∀ x ∈ Icc 0 1 ×ˢ A, r x ∉ filledJuliaSet d (c x) := by
  obtain ⟨r, hr, hvalue, hstart, hpot⟩ := lift_moving_green_iterate hd n hc hg
    (fun x hx => by simpa [greenPotential_zero_of_mem hd (hM x hx)]
      using greenPotential_pos_of_not_mem_filled hd (hExt x hx)) hr₀ hinit
  refine ⟨r, hr, hvalue, hstart, ?_⟩
  intro x hx hfill
  have hp := (hpot x hx).2
  rw [greenPotential_zero_of_mem hd (hM x hx), greenPotential_zero_of_mem_filled hd hfill] at hp
  exact (lt_irrefl 0) hp

end Moving

end GeneralMultibrot.ExteriorCovering
