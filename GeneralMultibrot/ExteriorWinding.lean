/-
Private exterior-coordinate winding for the general-degree Multibrot proof.
Reference motivation: Kaarel Kurik, mandelbrot-mlc, pinned revision
1927e00ddc59c199d6968d699b3ab8f20c5e8296, MLC/AnnulD.lean (exterior
logarithm) and MLC/FunnelFacts.lean (actual annular turn); Apache-2.0.
The genuine physical degree is proved from the normalization at infinity,
not assumed from a symbolic ray angle or inferred from holomorphy alone.
No existence theorem for a given full continuum's exterior conformal map
is implicit in these statements.
-/
module
public import GeneralMultibrot.AnnularCollarCover
public import Mathlib.Analysis.Normed.Field.Lemmas

@[expose] public section

open Set Filter Topology Complex Metric
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularMarking GeneralMultibrot.AnnularCollarCover GeneralMultibrot.AnnularTurnLift

namespace GeneralMultibrot.ExteriorWinding

/-- The physical exterior coordinate domain. -/
def exterior : Set ℂ := {w | 1 < ‖w‖}

/-- Along a physical normalized exponential loop the modulus is constant. -/
lemma annularExp_loop_norm (s : ℂ) (t : ℝ) :
    ‖annularExp (s + (t : ℂ) * I)‖ = Real.exp (2 * Real.pi * s.re) := by
  rw [annularExp, Complex.norm_exp]
  congr 1
  simp

/-- A continuous branch of the logarithm on a small disk about a nonzero
    value. This is obtained from the actual exponential covering. -/
theorem log_on_small_disk {lam : ℂ} (hlam : lam ≠ 0) :
    ∃ M : ℂ → ℂ, ContinuousOn M (ball lam (‖lam‖ / 2)) ∧
      ∀ w ∈ ball lam (‖lam‖ / 2), exp (M w) = w := by
  have hp : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
  have hmem : lam ∈ ball lam (‖lam‖ / 2) := mem_ball_self (by positivity)
  have : ContractibleSpace (ball lam (‖lam‖ / 2)) := (convex_ball _ _).contractibleSpace ⟨_, hmem⟩
  have hsc : IsSimplyConnected (ball lam (‖lam‖ / 2)) := (inferInstance : SimplyConnectedSpace (ball lam (‖lam‖ / 2)))
  have hzero : ∀ s ∈ ball lam (‖lam‖ / 2), id s ≠ 0 := by
    intro s hs he
    have h0 : s = 0 := he
    subst s
    rw [mem_ball, dist_zero_left] at hs
    linarith
  obtain ⟨M, hMd, hM⟩ := holomorphic_log isOpen_ball hsc differentiableOn_id hzero
  exact ⟨M, hMd.continuousOn, hM⟩

/-- The actual physical winding of a sufficiently far-out exterior ring is
    one. The quotient (φ(w)−q)/w lies in a single small nonzero logarithmic
    disk along the *whole* large circle. Thus its log change is strictly zero,
    and the normalized exponential contributes exactly 2πi. -/
theorem exterior_large_loop_winding {φ : ℂ → ℂ} {q lam s : ℂ} {R : ℝ}
    (hφ : DifferentiableOn ℂ φ exterior)
    (hlam : lam ≠ 0)
    (hquot : ∀ w : ℂ, R ≤ ‖w‖ → ‖(φ w - q) / w - lam‖ < ‖lam‖ / 2)
    (hs : 0 < s.re) (hR : R ≤ Real.exp (2 * Real.pi * s.re)) :
    ∃ L : ℝ → ℂ, WindingWitness (fun t : ℝ => φ (annularExp (s + (t : ℂ) * I))) q 1 L := by
  let Z : ℝ → ℂ := fun t => annularExp (s + (t : ℂ) * I)
  let U : ℝ → ℂ := fun t => (φ (Z t) - q) / Z t
  have hZc : Continuous Z := by dsimp [Z, annularExp]; fun_prop
  have hZm : ∀ t : ℝ, Z t ∈ exterior := fun t => by
    change 1 < ‖annularExp (s + (t : ℂ) * I)‖
    rw [annularExp_loop_norm]
    exact Real.one_lt_exp_iff.mpr (by positivity)
  have hUcont : ContinuousOn U (Icc (0 : ℝ) 1) :=
    ((hφ.continuousOn.comp hZc.continuousOn (fun t _ => hZm t)).sub continuousOn_const).div
      hZc.continuousOn (fun t _ => exp_ne_zero _)
  obtain ⟨M, hMc, hMexp⟩ := log_on_small_disk hlam
  have hUm : MapsTo U (Icc (0 : ℝ) 1) (ball lam (‖lam‖ / 2)) := fun t _ => by
    change dist ((φ (Z t) - q) / Z t) lam < ‖lam‖ / 2
    rw [dist_eq_norm]
    exact hquot (Z t) (by change R ≤ ‖annularExp (s + (t : ℂ) * I)‖; rwa [annularExp_loop_norm])
  let L : ℝ → ℂ := fun t => 2 * (Real.pi : ℂ) * (s + (t : ℂ) * I) + M (U t)
  have hLc : ContinuousOn L (Icc (0 : ℝ) 1) :=
    (show ContinuousOn (fun t : ℝ => 2 * (Real.pi : ℂ) * (s + (t : ℂ) * I)) (Icc 0 1) by fun_prop).add
      (hMc.comp hUcont hUm)
  have hclos : U 1 = U 0 := by
    dsimp [U, Z]
    simp only [one_mul, zero_mul, add_zero, annularExp_period]
  refine ⟨L, hLc, ?_, ?_⟩
  · intro t ht
    dsimp [L]
    rw [exp_add, hMexp _ (hUm ht)]
    change Z t * ((φ (Z t) - q) / Z t) = φ (Z t) - q
    have hne : Z t ≠ 0 := exp_ne_zero _
    rw [mul_comm, div_mul_cancel₀ _ hne]
  · dsimp [L]
    simp only [one_mul, zero_mul, add_zero, hclos]
    ring

/-- Propagate the physical winding from one far-out actual loop to every
    loop in the same exterior coordinate, by the actual holomorphic log
    lift on one common simply connected strip and constancy of its integer
    deck increment. This is the analytic version of the radial homotopy
    argument; no local-connectivity assumption occurs. -/
theorem exterior_winding_of_tail {φ : ℂ → ℂ} {q lam s : ℂ} {R : ℝ}
    (hφ : DifferentiableOn ℂ φ exterior)
    (hq : ∀ w ∈ exterior, φ w ≠ q) (hlam : lam ≠ 0)
    (hquot : ∀ w : ℂ, R ≤ ‖w‖ → ‖(φ w - q) / w - lam‖ < ‖lam‖ / 2)
    (hs : 0 < s.re) :
    ∃ L : ℝ → ℂ, WindingWitness (fun t : ℝ => φ (annularExp (s + (t : ℂ) * I))) q 1 L := by
  have hp : 0 < 2 * Real.pi := by positivity
  let a := max (s.re + 1) (R / (2 * Real.pi))
  let h := a + 1
  let sFar : ℂ := a
  have ha : 0 < a := lt_of_lt_of_le (by linarith : 0 < s.re + 1) (le_max_left _ _)
  have haS : s.re + 1 ≤ a := le_max_left _ _
  have haR : R ≤ 2 * Real.pi * a := by
    rw [mul_comm]
    exact (div_le_iff₀ hp).mp (le_max_right (s.re + 1) (R / (2 * Real.pi)))
  have hx : R ≤ Real.exp (2 * Real.pi * sFar.re) := by
    change R ≤ Real.exp (2 * Real.pi * a)
    linarith [Real.add_one_le_exp (2 * Real.pi * a)]
  have hsFar : sFar ∈ verticalStrip h := by
    change 0 < a ∧ a < a + 1
    exact ⟨ha, by linarith⟩
  have hs' : s ∈ verticalStrip h := ⟨hs, by dsimp [h]; linarith⟩
  let P : ℂ → ℂ := φ ∘ annularExp
  have hEd : DifferentiableOn ℂ annularExp (verticalStrip h) := fun z _ =>
    (annularExp_deriv z).differentiableAt.differentiableWithinAt
  have hP : DifferentiableOn ℂ P (verticalStrip h) := hφ.comp hEd (fun z hz => (annularExp_maps hz).1)
  have hPn : ∀ z ∈ verticalStrip h, P z ≠ q := fun z hz => hq _ (annularExp_maps hz).1
  have hPp : ∀ z ∈ verticalStrip h, P (z + I) = P z := fun z _ => by
    change φ (annularExp (z + I)) = φ (annularExp z)
    rw [annularExp_period]
  obtain ⟨LFar, WFar⟩ := exterior_large_loop_winding hφ hlam hquot (by exact hsFar.1) hx
  obtain ⟨F, hF, hFlog, hFp⟩ := normalized_log_from_actual_winding hsFar hP hPn hPp WFar.cont WFar.log_eq
    (by simpa using WFar.delta)
  let L : ℝ → ℂ := fun t => (2 * (Real.pi : ℂ)) * F (s + (t : ℂ) * I)
  refine ⟨L, continuousOn_const.mul (hF.continuousOn.comp (by fun_prop) fun t _ => strip_add_real_deck hs' t), ?_, ?_⟩
  · intro t ht
    exact hFlog _ (strip_add_real_deck hs' t)
  · dsimp [L]
    simp only [one_mul, zero_mul, add_zero]
    rw [hFp s hs']
    ring

/-- Winding one from the actual exterior normalization at infinity. Only
    holomorphy on the physical exterior, omission of q, and the nonzero
    asymptotic quotient are required for the winding conclusion. -/
theorem exterior_winding_from_normalized_quotient {φ : ℂ → ℂ} {q lam s : ℂ}
    (hφ : DifferentiableOn ℂ φ exterior)
    (hq : ∀ w ∈ exterior, φ w ≠ q) (hlam : lam ≠ 0)
    (hlim : Tendsto (fun w : ℂ => (φ w - q) / w) (Bornology.cobounded ℂ) (𝓝 lam))
    (hs : 0 < s.re) :
    ∃ L : ℝ → ℂ, WindingWitness (fun t : ℝ => φ (annularExp (s + (t : ℂ) * I))) q 1 L := by
  have hlamn := norm_pos_iff.mpr hlam
  have hnear : ∀ᶠ w in Bornology.cobounded ℂ, (φ w - q) / w ∈ ball lam (‖lam‖ / 2) :=
    hlim (ball_mem_nhds lam (by positivity))
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.mp hnear
  have hquot : ∀ w : ℂ, R ≤ ‖w‖ → ‖(φ w - q) / w - lam‖ < ‖lam‖ / 2 := fun w hw =>
    by simpa [mem_ball, dist_eq_norm] using hR hw
  exact exterior_winding_of_tail hφ hq hlam hquot hs

/-- Ordinary normalization φ(w)/w → lam near infinity automatically gives the
    normalization for the marked physical point q. -/
theorem exterior_winding_from_normalization {φ : ℂ → ℂ} {q lam s : ℂ}
    (hφ : DifferentiableOn ℂ φ exterior)
    (hq : ∀ w ∈ exterior, φ w ≠ q) (hlam : lam ≠ 0)
    (hlim : Tendsto (fun w : ℂ => φ w / w) (Bornology.cobounded ℂ) (𝓝 lam))
    (hs : 0 < s.re) :
    ∃ L : ℝ → ℂ, WindingWitness (fun t : ℝ => φ (annularExp (s + (t : ℂ) * I))) q 1 L := by
  have hz : Tendsto (fun w : ℂ => q / w) (Bornology.cobounded ℂ) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := q)).mul (tendsto_inv₀_cobounded (α := ℂ))
    simpa [div_eq_mul_inv] using h
  exact exterior_winding_from_normalized_quotient hφ hq hlam
    (by simpa [sub_div] using hlim.sub hz) hs

/-- Inverse exterior-coordinate normalization from a supplied normalized
    forward chart, actual inverse relation near infinity, and its inverse's
    tendency to infinity. This permits direct use of the normalized forward
    Böttcher chart when the exterior inverse is already constructed. -/
theorem inverse_exterior_normalization {Φ φ : ℂ → ℂ} {lam : ℂ} (hlam : lam ≠ 0)
    (hΦ : Tendsto (fun z : ℂ => Φ z / z) (Bornology.cobounded ℂ) (𝓝 lam))
    (hφ : Tendsto φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ))
    (hInv : ∀ᶠ w in Bornology.cobounded ℂ, Φ (φ w) = w) :
    Tendsto (fun w : ℂ => φ w / w) (Bornology.cobounded ℂ) (𝓝 lam⁻¹) := by
  have h := (hΦ.comp hφ).inv₀ hlam
  refine h.congr' ?_
  filter_upwards [hInv] with w hw
  change (Φ (φ w) / φ w)⁻¹ = φ w / w
  rw [hw, inv_div]


/-- The actual low collar of an exterior conformal coordinate is a true
    annular-strip covering, with deck-fiber marking and physical winding-one
    around any omitted q supplied by the normalization at infinity. Thus for
    collars constructed from a genuine exterior coordinate, neither the
    low-cover assertion nor its own physical winding is a separate input. -/
theorem exterior_collar_cover_and_winding {φ : ℂ → ℂ} {q lam : ℂ} {h : ℝ}
    (hh : 0 < h) (hφ : DifferentiableOn ℂ φ exterior)
    (hφd : ∀ w ∈ exterior, deriv φ w ≠ 0) (hφinj : InjOn φ exterior)
    (hq : ∀ w ∈ exterior, φ w ≠ q) (hlam : lam ≠ 0)
    (hlim : Tendsto (fun w : ℂ => φ w / w) (Bornology.cobounded ℂ) (𝓝 lam)) :
    AnnularStripCover h (φ '' roundAnnulus h) (φ ∘ annularExp) ∧
      (∀ u ∈ verticalStrip h, ∀ v ∈ verticalStrip h,
        (φ ∘ annularExp) u = (φ ∘ annularExp) v → ∃ n : ℤ, v = u + (n : ℂ) * I) ∧
      ∀ s ∈ verticalStrip h, ∃ L : ℝ → ℂ,
        WindingWitness (fun t : ℝ => (φ ∘ annularExp) (s + (t : ℂ) * I)) q 1 L := by
  have hsub : roundAnnulus h ⊆ exterior := fun _ hw => hw.1
  have hBij : BijOn φ (roundAnnulus h) (φ '' roundAnnulus h) :=
    ⟨fun w hw => mem_image_of_mem _ hw, hφinj.mono hsub, fun _ hw => hw⟩
  obtain ⟨A, hFib⟩ := strip_cover_of_conformal_annulus hh (hφ.mono hsub)
    (fun w hw => hφd w (hsub hw)) hBij
  exact ⟨A, hFib, fun s hs => exterior_winding_from_normalization hφ hq hlam hlim hs.1⟩

/-- Direct winding form for a normalized forward chart and its actual
    exterior inverse. The inverse-to-infinity property remains a separately
    verified chart fact; the physical winding is a conclusion. -/
theorem exterior_winding_from_forward_chart {Φ φ : ℂ → ℂ} {q lam s : ℂ}
    (hlam : lam ≠ 0)
    (hΦ : Tendsto (fun z : ℂ => Φ z / z) (Bornology.cobounded ℂ) (𝓝 lam))
    (hφFar : Tendsto φ (Bornology.cobounded ℂ) (Bornology.cobounded ℂ))
    (hInv : ∀ᶠ w in Bornology.cobounded ℂ, Φ (φ w) = w)
    (hφ : DifferentiableOn ℂ φ exterior) (hq : ∀ w ∈ exterior, φ w ≠ q)
    (hs : 0 < s.re) :
    ∃ L : ℝ → ℂ, WindingWitness (fun t : ℝ => φ (annularExp (s + (t : ℂ) * I))) q 1 L :=
  exterior_winding_from_normalization hφ hq (inv_ne_zero hlam)
    (inverse_exterior_normalization hlam hΦ hφFar hInv) hs

end GeneralMultibrot.ExteriorWinding
