module

public import GeneralMultibrot.ExteriorCovering
public import GeneralMultibrot.BoettcherNearInfinity
public import Mathlib.Analysis.Calculus.Deriv.Inverse

noncomputable section

@[expose] public section

/-! # Radial continuation of the actual outer Böttcher chart

A continuous family of outer charts is pulled back to a lower potential
using actual iterate-cover homotopy lifting, not a guessed branch of the
complex d-th root or an assumption about the topology of the filled set.
-/

open Set Filter Topology Function Metric
open GeneralMultibrot.ExteriorCovering GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PowerCovering

namespace GeneralMultibrot.DynamicalBoettcherGlobal

/-- Parameter-paired actual Green superlevel. -/
def greenDomain (d : ℕ) (P : Set ℂ) (s : ℝ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ P ∧ s < greenPotential d p.1 p.2}

/-- Parameter-paired round exterior. -/
def roundDomain (P : Set ℂ) (s : ℝ) : Set (ℂ × ℂ) :=
  {p | p.1 ∈ P ∧ Real.exp s < ‖p.2‖}

/-- Iterate the actual dynamical point without altering the parameter. -/
def familyIter (d n : ℕ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1, (criticalIter d p.1)^[n] p.2)

/-- The lower Green height reached after pulling back n times. -/
def lowerHeight (d n : ℕ) (s : ℝ) : ℝ := s / ((d ^ n : ℕ) : ℝ)

/-- Positive radial scale, in the range of the real exponential. -/
def scale (K t : ℝ) : ℂ := (Real.exp (K * t) : ℂ)

@[simp] theorem scale_zero (K : ℝ) : scale K 0 = 1 := by simp [scale]
theorem scale_ne_zero (K t : ℝ) : scale K t ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem norm_scale (K t : ℝ) : ‖scale K t‖ = Real.exp (K * t) := by
  rw [scale, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem continuous_scale (K : ℝ) : Continuous (scale K) := by
  unfold scale
  exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))

theorem continuous_familyIter (d n : ℕ) : Continuous (familyIter d n) := by
  have hiter : Continuous (fun p : ℂ × ℂ => (criticalIter d p.1)^[n] p.2) := by
    induction n with
    | zero => simpa using continuous_snd
    | succ n ih =>
      simp only [Function.iterate_succ_apply', criticalIter]
      exact (ih.pow d).add continuous_fst
  exact continuous_fst.prodMk hiter

/-- The holomorphic-composition condition used by the actual outer series:
along every one-complex-variable holomorphic pair of parameter and
dynamical point, the chart is holomorphic. This includes the diagonal
parameter map c ↦ Φ_c(c). -/
def CurveHolomorphicOn (φ : ℂ × ℂ → ℂ) (U : Set (ℂ × ℂ)) : Prop :=
  ∀ {V : Set ℂ}, IsOpen V → ∀ {c z : ℂ → ℂ},
    DifferentiableOn ℂ c V → DifferentiableOn ℂ z V →
    (∀ w ∈ V, (c w, z w) ∈ U) →
    DifferentiableOn ℂ (fun w => φ (c w, z w)) V

/-- Precise outer-chart interface on a genuine high-potential domain,
including the continuously parameter-dependent inverse. This interface is
local near infinity; the purpose of the radial continuation below is to
derive the corresponding data on the much larger low-potential domain. -/
structure FamilyChart (d : ℕ) (P : Set ℂ) (S : ℝ)
    (φ χ : ℂ × ℂ → ℂ) : Prop where
  phi_cont : ContinuousOn φ (greenDomain d P S)
  chi_cont : ContinuousOn χ (roundDomain P S)
  phi_norm : ∀ p ∈ greenDomain d P S, ‖φ p‖ = Real.exp (greenPotential d p.1 p.2)
  chi_maps : ∀ q ∈ roundDomain P S, (q.1, χ q) ∈ greenDomain d P S
  phi_chi : ∀ q ∈ roundDomain P S, φ (q.1, χ q) = q.2
  chi_phi : ∀ p ∈ greenDomain d P S, χ (p.1, φ p) = p.2
  conjugacy : ∀ p ∈ greenDomain d P S,
    φ (p.1, criticalIter d p.1 p.2) = φ p ^ d
  holo : CurveHolomorphicOn φ (greenDomain d P S)

theorem FamilyChart.phi_maps {d : ℕ} {P : Set ℂ} {S : ℝ}
    {φ χ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ)
    {p : ℂ × ℂ} (hp : p ∈ greenDomain d P S) :
    (p.1, φ p) ∈ roundDomain P S :=
  ⟨hp.1, by rw [C.phi_norm p hp]; exact Real.exp_lt_exp.mpr hp.2⟩

theorem FamilyChart.phi_injective {d : ℕ} {P : Set ℂ} {S : ℝ}
    {φ χ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ)
    {c z z' : ℂ}
    (hz : (c, z) ∈ greenDomain d P S) (hz' : (c, z') ∈ greenDomain d P S)
    (he : φ (c, z) = φ (c, z')) : z = z' := by
  calc
    z = χ (c, φ (c, z)) := (C.chi_phi (c, z) hz).symm
    _ = χ (c, φ (c, z')) := by rw [he]
    _ = z' := C.chi_phi (c, z') hz' 

theorem familyIter_green_high {d : ℕ} (hd : 2 ≤ d) (P : Set ℂ) (S : ℝ) (n : ℕ) :
    MapsTo (familyIter d n) (greenDomain d P (lowerHeight d n S)) (greenDomain d P S) := by
  intro p hp
  have hN : 0 < ((d ^ n : ℕ) : ℝ) := by
    exact_mod_cast (pow_pos (by omega : 0 < d) n)
  refine ⟨hp.1, ?_⟩
  change S < greenPotential d p.1 ((criticalIter d p.1)^[n] p.2)
  rw [greenPotential_iterate d hd]
  have hh := (div_lt_iff₀ hN).mp hp.2
  simpa [Nat.cast_pow, mul_comm] using hh

theorem familyIter_stays_high {d : ℕ} (hd : 2 ≤ d) {P : Set ℂ} {S : ℝ}
    (hS : 0 ≤ S) (n : ℕ) {p : ℂ × ℂ} (hp : p ∈ greenDomain d P S) :
    familyIter d n p ∈ greenDomain d P S := by
  refine ⟨hp.1, ?_⟩
  change S < greenPotential d p.1 ((criticalIter d p.1)^[n] p.2)
  rw [greenPotential_iterate d hd]
  have hN : (1 : ℝ) ≤ (d : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
  exact hp.2.trans_le (le_mul_of_one_le_left (hS.trans hp.2.le) hN)

theorem FamilyChart.iterated_conjugacy {d : ℕ} (hd : 2 ≤ d) {P : Set ℂ} {S : ℝ}
    (hS : 0 ≤ S) {φ χ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ)
    {p : ℂ × ℂ} (hp : p ∈ greenDomain d P S) (n : ℕ) :
    φ (familyIter d n p) = φ p ^ (d ^ n) := by
  induction n with
  | zero => simp [familyIter]
  | succ n ih =>
    have e : familyIter d (n + 1) p =
        (p.1, criticalIter d p.1 (familyIter d n p).2) := by
      simp [familyIter, Function.iterate_succ_apply']
    rw [e, ← show (familyIter d n p).1 = p.1 from rfl,
      C.conjugacy _ (familyIter_stays_high hd hS n hp), ih, pow_succ, pow_mul]

/-- Radial path in the high outer coordinate, with endpoint parameter
unchanged. -/
def radialTarget (d n : ℕ) (K : ℝ) (φ : ℂ × ℂ → ℂ)
    (x : ℝ × (ℂ × ℂ)) : ℂ × ℂ :=
  (x.2.1, scale K x.1 ^ (d ^ n) * φ (familyIter d n x.2))

/-- The lift under the actual nth iterate of the radial high-coordinate
homotopy. Its initial value is the actual dynamical point, and its
potential increases by K·t, exactly. This is the main radial continuation
mechanism. -/
theorem exists_radial_lift {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {P : Set ℂ} {S K : ℝ} (hK : 0 ≤ K)
    (hcrit : ∀ c ∈ P, greenPotential d c 0 ≤ lowerHeight d n S)
    {φ χ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ) :
    ∃ r : ℝ × (ℂ × ℂ) → ℂ,
      ContinuousOn r (Icc 0 1 ×ˢ greenDomain d P (lowerHeight d n S)) ∧
      (∀ x ∈ Icc 0 1 ×ˢ greenDomain d P (lowerHeight d n S),
        (criticalIter d x.2.1)^[n] (r x) = χ (radialTarget d n K φ x)) ∧
      (∀ p ∈ greenDomain d P (lowerHeight d n S), r (0, p) = p.2) ∧
      ∀ x ∈ Icc 0 1 ×ˢ greenDomain d P (lowerHeight d n S),
        greenPotential d x.2.1 (r x) = greenPotential d x.2.1 x.2.2 + K * x.1 := by
  let A := greenDomain d P (lowerHeight d n S)
  let N : ℕ := d ^ n
  have hN : 0 < (N : ℝ) := by exact_mod_cast (pow_pos (by omega : 0 < d) n)
  have hNd : (N : ℝ) = (d : ℝ) ^ n := by simp [N]
  have hhigh : MapsTo (familyIter d n) A (greenDomain d P S) :=
    familyIter_green_high hd P S n
  have hφc : ContinuousOn (fun p => φ (familyIter d n p)) A :=
    C.phi_cont.comp (continuous_familyIter d n).continuousOn hhigh
  have htargetCont : ContinuousOn (radialTarget d n K φ) (Icc 0 1 ×ˢ A) := by
    have hscaleCont : Continuous (fun x : ℝ × (ℂ × ℂ) => scale K x.1 ^ N) :=
      ((continuous_scale K).comp continuous_fst).pow _
    have hφc' : ContinuousOn (fun x : ℝ × (ℂ × ℂ) => φ (familyIter d n x.2))
        (Icc 0 1 ×ˢ A) :=
      hφc.comp continuous_snd.continuousOn (fun _ hx => hx.2)
    exact (continuous_fst.comp continuous_snd).continuousOn.prodMk (hscaleCont.continuousOn.mul hφc')
  have hnorm : ∀ x ∈ Icc 0 1 ×ˢ A,
      ‖(radialTarget d n K φ x).2‖ =
        Real.exp ((N : ℝ) * (greenPotential d x.2.1 x.2.2 + K * x.1)) := by
    intro x hx
    change ‖scale K x.1 ^ N * φ (familyIter d n x.2)‖ = _
    rw [norm_mul, norm_pow, norm_scale, C.phi_norm _ (hhigh hx.2),
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    change (N : ℝ) * (K * x.1) +
      greenPotential d x.2.1 ((criticalIter d x.2.1)^[n] x.2.2) = _
    rw [greenPotential_iterate d hd, ← hNd]
    ring
  have htargetMaps : MapsTo (radialTarget d n K φ) (Icc 0 1 ×ˢ A) (roundDomain P S) := by
    intro x hx
    refine ⟨hx.2.1, ?_⟩
    rw [hnorm x hx, Real.exp_lt_exp]
    have hG := (div_lt_iff₀ hN).mp hx.2.2
    have hKt : 0 ≤ K * x.1 := mul_nonneg hK hx.1.1
    calc
      S < greenPotential d x.2.1 x.2.2 * (N : ℝ) := hG
      _ = (N : ℝ) * greenPotential d x.2.1 x.2.2 := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hKt) hN.le
  have hg : ContinuousOn (fun x => χ (radialTarget d n K φ x)) (Icc 0 1 ×ˢ A) :=
    C.chi_cont.comp htargetCont htargetMaps
  have hgpot : ∀ x ∈ Icc 0 1 ×ˢ A,
      greenPotential d x.2.1 (χ (radialTarget d n K φ x)) =
        (N : ℝ) * (greenPotential d x.2.1 x.2.2 + K * x.1) := by
    intro x hx
    have hχm := C.chi_maps _ (htargetMaps hx)
    have h := C.phi_norm _ hχm
    rw [C.phi_chi _ (htargetMaps hx), hnorm x hx] at h
    exact (Real.exp_injective h).symm
  have hav : ∀ x ∈ Icc 0 1 ×ˢ A,
      (d : ℝ) ^ n * greenPotential d x.2.1 0 <
        greenPotential d x.2.1 (χ (radialTarget d n K φ x)) := by
    intro x hx
    have h := (le_div_iff₀ hN).mp (hcrit x.2.1 hx.2.1)
    have hgS := (C.chi_maps _ (htargetMaps hx)).2
    rw [← hNd, mul_comm]
    exact h.trans_lt hgS
  have hi : ∀ p ∈ A, (criticalIter d p.1)^[n] p.2 =
      χ (radialTarget d n K φ (0, p)) := by
    intro p hp
    have heq : radialTarget d n K φ (0, p) = (p.1, φ (familyIter d n p)) := by
      simp [radialTarget]
    rw [heq]
    exact (C.chi_phi _ (hhigh hp)).symm
  obtain ⟨r, hr, hvalue, hstart, hpot⟩ :=
    lift_moving_green_iterate hd n
      (A := A) (c := fun x => x.2.1) (g := fun x => χ (radialTarget d n K φ x))
      (continuous_fst.comp continuous_snd).continuousOn hg hav
      (r₀ := fun p => p.2) continuous_snd.continuousOn hi
  refine ⟨r, hr, hvalue, hstart, ?_⟩
  intro x hx
  rw [(hpot x hx).1, hgpot x hx, ← hNd, mul_div_cancel_left₀ _ hN.ne']


/-- Every radial target is in the actual high round region. -/
theorem radialTarget_maps {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {P : Set ℂ} {S K : ℝ} (hK : 0 ≤ K)
    {φ χ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ)
    {x : ℝ × (ℂ × ℂ)} (hx : x ∈ Icc 0 1 ×ˢ greenDomain d P (lowerHeight d n S)) :
    radialTarget d n K φ x ∈ roundDomain P S := by
  refine ⟨hx.2.1, ?_⟩
  have hp := familyIter_green_high hd P S n hx.2
  have hw := ((C.phi_maps hp).2 :
    Real.exp S < ‖φ (familyIter d n x.2)‖)
  have hsc : 1 ≤ ‖scale K x.1‖ := by
    rw [norm_scale, Real.one_le_exp_iff]
    exact mul_nonneg hK hx.1.1
  change Real.exp S < ‖scale K x.1 ^ (d ^ n) * φ (familyIter d n x.2)‖
  rw [norm_mul, norm_pow]
  exact hw.trans_le (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hsc))

/-- At any time when the lifted point is already in the high chart,
divide its outer coordinate by the radial scale: the resulting N-th
power is the original value φ(f^[n](z)). -/
theorem radial_lift_section_power {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {P : Set ℂ} {S K : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K)
    {φ χ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ)
    {r : ℝ × (ℂ × ℂ) → ℂ} {x : ℝ × (ℂ × ℂ)}
    (hx : x ∈ Icc 0 1 ×ˢ greenDomain d P (lowerHeight d n S))
    (hrhigh : (x.2.1, r x) ∈ greenDomain d P S)
    (hvalue : (criticalIter d x.2.1)^[n] (r x) = χ (radialTarget d n K φ x)) :
    (φ (x.2.1, r x) / scale K x.1) ^ (d ^ n) = φ (familyIter d n x.2) := by
  rw [div_pow, ← C.iterated_conjugacy hd hS hrhigh n]
  change φ (x.2.1, (criticalIter d x.2.1)^[n] (r x)) /
    scale K x.1 ^ (d ^ n) = _
  rw [hvalue]
  have h := C.phi_chi _ (radialTarget_maps hd n hK C hx)
  change φ (x.2.1, χ (radialTarget d n K φ x)) =
    scale K x.1 ^ (d ^ n) * φ (familyIter d n x.2) at h
  rw [h]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (scale_ne_zero _ _))

/-- A normalized root extension carries the actual radial path lift plus
a continuous chart with exact Green norm and power identity. -/
structure RadialRootExtension (d n : ℕ) (P : Set ℂ) (S K : ℝ)
    (φ χ ψ : ℂ × ℂ → ℂ) (r : ℝ × (ℂ × ℂ) → ℂ) : Prop where
  lift_cont : ContinuousOn r (Icc 0 1 ×ˢ greenDomain d P (lowerHeight d n S))
  lift_value : ∀ x ∈ Icc 0 1 ×ˢ greenDomain d P (lowerHeight d n S),
    (criticalIter d x.2.1)^[n] (r x) = χ (radialTarget d n K φ x)
  lift_start : ∀ p ∈ greenDomain d P (lowerHeight d n S), r (0, p) = p.2
  lift_green : ∀ x ∈ Icc 0 1 ×ˢ greenDomain d P (lowerHeight d n S),
    greenPotential d x.2.1 (r x) = greenPotential d x.2.1 x.2.2 + K * x.1
  root_def : ∀ p ∈ greenDomain d P (lowerHeight d n S),
    ψ p = φ (p.1, r (1, p)) / scale K 1
  root_cont : ContinuousOn ψ (greenDomain d P (lowerHeight d n S))
  root_norm : ∀ p ∈ greenDomain d P (lowerHeight d n S),
    ‖ψ p‖ = Real.exp (greenPotential d p.1 p.2)
  root_power : ∀ p ∈ greenDomain d P (lowerHeight d n S),
    ψ p ^ (d ^ n) = φ (familyIter d n p)
  root_agree : EqOn ψ φ (greenDomain d P S)

/-- Continuous normalized d^n-root on the entire low-potential domain,
constructed by a radial high lift, with exact norm and power identity.
No fundamental-group or connectedness assumption on the low domain is
used. -/
theorem exists_radial_root_extension {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {P : Set ℂ} {S K : ℝ} (hS : 0 ≤ S) (hKS : S ≤ K)
    (hcrit : ∀ c ∈ P, greenPotential d c 0 ≤ lowerHeight d n S)
    {φ χ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ) :
    ∃ ψ : ℂ × ℂ → ℂ, ∃ r : ℝ × (ℂ × ℂ) → ℂ,
      RadialRootExtension d n P S K φ χ ψ r := by
  let A := greenDomain d P (lowerHeight d n S)
  let N : ℕ := d ^ n
  have hK := hS.trans hKS
  have hN0 : 0 < N := pow_pos (by omega : 0 < d) n
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hL0 : 0 ≤ lowerHeight d n S := div_nonneg hS hNp.le
  have hLS : lowerHeight d n S ≤ S :=
    (div_le_iff₀ hNp).mpr (le_mul_of_one_le_right hS hN1)
  obtain ⟨r, hr, hvalue, hstart, hpot⟩ := exists_radial_lift hd n hK hcrit C
  let ψ : ℂ × ℂ → ℂ := fun p => φ (p.1, r (1,p)) / scale K 1
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have hr1 : ∀ p ∈ A, (p.1, r (1,p)) ∈ greenDomain d P S := by
    intro p hp
    refine ⟨hp.1, ?_⟩
    rw [hpot (1,p) ⟨h1,hp⟩]
    have hGt := hL0.trans_lt hp.2
    simpa only [mul_one] using (hKS.trans_lt (lt_add_of_pos_left K hGt))
  have hr1c : ContinuousOn (fun p : ℂ × ℂ => (p.1, r (1,p))) A :=
    continuous_fst.continuousOn.prodMk
      (hr.comp (by fun_prop) (fun p hp => ⟨h1,hp⟩))
  have hψc : ContinuousOn ψ A :=
    (C.phi_cont.comp hr1c hr1).div_const _
  have hψnorm : ∀ p ∈ A, ‖ψ p‖ = Real.exp (greenPotential d p.1 p.2) := by
    intro p hp
    change ‖φ (p.1, r (1,p)) / scale K 1‖ = _
    rw [norm_div, C.phi_norm _ (hr1 p hp), hpot (1,p) ⟨h1,hp⟩,
      norm_scale, Real.exp_add, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
  have hψpower : ∀ p ∈ A, ψ p ^ N = φ (familyIter d n p) := fun p hp =>
    radial_lift_section_power hd n hS hK C (x := (1,p)) ⟨h1,hp⟩
      (hr1 p hp) (hvalue (1,p) ⟨h1,hp⟩)
  refine ⟨ψ, r, ⟨hr, hvalue, hstart, hpot, fun p hp => rfl,
    hψc, hψnorm, hψpower, ?_⟩⟩
  intro p hp
  have hpA : p ∈ A := ⟨hp.1, hLS.trans_lt hp.2⟩
  let F : ℝ → ℂ := fun t => φ (p.1, r (t,p)) / scale K t
  have hrt : ∀ t ∈ Icc (0 : ℝ) 1, (p.1, r (t,p)) ∈ greenDomain d P S := by
    intro t ht
    refine ⟨hp.1, ?_⟩
    rw [hpot (t,p) ⟨ht,hpA⟩]
    exact hp.2.trans_le (le_add_of_nonneg_right (mul_nonneg hK ht.1))
  have hrtc : ContinuousOn (fun t : ℝ => (p.1, r (t,p))) (Icc 0 1) :=
    continuous_const.continuousOn.prodMk
      (hr.comp (by fun_prop) (fun t ht => ⟨ht,hpA⟩))
  have hFc : ContinuousOn F (Icc 0 1) :=
    (C.phi_cont.comp hrtc hrt).div (continuous_scale K).continuousOn
      (fun t _ => scale_ne_zero K t)
  have hFpow : ∀ t ∈ Icc (0 : ℝ) 1, F t ^ N = φ p ^ N := by
    intro t ht
    exact (radial_lift_section_power hd n hS hK C (x := (t,p)) ⟨ht,hpA⟩
      (hrt t ht) (hvalue (t,p) ⟨ht,hpA⟩)).trans (C.iterated_conjugacy hd hS hp n)
  have hF0 : F 0 = φ p := by
    dsimp [F]
    rw [hstart p hpA, scale_zero, div_one]
  have hφne : φ p ≠ 0 := norm_ne_zero_iff.mp (by rw [C.phi_norm p hp]; positivity)
  exact eq_of_npow_eq hN0 isPreconnected_Icc hFc continuousOn_const hFpow
    (fun _ _ => hφne) h0 hF0 h1


/-- A reverse radial target is already raised to the N-th power: it
starts high and moves down to the prescribed lower round coordinate. -/
def reverseTarget (d n : ℕ) (K : ℝ) (x : ℝ × (ℂ × ℂ)) : ℂ × ℂ :=
  (x.2.1, (scale K (1 - x.1) * x.2.2) ^ (d ^ n))

theorem log_norm_gt_lower {P : Set ℂ} {s : ℝ} {q : ℂ × ℂ}
    (hq : q ∈ roundDomain P s) : s < Real.log ‖q.2‖ :=
  (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos s) hq.2)).mpr hq.2

theorem reverseTarget_norm (d n : ℕ) (K : ℝ) {x : ℝ × (ℂ × ℂ)}
    (hx : x.2.2 ≠ 0) :
    ‖(reverseTarget d n K x).2‖ =
      Real.exp (((d ^ n : ℕ) : ℝ) * (Real.log ‖x.2.2‖ + K * (1 - x.1))) := by
  change ‖(scale K (1 - x.1) * x.2.2) ^ (d ^ n)‖ = _
  rw [norm_pow, norm_mul, norm_scale]
  calc
    (Real.exp (K * (1 - x.1)) * ‖x.2.2‖) ^ (d ^ n) =
        (Real.exp (K * (1 - x.1)) * Real.exp (Real.log ‖x.2.2‖)) ^ (d ^ n) := by
      rw [Real.exp_log (norm_pos_iff.mpr hx)]
    _ = Real.exp (K * (1 - x.1) + Real.log ‖x.2.2‖) ^ (d ^ n) := by
      rw [Real.exp_add]
    _ = Real.exp (((d ^ n : ℕ) : ℝ) * (Real.log ‖x.2.2‖ + K * (1 - x.1))) := by
      rw [← Real.exp_nat_mul, add_comm (K * (1 - x.1))]

/-- Reverse lift from the high inverse chart to a lower round point.
It solves the actual nth-iterate equation, and its potential follows the
same radial scaling in the opposite direction. -/
theorem exists_reverse_radial_lift {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {P : Set ℂ} {S K : ℝ} (hS : 0 ≤ S) (hKS : S ≤ K)
    (hcrit : ∀ c ∈ P, greenPotential d c 0 ≤ lowerHeight d n S)
    {φ χ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ) :
    ∃ r : ℝ × (ℂ × ℂ) → ℂ,
      ContinuousOn r (Icc 0 1 ×ˢ roundDomain P (lowerHeight d n S)) ∧
      (∀ x ∈ Icc 0 1 ×ˢ roundDomain P (lowerHeight d n S),
        (criticalIter d x.2.1)^[n] (r x) = χ (reverseTarget d n K x)) ∧
      (∀ q ∈ roundDomain P (lowerHeight d n S),
        r (0,q) = χ (q.1, scale K 1 * q.2)) ∧
      ∀ x ∈ Icc 0 1 ×ˢ roundDomain P (lowerHeight d n S),
        greenPotential d x.2.1 (r x) = Real.log ‖x.2.2‖ + K * (1 - x.1) := by
  let A := roundDomain P (lowerHeight d n S)
  let N : ℕ := d ^ n
  have hN : 0 < (N : ℝ) := by exact_mod_cast (pow_pos (by omega : 0 < d) n)
  have hNd : (N : ℝ) = (d : ℝ) ^ n := by simp [N]
  have hK := hS.trans hKS
  have hL : 0 ≤ lowerHeight d n S := div_nonneg hS hN.le
  have hqne : ∀ q ∈ A, q.2 ≠ 0 := fun q hq =>
    norm_ne_zero_iff.mp (ne_of_gt (lt_trans (Real.exp_pos _) hq.2))
  have hnorm : ∀ x ∈ Icc 0 1 ×ˢ A, ‖(reverseTarget d n K x).2‖ =
      Real.exp ((N : ℝ) * (Real.log ‖x.2.2‖ + K * (1 - x.1))) :=
    fun x hx => reverseTarget_norm d n K (hqne x.2 hx.2)
  have hm : MapsTo (reverseTarget d n K) (Icc 0 1 ×ˢ A) (roundDomain P S) := by
    intro x hx
    refine ⟨hx.2.1, ?_⟩
    rw [hnorm x hx, Real.exp_lt_exp]
    have hlog := (div_lt_iff₀ hN).mp (log_norm_gt_lower hx.2)
    have hmul : 0 ≤ K * (1 - x.1) := mul_nonneg hK (sub_nonneg.mpr hx.1.2)
    calc
      S < Real.log ‖x.2.2‖ * (N : ℝ) := hlog
      _ = (N : ℝ) * Real.log ‖x.2.2‖ := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hmul) hN.le
  have hm0 : ∀ q ∈ A, (q.1, scale K 1 * q.2) ∈ roundDomain P S := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    change Real.exp S < ‖scale K 1 * q.2‖
    have hlog : 0 < Real.log ‖q.2‖ := hL.trans_lt (log_norm_gt_lower hq)
    have harg : S < K + Real.log ‖q.2‖ := hKS.trans_lt (lt_add_of_pos_right K hlog)
    rw [norm_mul, norm_scale, mul_one, ← Real.exp_log (norm_pos_iff.mpr (hqne q hq)),
      ← Real.exp_add]
    exact Real.exp_lt_exp.mpr harg
  have hsc : Continuous (fun x : ℝ × (ℂ × ℂ) => scale K (1 - x.1)) :=
    (continuous_scale K).comp (continuous_const.sub continuous_fst)
  have htargetCont : Continuous (reverseTarget d n K) :=
    (continuous_fst.comp continuous_snd).prodMk
      ((hsc.mul (continuous_snd.comp continuous_snd)).pow _)
  have hg : ContinuousOn (fun x => χ (reverseTarget d n K x)) (Icc 0 1 ×ˢ A) :=
    C.chi_cont.comp htargetCont.continuousOn hm
  have hgpot : ∀ x ∈ Icc 0 1 ×ˢ A,
      greenPotential d x.2.1 (χ (reverseTarget d n K x)) =
        (N : ℝ) * (Real.log ‖x.2.2‖ + K * (1 - x.1)) := by
    intro x hx
    have h := C.phi_norm _ (C.chi_maps _ (hm hx))
    rw [C.phi_chi _ (hm hx), hnorm x hx] at h
    exact (Real.exp_injective h).symm
  have hrg : ∀ x ∈ Icc 0 1 ×ˢ A,
      (d : ℝ) ^ n * greenPotential d x.2.1 0 <
        greenPotential d x.2.1 (χ (reverseTarget d n K x)) := by
    intro x hx
    have h := (le_div_iff₀ hN).mp (hcrit _ hx.2.1)
    have h' := (C.chi_maps _ (hm hx)).2
    rw [← hNd, mul_comm]
    exact h.trans_lt h'
  let r₀ : ℂ × ℂ → ℂ := fun q => χ (q.1, scale K 1 * q.2)
  have hr₀ : ContinuousOn r₀ A :=
    C.chi_cont.comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn hm0
  have hi : ∀ q ∈ A, (criticalIter d q.1)^[n] (r₀ q) = χ (reverseTarget d n K (0,q)) := by
    intro q hq
    have hr0m : (q.1, r₀ q) ∈ greenDomain d P S := C.chi_maps _ (hm0 q hq)
    have he := C.iterated_conjugacy hd hS hr0m n
    have he' : φ (familyIter d n (q.1, r₀ q)) = (scale K 1 * q.2) ^ N := by
      rw [he, show φ (q.1, r₀ q) = scale K 1 * q.2 from C.phi_chi _ (hm0 q hq)]
    have hh := C.chi_phi _ (familyIter_stays_high hd hS n hr0m)
    change χ (q.1, φ (familyIter d n (q.1,r₀ q))) = (criticalIter d q.1)^[n] (r₀ q) at hh
    rw [he'] at hh
    simpa [reverseTarget] using hh.symm
  obtain ⟨r, hr, hvalue, hstart, hpot⟩ :=
    lift_moving_green_iterate hd n (A := A) (c := fun x => x.2.1)
      (g := fun x => χ (reverseTarget d n K x))
      (continuous_fst.comp continuous_snd).continuousOn hg hrg hr₀ hi
  refine ⟨r, hr, hvalue, hstart, ?_⟩
  intro x hx
  rw [(hpot x hx).1, hgpot x hx, ← hNd, mul_div_cancel_left₀ _ hN.ne']


/-- Raising a lower round point by one full radial step moves it into
the old high round domain. -/
theorem raisedRound_maps {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {P : Set ℂ} {S K : ℝ} (hS : 0 ≤ S) (hKS : S ≤ K)
    {q : ℂ × ℂ} (hq : q ∈ roundDomain P (lowerHeight d n S)) :
    (q.1, scale K 1 * q.2) ∈ roundDomain P S := by
  have hL : 0 ≤ lowerHeight d n S :=
    div_nonneg hS (by positivity : 0 ≤ ((d ^ n : ℕ) : ℝ))
  have hlog : 0 < Real.log ‖q.2‖ := hL.trans_lt (log_norm_gt_lower hq)
  have hqpos : 0 < ‖q.2‖ := lt_trans (Real.exp_pos _) hq.2
  refine ⟨hq.1, ?_⟩
  change Real.exp S < ‖scale K 1 * q.2‖
  rw [norm_mul, norm_scale, mul_one, ← Real.exp_log hqpos, ← Real.exp_add]
  exact Real.exp_lt_exp.mpr (hKS.trans_lt (lt_add_of_pos_right K hlog))

theorem reverseTarget_maps {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {P : Set ℂ} {S K : ℝ} (hK : 0 ≤ K)
    {x : ℝ × (ℂ × ℂ)} (hx : x ∈ Icc 0 1 ×ˢ roundDomain P (lowerHeight d n S)) :
    reverseTarget d n K x ∈ roundDomain P S := by
  have hN : 0 < ((d ^ n : ℕ) : ℝ) := by exact_mod_cast (pow_pos (by omega : 0 < d) n)
  have hpos : 0 < ‖x.2.2‖ := lt_trans (Real.exp_pos _) hx.2.2
  refine ⟨hx.2.1, ?_⟩
  rw [reverseTarget_norm d n K (norm_pos_iff.mp hpos), Real.exp_lt_exp]
  have hlog := (div_lt_iff₀ hN).mp (log_norm_gt_lower hx.2)
  have hmul : 0 ≤ K * (1 - x.1) := mul_nonneg hK (sub_nonneg.mpr hx.1.2)
  calc
    S < Real.log ‖x.2.2‖ * ((d ^ n : ℕ) : ℝ) := hlog
    _ = ((d ^ n : ℕ) : ℝ) * Real.log ‖x.2.2‖ := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hmul) hN.le

theorem RadialRootExtension.root_maps {d n : ℕ} {P : Set ℂ} {S K : ℝ}
    {φ χ ψ : ℂ × ℂ → ℂ} {r : ℝ × (ℂ × ℂ) → ℂ}
    (R : RadialRootExtension d n P S K φ χ ψ r)
    {p : ℂ × ℂ} (hp : p ∈ greenDomain d P (lowerHeight d n S)) :
    (p.1, ψ p) ∈ roundDomain P (lowerHeight d n S) :=
  ⟨hp.1, by rw [R.root_norm p hp]; exact Real.exp_lt_exp.mpr hp.2⟩

/-- The comparison of forward and reverse lifts along the same target
radial path. Their equality at any one time forces equality all along the
path. -/
theorem radial_forward_reverse_eqOn {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {P : Set ℂ} {S K : ℝ} (hK : 0 ≤ K)
    (hcrit : ∀ c ∈ P, greenPotential d c 0 ≤ lowerHeight d n S)
    {φ χ ψ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ)
    {r s : ℝ × (ℂ × ℂ) → ℂ}
    (R : RadialRootExtension d n P S K φ χ ψ r)
    (hs : ContinuousOn s (Icc 0 1 ×ˢ roundDomain P (lowerHeight d n S)))
    (hsvalue : ∀ x ∈ Icc 0 1 ×ˢ roundDomain P (lowerHeight d n S),
      (criticalIter d x.2.1)^[n] (s x) = χ (reverseTarget d n K x))
    {c z w : ℂ} (hp : (c,z) ∈ greenDomain d P (lowerHeight d n S))
    (hq : (c,w) ∈ roundDomain P (lowerHeight d n S))
    (hmatch : φ (familyIter d n (c,z)) = w ^ (d ^ n))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 1)
    (he : r (t₀,(c,z)) = s (1-t₀,(c,w))) :
    EqOn (fun t : ℝ => r (t,(c,z))) (fun t : ℝ => s (1-t,(c,w))) (Icc 0 1) := by
  have htime : ∀ t ∈ Icc (0 : ℝ) 1, 1-t ∈ Icc 0 1 :=
    fun t ht => ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have hrel : ∀ t : ℝ, reverseTarget d n K (1-t,(c,w)) =
      radialTarget d n K φ (t,(c,z)) := by
    intro t
    apply Prod.ext
    · rfl
    · change (scale K (1-(1-t)) * w) ^ (d ^ n) =
        scale K t ^ (d ^ n) * φ (familyIter d n (c,z))
      rw [show 1-(1-t)=t by ring, mul_pow, hmatch]
  have hrc : ContinuousOn (fun t : ℝ => r (t,(c,z))) (Icc 0 1) :=
    R.lift_cont.comp (by fun_prop) (fun t ht => ⟨ht,hp⟩)
  have hsc : ContinuousOn (fun t : ℝ => s (1-t,(c,w))) (Icc 0 1) :=
    hs.comp (by fun_prop) (fun t ht => ⟨htime t ht,hq⟩)
  have hpv : ∀ t ∈ Icc (0 : ℝ) 1,
      (criticalIter d c)^[n] (r (t,(c,z))) = χ (radialTarget d n K φ (t,(c,z))) :=
    fun t ht => R.lift_value (t,(c,z)) ⟨ht,hp⟩
  have hqv : ∀ t ∈ Icc (0 : ℝ) 1,
      (criticalIter d c)^[n] (s (1-t,(c,w))) = χ (radialTarget d n K φ (t,(c,z))) := by
    intro t ht
    rw [← hrel t]
    exact hsvalue (1-t,(c,w)) ⟨htime t ht,hq⟩
  have hN : 0 < ((d ^ n : ℕ) : ℝ) := by exact_mod_cast (pow_pos (by omega : 0 < d) n)
  have hcrit' := (le_div_iff₀ hN).mp (hcrit c hp.1)
  have hav : ∀ t ∈ Icc (0 : ℝ) 1,
      χ (radialTarget d n K φ (t,(c,z))) ∉ criticalValueSet d c n := by
    intro t ht
    apply not_mem_criticalValueSet_of_green_gt hd c n
    have h := (C.chi_maps _ (radialTarget_maps hd n hK C
      (show (t,(c,z)) ∈ Icc 0 1 ×ˢ greenDomain d P (lowerHeight d n S) from ⟨ht,hp⟩))).2
    rw [← Nat.cast_pow, mul_comm]
    exact hcrit'.trans_lt h
  exact moving_iterate_roots_eqOn (by omega : 0 < d) n isPreconnected_Icc
    (continuousOn_const (c := c)) hrc hsc hpv hqv hav ht₀ he

/-- The reverse radial lift provides a joint continuous inverse to the
normalized root extension, including continuous dependence on c. -/
theorem exists_radial_root_inverse {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {P : Set ℂ} {S K : ℝ} (hS : 0 ≤ S) (hKS : S ≤ K)
    (hcrit : ∀ c ∈ P, greenPotential d c 0 ≤ lowerHeight d n S)
    {φ χ ψ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ)
    {r : ℝ × (ℂ × ℂ) → ℂ} (R : RadialRootExtension d n P S K φ χ ψ r) :
    ∃ χ' : ℂ × ℂ → ℂ,
      ContinuousOn χ' (roundDomain P (lowerHeight d n S)) ∧
      (∀ q ∈ roundDomain P (lowerHeight d n S),
        (q.1, χ' q) ∈ greenDomain d P (lowerHeight d n S)) ∧
      (∀ q ∈ roundDomain P (lowerHeight d n S), ψ (q.1, χ' q) = q.2) ∧
      ∀ p ∈ greenDomain d P (lowerHeight d n S), χ' (p.1, ψ p) = p.2 := by
  let A := greenDomain d P (lowerHeight d n S)
  let B := roundDomain P (lowerHeight d n S)
  have hK := hS.trans hKS
  have hN : 0 < ((d ^ n : ℕ) : ℝ) := by exact_mod_cast (pow_pos (by omega : 0 < d) n)
  have hL : 0 ≤ lowerHeight d n S := div_nonneg hS hN.le
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  obtain ⟨s, hs, hsvalue, hsstart, hspot⟩ := exists_reverse_radial_lift hd n hS hKS hcrit C
  let χ' : ℂ × ℂ → ℂ := fun q => s (1,q)
  have hχc : ContinuousOn χ' B := hs.comp (by fun_prop) (fun q hq => ⟨h1,hq⟩)
  have hχm : ∀ q ∈ B, (q.1, χ' q) ∈ A := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    change lowerHeight d n S < greenPotential d q.1 (s (1,q))
    rw [hspot (1,q) ⟨h1,hq⟩, sub_self, mul_zero, add_zero]
    exact log_norm_gt_lower hq
  refine ⟨χ', hχc, hχm, ?_, ?_⟩
  · intro q hq
    have hp : (q.1, χ' q) ∈ A := hχm q hq
    have hmatch : φ (familyIter d n (q.1, χ' q)) = q.2 ^ (d ^ n) := by
      change φ (q.1, (criticalIter d q.1)^[n] (s (1,q))) = _
      rw [hsvalue (1,q) ⟨h1,hq⟩]
      have h := C.phi_chi _ (reverseTarget_maps hd n hK
        (show (1,q) ∈ Icc 0 1 ×ˢ B from ⟨h1,hq⟩))
      change φ (q.1, χ (reverseTarget d n K (1,q))) =
        (scale K (1-1) * q.2) ^ (d ^ n) at h
      simpa using h
    have he0 : r (0,(q.1,χ' q)) = s (1-0,(q.1,q.2)) := by
      rw [R.lift_start _ hp, sub_zero]
    have he := radial_forward_reverse_eqOn hd n hK hcrit C R hs hsvalue
      hp hq hmatch h0 he0 h1
    have hr1 : r (1,(q.1,χ' q)) = χ (q.1,scale K 1 * q.2) := by
      change r (1,(q.1,χ' q)) = s (1-1,(q.1,q.2)) at he
      rw [sub_self, hsstart _ hq] at he
      exact he
    rw [R.root_def _ hp, hr1]
    have h := C.phi_chi _ (raisedRound_maps hd n hS hKS hq)
    change φ (q.1,χ (q.1,scale K 1 * q.2)) = scale K 1 * q.2 at h
    rw [h, mul_div_cancel_left₀ _ (scale_ne_zero _ _)]
  · intro p hp
    have hq : (p.1,ψ p) ∈ B := R.root_maps hp
    have hmatch := (R.root_power p hp).symm
    have hr1 : (p.1, r (1,p)) ∈ greenDomain d P S := by
      refine ⟨hp.1, ?_⟩
      rw [R.lift_green (1,p) ⟨h1,hp⟩, mul_one]
      exact hKS.trans_lt (lt_add_of_pos_left K (hL.trans_lt hp.2))
    have he1 : r (1,(p.1,p.2)) = s (1-1,(p.1,ψ p)) := by
      change r (1,p) = s (1-1,(p.1,ψ p))
      rw [sub_self, hsstart _ hq, R.root_def p hp,
        ← mul_div_assoc, mul_div_cancel_left₀ _ (scale_ne_zero _ _)]
      exact (C.chi_phi _ hr1).symm
    have he := radial_forward_reverse_eqOn hd n hK hcrit C R hs hsvalue
      hp hq hmatch h1 he1 h0
    change r (0,p) = s (1-0,(p.1,ψ p)) at he
    rw [sub_zero, R.lift_start p hp] at he
    exact he.symm


/-- The next dynamical iterate stays in a nonnegative Green superlevel. -/
theorem greenDomain_step {d : ℕ} (hd : 2 ≤ d) {P : Set ℂ} {s : ℝ} (hs : 0 ≤ s)
    {p : ℂ × ℂ} (hp : p ∈ greenDomain d P s) :
    (p.1, criticalIter d p.1 p.2) ∈ greenDomain d P s := by
  simpa [familyIter] using familyIter_stays_high hd hs 1 hp

/-- The extended normalized chart satisfies the same actual dynamical
functional equation on all lower potentials. Equality of the candidate
Nth roots is proved along the radial path, starting at its high endpoint. -/
theorem RadialRootExtension.conjugacy {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {P : Set ℂ} {S K : ℝ} (hS : 0 ≤ S) (hKS : S ≤ K)
    {φ χ ψ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ)
    {r : ℝ × (ℂ × ℂ) → ℂ} (R : RadialRootExtension d n P S K φ χ ψ r)
    {p : ℂ × ℂ} (hp : p ∈ greenDomain d P (lowerHeight d n S)) :
    ψ (p.1, criticalIter d p.1 p.2) = ψ p ^ d := by
  let A := greenDomain d P (lowerHeight d n S)
  let N : ℕ := d ^ n
  have hN0 : 0 < N := pow_pos (by omega : 0 < d) _
  have hNp : 0 ≤ (N : ℝ) := by positivity
  have hL : 0 ≤ lowerHeight d n S := div_nonneg hS hNp
  have hK := hS.trans hKS
  have hcompare : ∀ q ∈ A,
      ψ (q.1, criticalIter d q.1 q.2) ^ N = (ψ q ^ d) ^ N := by
    intro q hq
    have he : familyIter d n (q.1,criticalIter d q.1 q.2) =
        ((familyIter d n q).1, criticalIter d q.1 (familyIter d n q).2) := by
      apply Prod.ext
      · rfl
      · change (criticalIter d q.1)^[n] (criticalIter d q.1 q.2) =
          criticalIter d q.1 ((criticalIter d q.1)^[n] q.2)
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    rw [R.root_power _ (greenDomain_step hd hL hq), he]
    change φ ((familyIter d n q).1, criticalIter d (familyIter d n q).1 (familyIter d n q).2) =
      (ψ q ^ d) ^ N
    rw [C.conjugacy _ (familyIter_green_high hd P S n hq),
      ← R.root_power q hq, ← pow_mul, ← pow_mul, mul_comm N d]
  let a : ℝ → ℂ × ℂ := fun t => (p.1, r (t,p))
  let b : ℝ → ℂ × ℂ := fun t => (p.1, criticalIter d p.1 (r (t,p)))
  have ha : MapsTo a (Icc 0 1) A := by
    intro t ht
    refine ⟨hp.1, ?_⟩
    change lowerHeight d n S < greenPotential d p.1 (r (t,p))
    rw [R.lift_green (t,p) ⟨ht,hp⟩]
    exact hp.2.trans_le (le_add_of_nonneg_right (mul_nonneg hK ht.1))
  have hb : MapsTo b (Icc 0 1) A := fun t ht => greenDomain_step hd hL (ha ht)
  have hrc : ContinuousOn (fun t : ℝ => r (t,p)) (Icc 0 1) :=
    R.lift_cont.comp (by fun_prop) (fun t ht => ⟨ht,hp⟩)
  have hac : ContinuousOn a (Icc 0 1) := continuous_const.continuousOn.prodMk hrc
  have hbc : ContinuousOn b (Icc 0 1) := continuous_const.continuousOn.prodMk
    ((hrc.pow d).add continuousOn_const)
  let F : ℝ → ℂ := fun t => ψ (b t)
  let H : ℝ → ℂ := fun t => ψ (a t) ^ d
  have hFc : ContinuousOn F (Icc 0 1) := R.root_cont.comp hbc hb
  have hHc : ContinuousOn H (Icc 0 1) := (R.root_cont.comp hac ha).pow d
  have hpow : ∀ t ∈ Icc (0 : ℝ) 1, F t ^ N = H t ^ N := fun t ht => hcompare _ (ha ht)
  have hH0 : ∀ t ∈ Icc (0 : ℝ) 1, H t ≠ 0 := fun t ht =>
    pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [R.root_norm _ (ha ht)]; positivity))
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have ha1 : a 1 ∈ greenDomain d P S := by
    refine ⟨hp.1, ?_⟩
    change S < greenPotential d p.1 (r (1,p))
    rw [R.lift_green (1,p) ⟨h1,hp⟩, mul_one]
    exact hKS.trans_lt (lt_add_of_pos_left K (hL.trans_lt hp.2))
  have hb1 : b 1 ∈ greenDomain d P S := greenDomain_step hd hS ha1
  have hEq1 : F 1 = H 1 := by
    change ψ (b 1) = ψ (a 1) ^ d
    rw [R.root_agree hb1, R.root_agree ha1]
    exact C.conjugacy _ ha1
  have he := eq_of_npow_eq hN0 isPreconnected_Icc hFc hHc hpow hH0 h1 hEq1 h0
  change ψ (p.1, criticalIter d p.1 (r (0,p))) = ψ (p.1, r (0,p)) ^ d at he
  rw [R.lift_start p hp] at he
  exact he

/-- A normalized continuous root of the actual higher iterate coordinate
is holomorphic along every holomorphic pair of parameter/dynamical input.
This proves in particular holomorphy of the diagonal parameter coordinate
wherever its potential is strictly above the critical point's potential. -/
theorem RadialRootExtension.curve_holo {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {P : Set ℂ} {S K : ℝ}
    {φ χ ψ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ)
    {r : ℝ × (ℂ × ℂ) → ℂ} (R : RadialRootExtension d n P S K φ χ ψ r) :
    CurveHolomorphicOn ψ (greenDomain d P (lowerHeight d n S)) := by
  intro V hV c z hc hz hm
  have hiter : ∀ m : ℕ, DifferentiableOn ℂ (fun w => (criticalIter d (c w))^[m] (z w)) V := by
    intro m
    induction m with
    | zero => simpa using hz
    | succ m ih =>
      simp only [Function.iterate_succ_apply', criticalIter]
      exact (ih.pow d).add hc
  have hF := C.holo hV hc (hiter n) (fun w hw => familyIter_green_high hd P S n (hm w hw))
  have hψ : ContinuousOn (fun w => ψ (c w,z w)) V :=
    R.root_cont.comp (hc.continuousOn.prodMk hz.continuousOn) hm
  intro w hw
  let N : ℕ := d ^ n
  have hN : N ≠ 0 := pow_ne_zero _ (by omega)
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hψ0 : ψ (c w,z w) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [R.root_norm _ (hm w hw)]; positivity)
  have hp := hasDerivAt_pow N (ψ (c w,z w))
  have hpowne : (N : ℂ) * (ψ (c w,z w)) ^ (N - 1) ≠ 0 :=
    mul_ne_zero hN' (pow_ne_zero _ hψ0)
  have hh := (hF.differentiableAt (hV.mem_nhds hw)).hasDerivAt
  have hcomp : (fun v : ℂ => v ^ N) ∘ (fun w => ψ (c w,z w)) =ᶠ[𝓝 w]
      (fun w => φ (c w,(criticalIter d (c w))^[n] (z w))) := by
    filter_upwards [hV.mem_nhds hw] with v hv
    exact R.root_power _ (hm v hv)
  exact (HasDerivAt.of_comp_left (hψ.continuousAt (hV.mem_nhds hw)) hp hh hpowne hcomp).differentiableAt.differentiableWithinAt

/-- The complete finite extension theorem: lower the height from S to
S/d^n whenever the lower height is at least the critical point's
potential throughout the parameter family. The new chart has a joint
continuous inverse, the actual functional equation, exact norm, and
holomorphic composition, and agrees with the old chart on its domain. -/
theorem exists_familyChart_lower {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    {P : Set ℂ} {S : ℝ} (hS : 0 ≤ S)
    (hcrit : ∀ c ∈ P, greenPotential d c 0 ≤ lowerHeight d n S)
    {φ χ : ℂ × ℂ → ℂ} (C : FamilyChart d P S φ χ) :
    ∃ ψ χ' : ℂ × ℂ → ℂ,
      FamilyChart d P (lowerHeight d n S) ψ χ' ∧
      EqOn ψ φ (greenDomain d P S) ∧
      ∀ p ∈ greenDomain d P (lowerHeight d n S), ψ p ^ (d ^ n) = φ (familyIter d n p) := by
  let K := S + 1
  have hKS : S ≤ K := le_add_of_nonneg_right zero_le_one
  obtain ⟨ψ,r,R⟩ := exists_radial_root_extension hd n hS hKS hcrit C
  obtain ⟨χ',hχc,hχm,hφχ,hχφ⟩ := exists_radial_root_inverse hd n hS hKS hcrit C R
  exact ⟨ψ, χ', ⟨R.root_cont, hχc, R.root_norm, hχm, hφχ, hχφ,
      fun p hp => R.conjugacy hd n hS hKS C hp, R.curve_holo hd n C⟩,
    R.root_agree, R.root_power⟩


/-! # Compatibility and patching of actual lower charts -/

theorem FamilyChart.restrict {d : ℕ} {P Q : Set ℂ} {S : ℝ} {φ χ : ℂ × ℂ → ℂ}
    (C : FamilyChart d P S φ χ) (hQP : Q ⊆ P) : FamilyChart d Q S φ χ := by
  have hG : greenDomain d Q S ⊆ greenDomain d P S := fun p hp => ⟨hQP hp.1, hp.2⟩
  have hR : roundDomain Q S ⊆ roundDomain P S := fun p hp => ⟨hQP hp.1, hp.2⟩
  refine ⟨C.phi_cont.mono hG, C.chi_cont.mono hR,
    (fun p hp => C.phi_norm p (hG hp)), ?_,
    (fun q hq => C.phi_chi q (hR hq)), (fun p hp => C.chi_phi p (hG hp)),
    (fun p hp => C.conjugacy p (hG hp)), ?_⟩
  · intro q hq
    exact ⟨hq.1, (C.chi_maps q (hR hq)).2⟩
  · intro V hV c z hc hz hm
    exact C.holo hV hc hz (fun w hw => hG (hm w hw))

theorem greenDomain_isOpen {d : ℕ} (hd : 2 ≤ d) {P : Set ℂ} (hP : IsOpen P) (s : ℝ) :
    IsOpen (greenDomain d P s) :=
  (hP.preimage continuous_fst).inter (isOpen_lt continuous_const (continuous_greenPotential d hd))

theorem roundDomain_isOpen {P : Set ℂ} (hP : IsOpen P) (s : ℝ) :
    IsOpen (roundDomain P s) :=
  (hP.preimage continuous_fst).inter (isOpen_lt continuous_const continuous_snd.norm)

/-- Any two normalized charts which agree sufficiently high up agree on
their entire common lower domain. A radial path in the first chart stays
in the overlap and reaches the common high domain. A sufficiently high
iterate places the whole path there, so the two chart values are
continuous roots of the same function and agree at the high endpoint.
This avoids an assumption of global connectivity or monodromy. -/
theorem familyChart_agree_of_agree_high {d : ℕ} (hd : 2 ≤ d)
    {P Q : Set ℂ} {S T H : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    {φ χ ψ ξ : ℂ × ℂ → ℂ}
    (C : FamilyChart d P S φ χ) (D : FamilyChart d Q T ψ ξ)
    (hagree : ∀ p ∈ greenDomain d P S, p ∈ greenDomain d Q T →
      H < greenPotential d p.1 p.2 → φ p = ψ p)
    {p : ℂ × ℂ} (hp : p ∈ greenDomain d P S) (hq : p ∈ greenDomain d Q T) :
    φ p = ψ p := by
  let G := greenPotential d p.1 p.2
  let K := max (H - G + 1) 0
  have hG : 0 < G := hS.trans_lt hp.2
  have hK : 0 ≤ K := le_max_right _ _
  have hKG : H < G + K := by dsimp [K]; linarith [le_max_left (H-G+1) (0:ℝ)]
  let a : ℝ → ℂ × ℂ := fun t => (p.1, scale K t * φ p)
  have ham : MapsTo a (Icc 0 1) (roundDomain P S) := by
    intro t ht
    refine ⟨hp.1, ?_⟩
    change Real.exp S < ‖scale K t * φ p‖
    rw [norm_mul, norm_scale, C.phi_norm p hp, ← Real.exp_add, Real.exp_lt_exp]
    change S < K * t + G
    linarith [hp.2, mul_nonneg hK ht.1]
  have hac : Continuous a := continuous_const.prodMk ((continuous_scale K).mul continuous_const)
  let γ : ℝ → ℂ × ℂ := fun t => (p.1, χ (a t))
  have hγc : ContinuousOn γ (Icc 0 1) :=
    continuousOn_const.prodMk (C.chi_cont.comp hac.continuousOn ham)
  have hγP : MapsTo γ (Icc 0 1) (greenDomain d P S) := fun t ht =>
    C.chi_maps _ (ham ht)
  have hγG : ∀ t ∈ Icc (0 : ℝ) 1, greenPotential d (γ t).1 (γ t).2 = G + K*t := by
    intro t ht
    have h := C.phi_norm _ (hγP ht)
    change ‖φ (p.1,χ (a t))‖ = Real.exp (greenPotential d p.1 (χ (a t))) at h
    rw [C.phi_chi _ (ham ht)] at h
    change ‖scale K t * φ p‖ = Real.exp (greenPotential d p.1 (χ (a t))) at h
    rw [norm_mul,norm_scale,C.phi_norm p hp,← Real.exp_add] at h
    have h' := (Real.exp_injective h).symm
    change greenPotential d p.1 (χ (a t)) = G + K*t
    simpa only [add_comm] using h'
  have hγQ : MapsTo γ (Icc 0 1) (greenDomain d Q T) := by
    intro t ht
    exact ⟨hq.1, by rw [hγG t ht]; exact hq.2.trans_le (le_add_of_nonneg_right (mul_nonneg hK ht.1))⟩
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hd1).eventually_gt_atTop (H / G)).exists
  have hn' : H < (d : ℝ)^n * G := (div_lt_iff₀ hG).mp hn
  have hpow : ∀ t ∈ Icc (0 : ℝ) 1, φ (γ t) ^ (d ^ n) = ψ (γ t) ^ (d ^ n) := by
    intro t ht
    rw [← C.iterated_conjugacy hd hS (hγP ht) n,
      ← D.iterated_conjugacy hd hT (hγQ ht) n]
    apply hagree _ (familyIter_stays_high hd hS n (hγP ht))
      (familyIter_stays_high hd hT n (hγQ ht))
    rw [show greenPotential d (familyIter d n (γ t)).1 (familyIter d n (γ t)).2 =
      (d : ℝ)^n * greenPotential d (γ t).1 (γ t).2 from greenPotential_iterate d hd _ _ _,
      hγG t ht]
    exact hn'.trans_le (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hK ht.1))
      (pow_nonneg (by positivity) _))
  have h0 : (0 : ℝ) ∈ Icc 0 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc 0 1 := by simp
  have h1eq : φ (γ 1) = ψ (γ 1) :=
    hagree _ (hγP h1) (hγQ h1) (by rw [hγG 1 h1, mul_one]; exact hKG)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ t) ≠ 0 :=
    fun t ht => norm_ne_zero_iff.mp (by rw [D.phi_norm _ (hγQ ht)]; positivity)
  have h := eq_of_npow_eq (pow_pos (by omega : 0 < d) n) isPreconnected_Icc
    (C.phi_cont.comp hγc hγP) (D.phi_cont.comp hγc hγQ) hpow hne h1 h1eq h0
  have hγ0 : γ 0 = p := by
    apply Prod.ext
    · rfl
    · change χ (p.1,scale K 0 * φ p) = p.2
      rw [scale_zero, one_mul]
      exact C.chi_phi p hp
  change φ (γ 0) = ψ (γ 0) at h
  rwa [hγ0] at h

/-- High-chart availability on a parameter neighborhood, for every
sufficiently large potential threshold. Only this near-infinity input is
needed to construct the global chart. -/
def UniformOuterCharts (d : ℕ) (Φ : ℂ × ℂ → ℂ) : Prop :=
  ∀ c : ℂ, ∃ P : Set ℂ, IsOpen P ∧ c ∈ P ∧
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S ≥ S₀, ∃ χ : ℂ × ℂ → ℂ, FamilyChart d P S Φ χ

/-- Local chart data at an arbitrary positive-height window above the
actual critical-point potential, together with agreement with the
fixed germ Φ on some higher cutoff. -/
structure LocalChart (d : ℕ) (Φ : ℂ × ℂ → ℂ) where
  P : Set ℂ
  openP : IsOpen P
  s : ℝ
  nonneg : 0 ≤ s
  critical_lt : ∀ c ∈ P, greenPotential d c 0 < s
  high : ℝ
  φ : ℂ × ℂ → ℂ
  χ : ℂ × ℂ → ℂ
  chart : FamilyChart d P s φ χ
  high_agree : EqOn φ Φ (greenDomain d P high)

/-- Every height strictly above G_c(0) has a lower chart on an open
parameter neighborhood whose lower cutoff stays strictly below the
prescribed height. Choose the intermediate height first, and then a
sufficiently large iterate so that its scaled height lies in the known
near-infinity chart. -/
theorem exists_localChart {d : ℕ} (hd : 2 ≤ d) {Φ : ℂ × ℂ → ℂ}
    (outer : UniformOuterCharts d Φ) {c : ℂ} {H : ℝ}
    (hH : greenPotential d c 0 < H) :
    ∃ L : LocalChart d Φ, c ∈ L.P ∧ L.s < H := by
  obtain ⟨P,hP,hc,S₀,hS₀,houter⟩ := outer c
  let s := (greenPotential d c 0 + H) / 2
  have hs0 : greenPotential d c 0 < s := by dsimp [s]; linarith
  have hsH : s < H := by dsimp [s]; linarith
  have hs : 0 < s := (greenPotential_nonneg d hd c 0).trans_lt hs0
  have hp0 : Continuous (fun c : ℂ => (c,(0:ℂ))) :=
    continuous_id.prodMk continuous_const
  have hG0 : Continuous (fun c : ℂ => greenPotential d c 0) := by
    change Continuous ((fun p : ℂ × ℂ => greenPotential d p.1 p.2) ∘ (fun c : ℂ => (c,(0:ℂ))))
    exact (continuous_greenPotential d hd).comp hp0
  let Q : Set ℂ := P ∩ {p : ℂ | greenPotential d p 0 < s}
  have hQ : IsOpen Q := hP.inter (isOpen_lt hG0 continuous_const)
  have hcQ : c ∈ Q := ⟨hc,hs0⟩
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hd1).eventually_gt_atTop (S₀ / s)).exists
  let S := ((d ^ n : ℕ) : ℝ) * s
  have hn' : S₀ ≤ S := by
    have h := (div_lt_iff₀ hs).mp hn
    exact (by simpa [S, Nat.cast_pow] using h.le)
  have hS := hS₀.trans hn'
  obtain ⟨χ, C⟩ := houter S hn'
  have hQC := C.restrict (Q := Q) (fun c hc => hc.1)
  have hN : ((d ^ n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (pow_ne_zero _ (by omega : d ≠ 0))
  have hheight : lowerHeight d n S = s := by
    dsimp [lowerHeight, S]
    exact mul_div_cancel_left₀ _ hN
  obtain ⟨φ,χ',D,hagree,_⟩ := exists_familyChart_lower hd n hS
    (P := Q) (fun c hc => by rw [hheight]; exact hc.2.le) hQC
  rw [hheight] at D
  exact ⟨⟨Q,hQ,s,hs.le,fun c hc => hc.2,S,φ,χ',D,hagree⟩, hcQ, hsH⟩

/-- Any two such local charts agree on their common forward domain. -/
theorem LocalChart.forward_agree {d : ℕ} (hd : 2 ≤ d) {Φ : ℂ × ℂ → ℂ}
    (L L' : LocalChart d Φ)
    {p : ℂ × ℂ} (hp : p ∈ greenDomain d L.P L.s)
    (hp' : p ∈ greenDomain d L'.P L'.s) :
    L.φ p = L'.φ p :=
  familyChart_agree_of_agree_high hd L.nonneg L'.nonneg (H := max L.high L'.high)
    L.chart L'.chart (fun _ hq hq' hh =>
      (L.high_agree ⟨hq.1,(le_max_left _ _).trans_lt hh⟩).trans
        (L'.high_agree ⟨hq'.1,(le_max_right _ _).trans_lt hh⟩).symm) hp hp'

/-- Any two such local charts agree on their common inverse domain, by
their precise Green modulus and forward compatibility. -/
theorem LocalChart.inverse_agree {d : ℕ} (hd : 2 ≤ d) {Φ : ℂ × ℂ → ℂ}
    (L L' : LocalChart d Φ) {q : ℂ × ℂ}
    (hq : q ∈ roundDomain L.P L.s) (hq' : q ∈ roundDomain L'.P L'.s) :
    L.χ q = L'.χ q := by
  have h1 := L.chart.chi_maps q hq
  have hn := L.chart.phi_norm _ h1
  rw [L.chart.phi_chi q hq] at hn
  have h2 : (q.1,L.χ q) ∈ greenDomain d L'.P L'.s := by
    refine ⟨hq'.1, ?_⟩
    have hh := hq'.2
    rw [hn] at hh
    exact Real.exp_lt_exp.mp hh
  have he := L.forward_agree hd L' h1 h2
  have hinv := L'.chart.chi_phi _ h2
  rw [← he, L.chart.phi_chi q hq] at hinv
  exact hinv.symm


/-- Actual global dynamical domain, above the parameter's critical-point
potential. For c in the Multibrot set this is the whole filled-Julia
exterior. -/
def dynamicalDomain (d : ℕ) : Set (ℂ × ℂ) :=
  {p | greenPotential d p.1 0 < greenPotential d p.1 p.2}

/-- Its actual round target, with inner radius exp G_c(0). -/
def dynamicalRound (d : ℕ) : Set (ℂ × ℂ) :=
  {q | Real.exp (greenPotential d q.1 0) < ‖q.2‖}

/-- Every local chart domain lies inside the corresponding actual global
dynamical domain. -/
theorem LocalChart.green_sub_global {d : ℕ} {Φ : ℂ × ℂ → ℂ} (L : LocalChart d Φ) :
    greenDomain d L.P L.s ⊆ dynamicalDomain d :=
  fun p hp => (L.critical_lt p.1 hp.1).trans hp.2

theorem LocalChart.round_sub_global {d : ℕ} {Φ : ℂ × ℂ → ℂ} (L : LocalChart d Φ) :
    roundDomain L.P L.s ⊆ dynamicalRound d :=
  fun q hq => (Real.exp_lt_exp.mpr (L.critical_lt q.1 hq.1)).trans hq.2

/-- The fully patched global dynamical chart at all actual escaping points
with potential greater than that of the critical point; the forward and
inverse coordinates are jointly continuous in parameter and point. -/
structure GlobalChart (d : ℕ) (φ χ : ℂ × ℂ → ℂ) : Prop where
  phi_cont : ContinuousOn φ (dynamicalDomain d)
  chi_cont : ContinuousOn χ (dynamicalRound d)
  phi_norm : ∀ p ∈ dynamicalDomain d, ‖φ p‖ = Real.exp (greenPotential d p.1 p.2)
  chi_maps : ∀ q ∈ dynamicalRound d, (q.1, χ q) ∈ dynamicalDomain d
  phi_chi : ∀ q ∈ dynamicalRound d, φ (q.1, χ q) = q.2
  chi_phi : ∀ p ∈ dynamicalDomain d, χ (p.1, φ p) = p.2
  conjugacy : ∀ p ∈ dynamicalDomain d,
    φ (p.1, criticalIter d p.1 p.2) = φ p ^ d
  holo : CurveHolomorphicOn φ (dynamicalDomain d)

/-- Patch the lower local charts constructed by radial homotopy. Both
coordinates are uniquely determined by their common high germ. All
local compatibility, family continuity, conjugacy, and holomorphic
composition are preserved. No connectivity of M or a Julia set is
assumed in this construction. -/
theorem exists_globalChart {d : ℕ} (hd : 2 ≤ d) {Φ : ℂ × ℂ → ℂ}
    (outer : UniformOuterCharts d Φ) :
    ∃ φ χ : ℂ × ℂ → ℂ,
      GlobalChart d φ χ ∧
      (∀ L : LocalChart d Φ, EqOn φ L.φ (greenDomain d L.P L.s)) ∧
      (∀ L : LocalChart d Φ, EqOn χ L.χ (roundDomain L.P L.s)) := by
  classical
  let D := dynamicalDomain d
  let E := dynamicalRound d
  choose L hLP hLs using fun p : D => exists_localChart hd outer p.2
  have hlog : ∀ q : E, greenPotential d q.1.1 0 < Real.log ‖q.1.2‖ := fun q =>
    (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) q.2)).mpr q.2
  choose J hJP hJs using fun q : E => exists_localChart hd outer (hlog q)
  have hLmem : ∀ p : D, (p : ℂ × ℂ) ∈ greenDomain d (L p).P (L p).s :=
    fun p => ⟨hLP p,hLs p⟩
  have hJmem : ∀ q : E, (q : ℂ × ℂ) ∈ roundDomain (J q).P (J q).s := by
    intro q
    refine ⟨hJP q, ?_⟩
    exact (Real.lt_log_iff_exp_lt (lt_trans (Real.exp_pos _) q.2)).mp (hJs q)
  let φ : ℂ × ℂ → ℂ := fun p => if hp : p ∈ D then (L ⟨p,hp⟩).φ p else 0
  let χ : ℂ × ℂ → ℂ := fun q => if hq : q ∈ E then (J ⟨q,hq⟩).χ q else 0
  have hφagree : ∀ L₀ : LocalChart d Φ, EqOn φ L₀.φ (greenDomain d L₀.P L₀.s) := by
    intro L₀ p hp
    have hpD : p ∈ D := L₀.green_sub_global hp
    dsimp [φ]
    rw [dite_eq_left hpD]
    exact (L ⟨p,hpD⟩).forward_agree hd L₀ (hLmem ⟨p,hpD⟩) hp
  have hχagree : ∀ L₀ : LocalChart d Φ, EqOn χ L₀.χ (roundDomain L₀.P L₀.s) := by
    intro L₀ q hq
    have hqE : q ∈ E := L₀.round_sub_global hq
    dsimp [χ]
    rw [dite_eq_left hqE]
    exact (J ⟨q,hqE⟩).inverse_agree hd L₀ (hJmem ⟨q,hqE⟩) hq
  have hφcont : ContinuousOn φ D := by
    intro p hp
    let L₀ := L ⟨p,hp⟩
    have hpL : p ∈ greenDomain d L₀.P L₀.s := hLmem ⟨p,hp⟩
    have hnh := (greenDomain_isOpen hd L₀.openP L₀.s).mem_nhds hpL
    have h := L₀.chart.phi_cont.continuousAt hnh
    have he : φ =ᶠ[𝓝 p] L₀.φ := by
      filter_upwards [hnh] with q hq
      exact hφagree L₀ hq
    exact (h.congr_of_eventuallyEq he).continuousWithinAt
  have hχcont : ContinuousOn χ E := by
    intro q hq
    let L₀ := J ⟨q,hq⟩
    have hqL : q ∈ roundDomain L₀.P L₀.s := hJmem ⟨q,hq⟩
    have hnh := (roundDomain_isOpen L₀.openP L₀.s).mem_nhds hqL
    have h := L₀.chart.chi_cont.continuousAt hnh
    have he : χ =ᶠ[𝓝 q] L₀.χ := by
      filter_upwards [hnh] with p hp
      exact hχagree L₀ hp
    exact (h.congr_of_eventuallyEq he).continuousWithinAt
  have hφnorm : ∀ p ∈ D, ‖φ p‖ = Real.exp (greenPotential d p.1 p.2) := by
    intro p hp
    let L₀ := L ⟨p,hp⟩
    have hpL : p ∈ greenDomain d L₀.P L₀.s := hLmem ⟨p,hp⟩
    rw [hφagree L₀ hpL]
    exact L₀.chart.phi_norm p hpL
  have hχm : ∀ q ∈ E, (q.1,χ q) ∈ D := by
    intro q hq
    let L₀ := J ⟨q,hq⟩
    have hqL : q ∈ roundDomain L₀.P L₀.s := hJmem ⟨q,hq⟩
    rw [hχagree L₀ hqL]
    exact L₀.green_sub_global (L₀.chart.chi_maps q hqL)
  have hφχ : ∀ q ∈ E, φ (q.1,χ q) = q.2 := by
    intro q hq
    let L₀ := J ⟨q,hq⟩
    have hqL : q ∈ roundDomain L₀.P L₀.s := hJmem ⟨q,hq⟩
    rw [hχagree L₀ hqL, hφagree L₀ (L₀.chart.chi_maps q hqL)]
    exact L₀.chart.phi_chi q hqL
  have hχφ : ∀ p ∈ D, χ (p.1,φ p) = p.2 := by
    intro p hp
    let L₀ := L ⟨p,hp⟩
    have hpL : p ∈ greenDomain d L₀.P L₀.s := hLmem ⟨p,hp⟩
    rw [hφagree L₀ hpL, hχagree L₀ (L₀.chart.phi_maps hpL)]
    exact L₀.chart.chi_phi p hpL
  have hconj : ∀ p ∈ D, φ (p.1,criticalIter d p.1 p.2) = φ p ^ d := by
    intro p hp
    let L₀ := L ⟨p,hp⟩
    have hpL : p ∈ greenDomain d L₀.P L₀.s := hLmem ⟨p,hp⟩
    rw [hφagree L₀ hpL, hφagree L₀ (greenDomain_step hd L₀.nonneg hpL)]
    exact L₀.chart.conjugacy p hpL
  have hholo : CurveHolomorphicOn φ D := by
    intro V hV c z hc hz hm w hw
    let p := (c w,z w)
    have hpD : p ∈ D := hm w hw
    let L₀ := L ⟨p,hpD⟩
    have hpL : p ∈ greenDomain d L₀.P L₀.s := hLmem ⟨p,hpD⟩
    have hnh := (greenDomain_isOpen hd L₀.openP L₀.s).mem_nhds hpL
    have hcv : ContinuousAt (fun v => (c v,z v)) w :=
      (hc.continuousOn.continuousAt (hV.mem_nhds hw)).prodMk
        (hz.continuousOn.continuousAt (hV.mem_nhds hw))
    have hpre : (fun v => (c v,z v)) ⁻¹' greenDomain d L₀.P L₀.s ∈ 𝓝 w :=
      hcv.preimage_mem_nhds hnh
    obtain ⟨W,hsub,hW,hwW⟩ := _root_.mem_nhds_iff.mp (inter_mem (hV.mem_nhds hw) hpre)
    have hWsub : W ⊆ V := fun v hv => (hsub hv).1
    have hWmap : ∀ v ∈ W, (c v,z v) ∈ greenDomain d L₀.P L₀.s :=
      fun v hv => (hsub hv).2
    have hloc := L₀.chart.holo hW (hc.mono hWsub) (hz.mono hWsub) hWmap
    have he : (fun v => φ (c v,z v)) =ᶠ[𝓝 w] (fun v => L₀.φ (c v,z v)) := by
      filter_upwards [hW.mem_nhds hwW] with v hv
      exact hφagree L₀ (hWmap v hv)
    exact ((hloc.differentiableAt (hW.mem_nhds hwW)).congr_of_eventuallyEq he).differentiableWithinAt
  exact ⟨φ,χ,⟨hφcont,hχcont,hφnorm,hχm,hφχ,hχφ,hconj,hholo⟩,hφagree,hχagree⟩

end GeneralMultibrot.DynamicalBoettcherGlobal
