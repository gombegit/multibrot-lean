/-
Finite analytic pullback continuation of a precritical-free normalized
external-ray profile to any prescribed lower-potential convex domain.
The branch is normalized from the genuine high Böttcher coordinate.
This is the analytic ingredient for extending a periodic phase disjoint
from the original escaping critical-value phase.
-/
module

public import GeneralMultibrot.ParameterRayClassification
public import GeneralMultibrot.FatouComponentCover

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.PowerCovering GeneralMultibrot.RayNormalFamily
open GeneralMultibrot.ParameterRayClassification
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.ExteriorCovering

namespace GeneralMultibrot.PrecriticalFreeProfiles
set_option maxHeartbeats 750000

/-- Holomorphic root branch on an open simply connected domain,
normalized at any prescribed root. -/
theorem exists_holomorphic_root_normalized {d : ℕ} (hd : 0<d)
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F U) (hF0 : ∀ w∈U,F w≠0)
    {w₀ z₀ : ℂ} (hw₀ : w₀∈U) (hz₀ : z₀^d=F w₀) :
    ∃ g : ℂ→ℂ, DifferentiableOn ℂ g U ∧ (∀ w∈U,g w^d=F w) ∧ g w₀=z₀ := by
  obtain ⟨r,hr,hpow⟩ := Complex.exists_continuousOn_pow_eq hUc hUo hF.continuousOn
    (by rintro ⟨w,hw,he⟩; exact hF0 w hw he) hd.ne'
  have hr0 : ∀ w∈U,r w≠0 := by
    intro w hw he
    have h := hpow w
    rw [he,zero_pow hd.ne'] at h
    exact hF0 w hw h.symm
  let g := fun w => (z₀/r w₀)*r w
  have hζ : (z₀/r w₀)^d=1 := by rw [div_pow,hz₀,hpow,div_self (hF0 _ hw₀)]
  have hgp : ∀ w,g w^d=F w := by intro w; rw [show g w=(z₀/r w₀)*r w from rfl,mul_pow,hζ,one_mul,hpow]
  have hgc : ContinuousOn g U := hr.const_mul _
  have hgn : ∀ w∈U,g w≠0 := by
    intro w hw h
    have e := hgp w
    rw [h,zero_pow hd.ne'] at e
    exact hF0 w hw e.symm
  have hgd : DifferentiableOn ℂ g U := by
    intro w hw
    have hder := hasDerivAt_pow d (g w)
    have hne : (d:ℂ)*g w^(d-1)≠0 := mul_ne_zero
      (by exact_mod_cast hd.ne') (pow_ne_zero _ (hgn w hw))
    exact (HasDerivAt.of_comp_left (hgc.continuousAt (hUo.mem_nhds hw)) hder
      (hF.differentiableAt (hUo.mem_nhds hw)).hasDerivAt hne
      (Eventually.of_forall hgp)).differentiableAt.differentiableWithinAt
  refine ⟨g,hgd,fun w _=>hgp w,?_⟩
  dsimp [g]
  field_simp [hr0 _ hw₀]

/-- Actual rounded Böttcher-coordinate input at forward phase n. -/
def profileCoordinate (d : ℕ) (c u : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  Complex.exp ((profileHeight d c n:ℂ)*w)*u^(d^n)

/-- High set for a scaled profile at n, relative to the genuine critical
potential rather than an artificially fixed height. -/
def profileHigh (d : ℕ) (c : ℂ) (n : ℕ) : Set ℂ :=
  {w | greenPotential d c 0 < profileHeight d c n*w.re}

theorem profileHigh_convex (d : ℕ) (c : ℂ) (n : ℕ) :
    Convex ℝ (profileHigh d c n) := by
  let L : ℂ →ₗ[ℝ] ℝ := profileHeight d c n • Complex.reLm
  change Convex ℝ (L ⁻¹' Ioi (greenPotential d c 0))
  exact (convex_Ioi _).linear_preimage L

theorem profileHigh_open (d : ℕ) (c : ℂ) (n : ℕ) :
    IsOpen (profileHigh d c n) :=
  isOpen_lt continuous_const (Complex.continuous_re.const_mul _)

section Actual
variable {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
include hd C

omit hd C in
theorem profile_target_high {c u : ℂ} (hu : ‖u‖=1) (n : ℕ) {w : ℂ}
    (hw : w∈profileHigh d c n) : (c,profileCoordinate d c u n w)∈dynamicalRound d := by
  change Real.exp (greenPotential d c 0)<‖profileCoordinate d c u n w‖
  rw [profileCoordinate,norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_exp,
    Complex.re_ofReal_mul,Real.exp_lt_exp]
  exact hw

theorem profile_holo_high {c u : ℂ} (hu : ‖u‖=1) (n : ℕ) :
    DifferentiableOn ℂ (profile d χ c u n) (profileHigh d c n) := by
  exact (inverse_differentiableOn_round hd C c).comp (by fun_prop)
    (fun w hw => profile_target_high hu n hw)

omit hd in
theorem profile_green_high {c u : ℂ} (hu : ‖u‖=1) (n : ℕ) {w : ℂ}
    (hw : w∈profileHigh d c n) :
    greenPotential d c (profile d χ c u n w)=profileHeight d c n*w.re := by
  have ht := profile_target_high hu n hw
  have h := C.phi_norm _ (C.chi_maps _ ht)
  have he := C.phi_chi _ ht
  change ‖φ (c,profile d χ c u n w)‖=Real.exp (greenPotential d c (profile d χ c u n w)) at h
  change φ (c,profile d χ c u n w)=profileCoordinate d c u n w at he
  rw [he,profileCoordinate,norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_exp,
    Complex.re_ofReal_mul,Real.exp_eq_exp] at h
  exact h.symm

omit C in
theorem profileHigh_mono_succ {c : ℂ} (n : ℕ) :
    profileHigh d c n ⊆ profileHigh d c (n+1) := by
  intro w hw
  change greenPotential d c 0<profileHeight d c n*w.re at hw
  change greenPotential d c 0<profileHeight d c (n+1)*w.re
  have hpos : 0≤profileHeight d c n*w.re := (greenPotential_nonneg d hd c 0).trans hw.le
  have he : profileHeight d c (n+1)=(d:ℝ)*profileHeight d c n := by unfold profileHeight; rw [pow_succ']; ring
  rw [he,mul_assoc]
  exact hw.trans_le (le_mul_of_one_le_left hpos (by exact_mod_cast (show 1≤d by omega)))

theorem profile_step_high {c u : ℂ} (hu : ‖u‖=1) (n : ℕ) {w : ℂ}
    (hw : w∈profileHigh d c n) :
    criticalIter d c (profile d χ c u n w)=profile d χ c u (n+1) w := by
  have ht := profile_target_high hu n hw
  have hz := C.chi_maps _ ht
  have hz' : (c,criticalIter d c (profile d χ c u n w)) ∈ dynamicalDomain d := by
    change greenPotential d c 0 < greenPotential d c (criticalIter d c (profile d χ c u n w))
    rw [greenPotential_step d hd]
    exact hz.trans_le (le_mul_of_one_le_left (greenPotential_nonneg d hd c _) (by exact_mod_cast (show 1≤d by omega)))
  have he := C.conjugacy _ hz
  have hphi := C.phi_chi _ ht
  change φ (c,criticalIter d c (profile d χ c u n w))=φ (c,profile d χ c u n w)^d at he
  change φ (c,profile d χ c u n w)=profileCoordinate d c u n w at hphi
  rw [hphi,profileCoordinate,mul_pow,← Complex.exp_nat_mul,← pow_mul,← pow_succ] at he
  have hs : (d:ℂ)*((profileHeight d c n:ℂ)*w)=(profileHeight d c (n+1):ℂ)*w := by
    unfold profileHeight
    push_cast
    rw [pow_succ']
    ring
  rw [hs] at he
  have hi := C.chi_phi _ hz'
  change χ (c,φ (c,criticalIter d c (profile d χ c u n w)))=criticalIter d c (profile d χ c u n w) at hi
  rw [he] at hi
  exact hi.symm

/-- Extension through a finite number of noncritical sheets. The
hypothesis on actual coordinate inputs is precisely avoidance of the
critical value in the relevant high portions. It can be checked
uniformly for bounded slabs at strictly preperiodic escaping phase
parameters and any eventual periodic phase. -/
theorem exists_extended_profile {c u : ℂ} (hc : c∉multibrotSet d) (hu : ‖u‖=1)
    {D : Set ℂ} (hDo : IsOpen D) (hDc : Convex ℝ D) (hD1 : (1:ℂ)∈D)
    (n k : ℕ)
    (hTop : D⊆profileHigh d c (n+k))
    (hAvoid : ∀ i : ℕ, n < i → i ≤ n+k → ∀ w∈D, profileCoordinate d c u i w≠φ (c,c)) :
    ∃ F : ℂ→ℂ, DifferentiableOn ℂ F D ∧
      (∀ w∈D,greenPotential d c (F w)=profileHeight d c n*w.re) ∧
      EqOn F (profile d χ c u n) (D∩profileHigh d c n) ∧
      ∀ w∈D,(criticalIter d c)^[k] (F w)=profile d χ c u (n+k) w := by
  induction k generalizing n with
  | zero =>
    refine ⟨profile d χ c u n,(profile_holo_high hd C hu n).mono (by simpa using hTop),
      fun w hw => profile_green_high C hu n ((by simpa using hTop : D⊆profileHigh d c n) hw),
      fun _ _=>rfl,fun w _=>by simp⟩
  | succ k ih =>
    obtain ⟨G,hG,hGgreen,hGeq,hGiter⟩ := ih (n+1) (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hTop)
      (fun i hi hi' w hw => hAvoid i (by omega) (by omega) w hw)
    have hG0 : ∀ w∈D,G w-c≠0 := by
      intro w hw he
      have he' := sub_eq_zero.mp he
      have hg := hGgreen w hw
      rw [he',show greenPotential d c c=(d:ℝ)*greenPotential d c 0 from by
        simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0] at hg
      have hwHigh : w∈profileHigh d c (n+1) := by
        change greenPotential d c 0<profileHeight d c (n+1)*w.re
        rw [← hg]
        have h := greenPotential_pos_of_not_mem hd hc
        have hdR : (2:ℝ)≤d := by exact_mod_cast hd
        nlinarith
      have hEq := hGeq ⟨hw,hwHigh⟩
      have hphi := C.phi_chi _ (profile_target_high hu (n+1) hwHigh)
      change φ (c,profile d χ c u (n+1) w)=profileCoordinate d c u (n+1) w at hphi
      rw [← hEq,he'] at hphi
      exact hAvoid (n+1) (by omega) (by omega) w hw hphi.symm
    have hDsimply : IsSimplyConnected D := by
      let : ContractibleSpace D := hDc.contractibleSpace ⟨1,hD1⟩
      exact inferInstanceAs (SimplyConnectedSpace D)
    have hHigh1 : (1:ℂ)∈profileHigh d c n := by
      change greenPotential d c 0<profileHeight d c n*(1:ℂ).re
      have h := greenPotential_pos_of_not_mem hd hc
      have hp : 1<(d:ℝ)^(n+1) := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) (by omega)
      unfold profileHeight
      rw [Complex.one_re,mul_one]
      exact lt_mul_of_one_lt_left h hp
    have hAnchor : (profile d χ c u n 1)^d=G 1-c := by
      have hg := hGeq ⟨hD1,profileHigh_mono_succ hd n hHigh1⟩
      rw [hg,← profile_step_high hd C hu n hHigh1]
      simp [criticalIter]
    obtain ⟨F,hF,hFpow,hF1⟩ := exists_holomorphic_root_normalized (by omega : 0<d) hDo hDsimply
      (hG.sub_const c) hG0 hD1 hAnchor
    have hFmap : ∀ w∈D,criticalIter d c (F w)=G w := by
      intro w hw
      rw [criticalIter,hFpow w hw,sub_add_cancel]
    have hgreen : ∀ w∈D,greenPotential d c (F w)=profileHeight d c n*w.re := by
      intro w hw
      have he := greenPotential_step d hd c (F w)
      rw [hFmap w hw,hGgreen w hw] at he
      have hs : profileHeight d c (n+1)=(d:ℝ)*profileHeight d c n := by unfold profileHeight; rw [pow_succ']; ring
      rw [hs,mul_assoc] at he
      exact (mul_left_cancel₀ (by exact_mod_cast (show d≠0 by omega)) he).symm
    refine ⟨F,hF,hgreen,?_,?_⟩
    ·
      have hComp : IsPreconnected (D∩profileHigh d c n) :=
        (hDc.inter (profileHigh_convex d c n)).isPreconnected
      have hg0 : ∀ w∈D∩profileHigh d c n,profile d χ c u n w≠0 := by
        intro w hw h
        have hg := profile_green_high C hu n hw.2
        rw [h] at hg
        exact not_lt_of_ge hg.ge hw.2
      have hpow : ∀ w∈D∩profileHigh d c n,F w^d=(profile d χ c u n w)^d := by
        intro w hw
        have hg := hGeq ⟨hw.1,profileHigh_mono_succ hd n hw.2⟩
        rw [hFpow w hw.1,hg,← profile_step_high hd C hu n hw.2]
        simp [criticalIter]
      exact eq_of_npow_eq (by omega : 0<d) hComp (hF.continuousOn.mono inter_subset_left)
        ((profile_holo_high hd C hu n).continuousOn.mono inter_subset_right) hpow hg0
        ⟨hD1,hHigh1⟩ hF1

    · intro w hw
      rw [Function.iterate_succ_apply,hFmap w hw]
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hGiter w hw


/-- A holomorphic extension with the actual Green identity and
normalization on the genuine high-coordinate overlap. -/
structure ProfileExtension (d : ℕ) (χ : ℂ × ℂ → ℂ) (c u : ℂ) (n : ℕ)
    (D : Set ℂ) (F : ℂ→ℂ) : Prop where
  openD : IsOpen D
  convexD : Convex ℝ D
  oneD : (1:ℂ)∈D
  holo : DifferentiableOn ℂ F D
  inj : InjOn F D
  green : ∀ w∈D,greenPotential d c (F w)=profileHeight d c n*w.re
  agree : EqOn F (profile d χ c u n) (D∩profileHigh d c n)

/-- For each bounded convex domain a positive distance from the
imaginary axis, nearby escaping parameters on a phase whose future
periodic orbit avoids the original phase admit actual analytic
precritical-free extensions. The avoidance of the critical value
is verified uniformly rather than imposed as a separate hypothesis. -/
theorem eventually_extension_on_bounded_domain {c₀ u : ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    {n : ℕ} (hphase : ∀ i≥n,u^(d^i)≠u)
    {D : Set ℂ} (hDo : IsOpen D) (hDc : Convex ℝ D) (hD1 : (1:ℂ)∈D)
    (hDb : Bornology.IsBounded D) {δ : ℝ} (hδ : 0<δ)
    (hDδ : ∀ w∈D, δ≤w.re) :
    ∀ᶠ c in 𝓝[phaseParameters d φ u] c₀, ∃ F : ℂ→ℂ, ProfileExtension d χ c u n D F := by
  let A := phaseParameters d φ u
  have hGc : Continuous (fun c : ℂ => greenPotential d c 0) := by
    have hp : Continuous (fun c : ℂ => (c,(0:ℂ))) := continuous_id.prodMk continuous_const
    have h := (continuous_greenPotential d hd).comp hp
    exact h
  have hG0 : greenPotential d c₀ 0=0 := greenPotential_zero_of_mem hd hc₀
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (δ⁻¹) (by exact_mod_cast (show 1<d by omega) : (1:ℝ)<d)
  have hk' : 1<(d:ℝ)^(n+k+1)*δ := by
    have h₁ : 1<(d:ℝ)^k*δ := by
      exact (div_lt_iff₀ hδ).mp (by simpa [one_div] using hk : 1/δ < (d:ℝ)^k)
    exact h₁.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast (show 1≤d by omega)) (by omega)) hδ.le)
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hDb
  let B := max 1 R
  have hB : 0<B := zero_lt_one.trans_le (le_max_left _ _)
  have hDB : ∀ w∈D,‖w‖≤B := fun w hw => (hR w hw).trans (le_max_right _ _)
  have hsep (i : ℕ) (hi : n < i) (hi' : i ≤ n+k) :
      ∀ᶠ c in 𝓝[A] c₀,∀ w∈D,profileCoordinate d c u i w≠φ (c,c) := by
    let ε := ‖u^(d^i)-u‖/3
    have hε : 0<ε := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hphase i hi.le))) (by norm_num)
    have hCcont : Continuous (fun p : ℂ × ℂ => profileCoordinate d p.1 u i p.2) := by
      have hH : Continuous (fun c => profileHeight d c i) := continuous_const.mul hGc
      unfold profileCoordinate
      fun_prop
    have hB' : ∀ᶠ c in 𝓝 c₀,∀ w∈closedBall (0:ℂ) B,
        ‖profileCoordinate d c u i w-u^(d^i)‖<ε := by
      apply (isCompact_closedBall (0:ℂ) B).eventually_forall_of_forall_eventually
      intro w _
      have hh : ContinuousAt (fun p : ℂ × ℂ => ‖profileCoordinate d p.1 u i p.2-u^(d^i)‖) (c₀,w) :=
        ((hCcont.sub continuous_const).norm).continuousAt
      have he : ‖profileCoordinate d c₀ u i w-u^(d^i)‖<ε := by
        simp [profileCoordinate,profileHeight,hG0,hε]
      exact hh.eventually (Iio_mem_nhds he)
    have hPhiCont : Continuous (fun c => (Real.exp ((d:ℝ)*greenPotential d c 0):ℂ)*u) := by
      have h := Real.continuous_exp.comp (hGc.const_mul (d:ℝ))
      fun_prop
    have hPhi' : ∀ᶠ c in 𝓝 c₀,‖(Real.exp ((d:ℝ)*greenPotential d c 0):ℂ)*u-u‖<ε := by
      have h : ContinuousAt (fun c => ‖(Real.exp ((d:ℝ)*greenPotential d c 0):ℂ)*u-u‖) c₀ :=
        (hPhiCont.sub continuous_const).norm.continuousAt
      have he : ‖(Real.exp ((d:ℝ)*greenPotential d c₀ 0):ℂ)*u-u‖<ε := by simp [hG0,hε]
      exact h.eventually (Iio_mem_nhds he)
    filter_upwards [hB'.filter_mono nhdsWithin_le_nhds,hPhi'.filter_mono nhdsWithin_le_nhds,
      show ∀ᶠ c in 𝓝[A] c₀,c∈A from self_mem_nhdsWithin] with c hc hphi hA w hw he
    have hc' := hc w (mem_closedBall_zero_iff.mpr (hDB w hw))
    rw [he,hA.2] at hc'
    have hh := norm_add_le (u^(d^i)-(Real.exp ((d:ℝ)*greenPotential d c 0):ℂ)*u)
      ((Real.exp ((d:ℝ)*greenPotential d c 0):ℂ)*u-u)
    rw [sub_add_sub_cancel,norm_sub_rev (u^(d^i)) ((Real.exp ((d:ℝ)*greenPotential d c 0):ℂ)*u)] at hh
    dsimp [ε] at hc' hphi hε
    linarith
  have hAll : ∀ᶠ c in 𝓝[A] c₀,∀ i∈Finset.Ioc n (n+k),∀ w∈D,
      profileCoordinate d c u i w≠φ (c,c) :=
    (Filter.eventually_all_finset _).mpr fun i hi =>
      hsep i (Finset.mem_Ioc.mp hi).1 (Finset.mem_Ioc.mp hi).2
  have hHeight : Tendsto (fun c => profileHeight d c (n+k)) (𝓝 c₀) (𝓝 0) := by
    have h : Tendsto (fun c => greenPotential d c 0) (𝓝 c₀) (𝓝 0) :=
      hG0 ▸ hGc.tendsto c₀
    simpa [profileHeight] using h.const_mul ((d:ℝ)^(n+k+1))
  filter_upwards [hAll,show ∀ᶠ c in 𝓝[A] c₀,c∈A from self_mem_nhdsWithin,
    (hHeight.eventually_lt_const (show 0<Real.pi/B by positivity)).filter_mono nhdsWithin_le_nhds] with c hc hca hsmall
  have hGpos := greenPotential_pos_of_not_mem hd hca.1
  have hTop : D⊆profileHigh d c (n+k) := by
    intro w hw
    change greenPotential d c 0 < profileHeight d c (n+k)*w.re
    unfold profileHeight
    have h := hk'.trans_le (mul_le_mul_of_nonneg_left (hDδ w hw) (by positivity : 0≤(d:ℝ)^(n+k+1)))
    nlinarith [mul_lt_mul_of_pos_right h hGpos]
  obtain ⟨F,hF,hgreen,hagree,hiter⟩ := exists_extended_profile hd C hca.1 hu hDo hDc hD1 n k hTop
    (fun i hi hi' w hw=>hc i (Finset.mem_Ioc.mpr ⟨hi,hi'⟩) w hw)
  refine ⟨F,hDo,hDc,hD1,hF,?_,hgreen,hagree⟩
  intro x hx y hy he
  have hpx := hiter x hx
  have hpy := hiter y hy
  rw [he] at hpx
  have hEq := hpx.symm.trans hpy
  have ht₁ := C.phi_chi _ (profile_target_high hu (n+k) (hTop hx))
  have ht₂ := C.phi_chi _ (profile_target_high hu (n+k) (hTop hy))
  change φ (c,profile d χ c u (n+k) x)=profileCoordinate d c u (n+k) x at ht₁
  change φ (c,profile d χ c u (n+k) y)=profileCoordinate d c u (n+k) y at ht₂
  rw [hEq] at ht₁
  have hu0 : u^(d^(n+k))≠0 := pow_ne_zero _ (norm_pos_iff.mp (by rw [hu]; exact one_pos))
  have hexp := mul_right_cancel₀ hu0 (ht₁.symm.trans ht₂)
  have hHpos : 0<profileHeight d c (n+k) := by unfold profileHeight; positivity
  have hIm (w : ℂ) (hw : w∈D) :
      -Real.pi<((profileHeight d c (n+k):ℂ)*w).im ∧ ((profileHeight d c (n+k):ℂ)*w).im≤Real.pi := by
    have h := (Complex.abs_im_le_norm w).trans (hDB w hw)
    have hm : profileHeight d c (n+k)*|w.im| < Real.pi :=
      (mul_le_mul_of_nonneg_left h hHpos.le).trans_lt ((lt_div_iff₀ hB).mp hsmall)
    rw [Complex.im_ofReal_mul]
    have h' : |profileHeight d c (n+k)*w.im|<Real.pi := by rw [abs_mul,abs_of_nonneg hHpos.le]; exact hm
    exact ⟨(abs_lt.mp h').1,(abs_lt.mp h').2.le⟩
  have he' := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hIm x hx).1 (hIm x hx).2
    (hIm y hy).1 (hIm y hy).2 hexp
  exact mul_left_cancel₀ (by exact_mod_cast hHpos.ne') he'


omit C in
/-- Two extensions normalized in the true high Böttcher coordinate
agree on their convex overlap, by the identity theorem at w=1. -/
theorem extension_compatibility {c u : ℂ} (hc : c∉multibrotSet d) {n : ℕ}
    {D E : Set ℂ} {F G : ℂ→ℂ}
    (hF : ProfileExtension d χ c u n D F) (hG : ProfileExtension d χ c u n E G) :
    EqOn F G (D∩E) := by
  have hHigh1 : (1:ℂ)∈profileHigh d c n := by
    change greenPotential d c 0<profileHeight d c n*(1:ℂ).re
    have h := greenPotential_pos_of_not_mem hd hc
    have hp : 1<(d:ℝ)^(n+1) := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) (by omega)
    unfold profileHeight
    rw [Complex.one_re,mul_one]
    exact lt_mul_of_one_lt_left h hp
  have hevent : F =ᶠ[𝓝 (1:ℂ)] G := by
    filter_upwards [hF.openD.mem_nhds hF.oneD,hG.openD.mem_nhds hG.oneD,
      (profileHigh_open d c n).mem_nhds hHigh1] with w hw hw' hHigh
    exact (hF.agree ⟨hw,hHigh⟩).trans (hG.agree ⟨hw',hHigh⟩).symm
  have hOpen : IsOpen (D∩E) := hF.openD.inter hG.openD
  exact ((hF.holo.mono inter_subset_left).analyticOnNhd hOpen).eqOn_of_preconnected_of_eventuallyEq
    ((hG.holo.mono inter_subset_right).analyticOnNhd hOpen)
    (hF.convexD.inter hG.convexD).isPreconnected ⟨hF.oneD,hG.oneD⟩ hevent

/-- Choose a compatible extension wherever one exists. This is a
patch of the actual normalized branches, not a new assumed chart. -/
noncomputable def extendedProfile (d : ℕ) (χ : ℂ × ℂ → ℂ) (c u : ℂ) (n : ℕ) (w : ℂ) : ℂ := by
  classical
  exact if h : ∃ F : ℂ→ℂ,∃ D : Set ℂ,ProfileExtension d χ c u n D F ∧ w∈D
    then (Classical.choose h) w else 0

omit C in
theorem extendedProfile_eqOn {c u : ℂ} (hc : c∉multibrotSet d) {n : ℕ}
    {D : Set ℂ} {F : ℂ→ℂ} (hF : ProfileExtension d χ c u n D F) :
    EqOn (extendedProfile d χ c u n) F D := by
  intro w hw
  unfold extendedProfile
  rw [dite_eq_left ⟨F,D,hF,hw⟩]
  obtain ⟨E,hE,hwE⟩ := Classical.choose_spec
    (show ∃ F : ℂ→ℂ,∃ D : Set ℂ,ProfileExtension d χ c u n D F ∧ w∈D from ⟨F,D,hF,hw⟩)
  exact extension_compatibility hd hc hE hF ⟨hwE,hw⟩

/-- Full positive real half-plane, on which the periodic phase avoiding
the original escaping critical phase admits a holomorphic limit. -/
def positiveProfileDomain : Set ℂ := {w | 0<w.re}

omit hd C in
theorem positiveProfileDomain_open : IsOpen positiveProfileDomain :=
  isOpen_lt continuous_const Complex.continuous_re

omit hd C in
theorem positiveProfileDomain_convex : Convex ℝ positiveProfileDomain :=
  (convex_Ioi (0:ℝ)).linear_preimage Complex.reLm

omit hd C in
theorem positiveProfileDomain_contains : profileDomain⊆positiveProfileDomain := by
  intro w hw
  change (1:ℝ)/2<w.re at hw
  change 0<w.re
  linarith

/-- For a phase avoiding the original escaping phase under all its
forward iterates, its rescaled profile limit extends analytically from
Re w>1/2 to Re w>0. This is the extra full-half-plane continuation
available specifically for a strictly preperiodic original phase. -/
theorem limit_profile_extends_positive {c₀ u : ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    {𝒰 : Ultrafilter ℂ} (h𝒰 : (𝒰 : Filter ℂ)≤𝓝[phaseParameters d φ u] c₀)
    {n : ℕ} (hphase : ∀ i≥n,u^(d^i)≠u)
    {g : ℂ→ℂ}
    (hgl : TendstoLocallyUniformlyOn (fun c => profile d χ c u n) g 𝒰 profileDomain) :
    ∃ G : ℂ→ℂ, DifferentiableOn ℂ G positiveProfileDomain ∧
      MapsTo G positiveProfileDomain (filledJuliaSet d c₀) ∧
      EqOn G g profileDomain := by
  let A := phaseParameters d φ u
  have hca : ∀ᶠ c : ℂ in (𝒰 : Filter ℂ),c∈A :=
    (show ∀ᶠ c in 𝓝[A] c₀,c∈A from self_mem_nhdsWithin).filter_mono h𝒰
  have hpar : Tendsto (id:ℂ→ℂ) 𝒰 (𝓝 c₀) := h𝒰.trans nhdsWithin_le_nhds
  have hGc : Continuous (fun c : ℂ => greenPotential d c 0) := by
    have hp : Continuous (fun c : ℂ => (c,(0:ℂ))) := continuous_id.prodMk continuous_const
    have h := (continuous_greenPotential d hd).comp hp
    exact h
  have hGlim : Tendsto (fun c : ℂ => greenPotential d c 0) 𝒰 (𝓝 0) := by
    rw [← greenPotential_zero_of_mem hd hc₀]
    exact (hGc.tendsto c₀).comp hpar
  have hHeight : Tendsto (fun c => profileHeight d c n) (𝒰 : Filter ℂ) (𝓝 0) := by
    simpa [profileHeight] using hGlim.const_mul ((d:ℝ)^(n+1))
  have hNorm : ∀ᶠ c : ℂ in (𝒰 : Filter ℂ),‖c‖≤‖c₀‖+1 :=
    (hpar.norm.eventually_lt_const (show ‖c₀‖<‖c₀‖+1 by linarith)).mono fun c hc=>hc.le
  have hGsmall : ∀ᶠ c : ℂ in (𝒰 : Filter ℂ),greenPotential d c 0≤1 :=
    (hGlim.eventually_lt_const (by norm_num : (0:ℝ)<1)).mono fun c hc => hc.le
  have hlocal : ∀ x∈positiveProfileDomain,∃ (D:Set ℂ),x∈D ∧ IsOpen D ∧
      Bornology.IsBounded D ∧ (∀ᶠ c : ℂ in (𝒰 : Filter ℂ),∃ F,ProfileExtension d χ c u n D F) := by
    intro x hx
    change 0<x.re at hx
    let δ := min ((1:ℝ)/2) (x.re/2)
    have hδ : 0<δ := lt_min (by norm_num) (half_pos hx)
    let R := ‖x‖+2
    let D := {w : ℂ | δ<w.re}∩ball (0:ℂ) R
    have hD1 : (1:ℂ)∈D := by
      constructor
      · change δ<(1:ℂ).re
        rw [Complex.one_re]
        exact (min_le_left _ _).trans_lt (by norm_num)
      · rw [mem_ball_zero_iff,norm_one]; dsimp [R]; linarith [norm_nonneg x]
    have hxD : x∈D := by
      refine ⟨(min_le_right _ _).trans_lt (half_lt_self hx),?_⟩
      rw [mem_ball_zero_iff]; dsimp [R]; linarith
    have hDo : IsOpen D := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
    have hDc : Convex ℝ D := ((convex_Ioi δ).linear_preimage Complex.reLm).inter (convex_ball _ _)
    have hDb : Bornology.IsBounded D := Metric.isBounded_ball.subset inter_subset_right
    have hDδ : ∀ w∈D,δ≤w.re := fun w hw=>hw.1.le
    exact ⟨D,hxD,hDo,hDb,(eventually_extension_on_bounded_domain hd C hc₀ hu hphase hDo hDc hD1 hDb hδ hDδ).filter_mono h𝒰⟩
  obtain ⟨G,hG,hGlimExt⟩ := montel (𝒰:=𝒰) positiveProfileDomain_open
      (F:=fun c => extendedProfile d χ c u n) (fun x hx=>by
    obtain ⟨D,hxD,hDo,hDb,hExt⟩ := hlocal x hx
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hDo x hxD
    obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp hDb
    let M := Real.exp ((d:ℝ)^(n+1)*B+Real.log (1+(‖c₀‖+1)))
    refine ⟨r,hr,M,?_⟩
    filter_upwards [hExt,hca,hNorm,hGsmall] with c he hca hn hg
    obtain ⟨F,hF⟩ := he
    have hEq := extendedProfile_eqOn hd hca.1 hF
    refine ⟨(hF.holo.congr hEq).mono hsub,fun w hw=>?_⟩
    have hwD := hsub hw
    rw [hEq hwD]
    have hbound : greenPotential d c (F w)≤(d:ℝ)^(n+1)*B := by
      rw [hF.green w hwD,profileHeight,mul_assoc]
      have hpos : 0≤w.re := by
        have hGreen := greenPotential_nonneg d hd c (F w)
        rw [hF.green w hwD] at hGreen
        have hH : 0<profileHeight d c n := by
          have hG := greenPotential_pos_of_not_mem hd hca.1
          unfold profileHeight; positivity
        exact nonneg_of_mul_nonneg_right hGreen hH
      have h := (mul_le_of_le_one_left hpos hg).trans ((Complex.re_le_norm w).trans (hB w hwD))
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have hball := greenSet_subset_closedBall hd c (I:=Iic ((d:ℝ)^(n+1)*B))
      (t:=(d:ℝ)^(n+1)*B) (fun _ hy=>hy) hbound
    refine (mem_closedBall_zero_iff.mp hball).trans ?_
    dsimp [M]
    apply Real.exp_le_exp.mpr
    apply add_le_add_right
    exact Real.log_le_log (by positivity) (by linarith))
  have hGpt {w : ℂ} (hw : w∈positiveProfileDomain) :
      Tendsto (fun c => extendedProfile d χ c u n w) 𝒰 (𝓝 (G w)) := hGlimExt.tendsto_at hw
  have hgreen (w : ℂ) (hw : w∈positiveProfileDomain) :
      (fun c => greenPotential d c (extendedProfile d χ c u n w)) =ᶠ[(𝒰 : Filter ℂ)]
        fun c => profileHeight d c n*w.re := by
    obtain ⟨D,hwD,hDo,hDb,hExt⟩ := hlocal w hw
    filter_upwards [hExt,hca] with c ⟨F,hF⟩ hca
    rw [extendedProfile_eqOn hd hca.1 hF hwD,hF.green w hwD]
  refine ⟨G,hG,?_,?_⟩
  · intro w hw
    have h := ((continuous_greenPotential d hd).tendsto (c₀,G w)).comp (hpar.prodMk_nhds (hGpt hw))
    have hz : Tendsto (fun c => profileHeight d c n*w.re) 𝒰 (𝓝 0) := by simpa using hHeight.mul_const w.re
    exact (mem_filledJuliaSet_iff_green hd).mpr (tendsto_nhds_unique h (hz.congr' (hgreen w hw).symm))
  · intro w hw
    obtain ⟨D,hwD,hDo,hDb,hExt⟩ := hlocal w (positiveProfileDomain_contains hw)
    have he : (fun c => extendedProfile d χ c u n w) =ᶠ[(𝒰 : Filter ℂ)]
        fun c => profile d χ c u n w := by
      filter_upwards [hExt,hca] with c ⟨F,hF⟩ hca
      have hH : w∈profileHigh d c n := by
        have ht := profile_target hd hca.1 hu n hw
        change Real.exp (greenPotential d c 0)<‖Complex.exp ((profileHeight d c n:ℂ)*w)*u^(d^n)‖ at ht
        rw [norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_exp,Complex.re_ofReal_mul,Real.exp_lt_exp] at ht
        exact ht
      rw [extendedProfile_eqOn hd hca.1 hF hwD,hF.agree ⟨hwD,hH⟩]
    exact tendsto_nhds_unique (hGpt (positiveProfileDomain_contains hw)) ((hgl.tendsto_at hw).congr' he.symm)


/-- Strictly preperiodic phase at a parabolic accumulation would yield
a true invariant conformal positive-half-plane profile in the Fatou
interior. This is the exact analytic crosscut input, with no periodicity
asserted for the original phase itself. -/
theorem preperiodic_parabolic_invariant_profile {c₀ u z : ℂ}
    (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1) (hcl : c₀∈closure (phaseParameters d φ u))
    {N : ℕ} (hN : 0<N) (hfix : orbitPoint d c₀ z N=z) (hpara : cycleMultiplier d c₀ z N=1)
    {n q : ℕ} (hn : 0<n) (hq : 0<q) (hphase : ∀ i : ℕ, 0 < i → u^(d^i)≠u)
    (hper : u^(d^(n+q))=u^(d^n)) :
    ∃ G : ℂ→ℂ,
      DifferentiableOn ℂ G positiveProfileDomain ∧ InjOn G positiveProfileDomain ∧
      MapsTo G positiveProfileDomain (interior (filledJuliaSet d c₀)) ∧
      G 1=(criticalIter d c₀)^[n] c₀ ∧
      ∀ w∈positiveProfileDomain,(criticalIter d c₀)^[q] (G w)=G ((d:ℂ)^q*w) := by
  obtain ⟨𝒰,g,h𝒰,hgd,hgl,hK,hcenter,hstep,hscale⟩ := exists_limit_profiles hd C hc₀ hu hcl
  have hno : ¬ ∃ x,∀ w∈profileDomain,g n w=x := by
    rintro ⟨x,hx⟩
    have hs := hscale n q hper 1 one_mem_profileDomain
    rw [hx _ (powScale_mem_profileDomain hd one_mem_profileDomain),← hx 1 one_mem_profileDomain,
      hcenter,hcenter] at hs
    exact (PostcriticalIntegral.parabolic_critical_orbit_no_repetition hd hN hfix hpara
      (show n<n+q by omega)) hs.symm
  have hginj := nonconstant_limit_injOn hd C hc₀ hu h𝒰 (hgd n) (hgl n) hno
  obtain ⟨G,hG,hGK,hGeq⟩ := limit_profile_extends_positive hd C hc₀ hu h𝒰
    (fun i hi=>hphase i (by omega)) (hgl n)
  let F := (criticalIter d c₀)^[q]
  let D := (d:ℂ)^q
  have hDpos : 0<(d:ℝ)^q := by positivity
  have hDgt : 1<(d:ℝ)^q := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hq.ne'
  have hscaleDom : ∀ w∈positiveProfileDomain,D*w∈positiveProfileDomain := by
    intro w hw
    change 0<((d:ℂ)^q*w).re
    rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.re_ofReal_mul]
    exact mul_pos hDpos hw
  have hiter (k : ℕ) : ∀ w∈profileDomain, (criticalIter d c₀)^[k] (g n w)=g (n+k) w := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro w hw
      rw [Function.iterate_succ_apply',ih w hw,Nat.add_succ,hstep (n+k) w hw]
  have hHigh : ∀ w∈profileDomain,F (G w)=G (D*w) := by
    intro w hw
    rw [hGeq hw,hGeq (powScale_mem_profileDomain hd hw)]
    exact (hiter q w hw).trans (hscale n q hper w hw)
  have hdif : Differentiable ℂ (criticalIter d c₀) := by unfold criticalIter; fun_prop
  have hFdiff : DifferentiableOn ℂ (fun w=>F (G w)) positiveProfileDomain :=
    (hdif.iterate q).comp_differentiableOn hG
  have hDdiff : DifferentiableOn ℂ (fun w=>G (D*w)) positiveProfileDomain :=
    hG.comp (by fun_prop) hscaleDom
  have hevent : (fun w=>F (G w)) =ᶠ[𝓝 (1:ℂ)] (fun w=>G (D*w)) :=
    (show ∀ᶠ w in 𝓝 (1:ℂ),w∈profileDomain from isOpen_profileDomain.mem_nhds one_mem_profileDomain).mono hHigh
  have hconj : ∀ w∈positiveProfileDomain,F (G w)=G (D*w) :=
    (hFdiff.analyticOnNhd positiveProfileDomain_open).eqOn_of_preconnected_of_eventuallyEq
      (hDdiff.analyticOnNhd positiveProfileDomain_open) positiveProfileDomain_convex.isPreconnected
      (positiveProfileDomain_contains one_mem_profileDomain) hevent
  have hscaleDom' (k : ℕ) : ∀ w∈positiveProfileDomain,D^k*w∈positiveProfileDomain := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro w hw
      rw [pow_succ',mul_assoc]
      exact hscaleDom _ (ih w hw)
  have hconj' (k : ℕ) : ∀ w∈positiveProfileDomain,F^[k] (G w)=G (D^k*w) := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro w hw
      rw [Function.iterate_succ_apply',ih w hw,hconj _ (hscaleDom' k w hw),pow_succ',mul_assoc]
  have hinj : InjOn G positiveProfileDomain := by
    intro x hx y hy he
    let r := min x.re y.re
    have hr : 0<r := lt_min hx hy
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1:ℝ)/2/r) hDgt
    have hk' : (1:ℝ)/2 < ((d:ℝ)^q)^k*r := (div_lt_iff₀ hr).mp hk
    have hX : D^k*x∈profileDomain := by
      change (1:ℝ)/2<((((d:ℂ)^q)^k)*x).re
      rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.re_ofReal_mul]
      exact hk'.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
    have hY : D^k*y∈profileDomain := by
      change (1:ℝ)/2<((((d:ℂ)^q)^k)*y).re
      rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.re_ofReal_mul]
      exact hk'.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    have h := congrArg (F^[k]) he
    rw [hconj' k x hx,hconj' k y hy,hGeq hX,hGeq hY] at h
    have heq := hginj hX hY h
    have hD0 : D≠0 := pow_ne_zero _ (by exact_mod_cast (show d≠0 by omega))
    exact mul_left_cancel₀ (pow_ne_zero _ hD0) heq
  refine ⟨G,hG,hinj,?_,(hGeq one_mem_profileDomain).trans (hcenter n),hconj⟩
  intro w hw
  rcases (hG.analyticOnNhd positiveProfileDomain_open).is_constant_or_isOpen
    positiveProfileDomain_convex.isPreconnected with ⟨a,ha⟩ | hopen
  · have hz : (2:ℂ)∈positiveProfileDomain := by change 0<(2:ℂ).re; norm_num
    have ho : (1:ℂ)∈positiveProfileDomain := positiveProfileDomain_contains one_mem_profileDomain
    have he := hinj ho hz ((ha _ ho).trans (ha _ hz).symm)
    norm_num at he
  · exact mem_interior.mpr ⟨G '' positiveProfileDomain,
      by rintro _ ⟨v,hv,rfl⟩; exact hGK hv,
      hopen _ subset_rfl positiveProfileDomain_open,⟨w,hw,rfl⟩⟩

end Actual
end GeneralMultibrot.PrecriticalFreeProfiles
