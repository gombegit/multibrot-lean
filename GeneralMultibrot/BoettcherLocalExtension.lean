module

public import GeneralMultibrot.BoettcherNearInfinity
public import GeneralMultibrot.Parameters
public import GeneralMultibrot.FilledJulia
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas

@[expose] public section

/-! # Local analytic extension of the actual Böttcher germ.

The reciprocal chart extends at zero with derivative one. The inverse
function theorem and its analytic derivative show nonvanishing of the
actual derivative and univalence sufficiently near infinity. Local
roots are pulled back along actual finite escaping orbits; no global
monodromy or simply connectedness assertion is used here.
-/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.BoettcherLocalExtension

open GeneralMultibrot.BoettcherNearInfinity

/-- Move infinity to zero. The added value at zero is part of the definition. -/
noncomputable def reciprocalChart (f : ℂ → ℂ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else (f w⁻¹)⁻¹

@[simp] theorem reciprocalChart_zero (f : ℂ → ℂ) : reciprocalChart f 0 = 0 := by simp [reciprocalChart]

/-- Normalization f(z)/z→1 is exactly the derivative-one condition in reciprocal coordinates. -/
theorem reciprocalChart_hasDerivAt_zero {f : ℂ → ℂ}
    (hnorm : Tendsto (fun z : ℂ => f z / z) (Bornology.cobounded ℂ) (𝓝 1)) :
    HasDerivAt (reciprocalChart f) 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hr := hnorm.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ))
  have hri := (tendsto_inv₀ (show (1 : ℂ) ≠ 0 by norm_num)).comp hr
  have hlim : Tendsto (fun w : ℂ => (f w⁻¹ / w⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    rw [← inv_one (G := ℂ)]
    exact hri.congr fun w => rfl
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ) (a := (0 : ℂ))] with w hw
  have hw0 : w ≠ 0 := hw
  simp [slope, reciprocalChart, hw0, div_eq_mul_inv, smul_eq_mul]

/-- The reciprocal chart is analytic at the newly added point, by the removable singularity theorem. -/
theorem reciprocalChart_analyticAt_zero {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f {z : ℂ | R < ‖z‖})
    (hzero : ∀ z : ℂ, R < ‖z‖ → f z ≠ 0)
    (hnorm : Tendsto (fun z : ℂ => f z / z) (Bornology.cobounded ℂ) (𝓝 1)) :
    AnalyticAt ℂ (reciprocalChart f) 0 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
    (reciprocalChart_hasDerivAt_zero hnorm).continuousAt
  have hinv : Tendsto (fun w : ℂ => ‖w⁻¹‖) (𝓝[≠] 0) atTop := tendsto_norm_inv_nhdsNE_zero_atTop
  filter_upwards [hinv.eventually_gt_atTop R, self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ) (a := (0 : ℂ))]
    with w hw hw0
  have hw0' : w ≠ 0 := hw0
  have hdw := hf.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hw)
  have hinv' : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) w := (hasDerivAt_inv hw0').differentiableAt
  have hcomp : DifferentiableAt ℂ (fun t => (f t⁻¹)⁻¹) w :=
    (hdw.comp w hinv').inv (hzero w⁻¹ hw)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hw0'] with t ht
  simp [reciprocalChart, ht]

/-- Abstract normal germ: no zeros of the derivative sufficiently near infinity. -/
theorem eventually_deriv_ne_zero_of_normalized {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f {z : ℂ | R < ‖z‖})
    (hzero : ∀ z : ℂ, R < ‖z‖ → f z ≠ 0)
    (hnorm : Tendsto (fun z : ℂ => f z / z) (Bornology.cobounded ℂ) (𝓝 1)) :
    ∀ᶠ z in Bornology.cobounded ℂ, deriv f z ≠ 0 := by
  have hψ := reciprocalChart_analyticAt_zero hf hzero hnorm
  have hψ1 := (reciprocalChart_hasDerivAt_zero hnorm).deriv
  have hder : ∀ᶠ w in 𝓝 (0 : ℂ), deriv (reciprocalChart f) w ≠ 0 := by
    have ht := hψ.deriv.continuousAt.tendsto
    rw [hψ1] at ht
    exact ht.eventually (isOpen_compl_singleton.mem_nhds (show (1 : ℂ) ≠ 0 by norm_num))
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hn : Tendsto (fun z : ℂ => ‖z‖) (Bornology.cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  filter_upwards [hinv.eventually hder, hn.eventually_gt_atTop R, hn.eventually_gt_atTop (0 : ℝ)]
    with z hzψ hzR hz0
  intro hzder
  have hz' : z ≠ 0 := norm_pos_iff.mp hz0
  have hi : ∀ᶠ t in 𝓝 (z⁻¹), reciprocalChart f t = (f t⁻¹)⁻¹ := by
    filter_upwards [eventually_ne_nhds (inv_ne_zero hz')] with t ht
    simp [reciprocalChart, ht]
  have hd : HasDerivAt f 0 z := by
    rw [← hzder]
    exact (hf.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hzR)).hasDerivAt
  have hd' : HasDerivAt f 0 ((z⁻¹)⁻¹) := by simpa using hd
  have hcomp : HasDerivAt (fun t : ℂ => f t⁻¹) 0 z⁻¹ := by
    simpa [Function.comp_def] using hd'.comp z⁻¹ (hasDerivAt_inv (inv_ne_zero hz'))
  have hcomp' : HasDerivAt (fun t : ℂ => (f t⁻¹)⁻¹) 0 z⁻¹ := by
    simpa using hcomp.fun_inv (by simpa using hzero z hzR)
  exact hzψ (hcomp'.congr_of_eventuallyEq hi).deriv

/-- Near infinity the actual Böttcher coordinate has nonzero derivative. -/
theorem eventually_deriv_boettcher_ne_zero (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    ∀ᶠ z in Bornology.cobounded ℂ, deriv (boettcherPhi d c) z ≠ 0 := by
  refine eventually_deriv_ne_zero_of_normalized (R := max 2 ‖c‖)
    (differentiableOn_boettcherPhi_fixed_parameter d hd c) ?_ (tendsto_boettcherPhi_at_infty d hd c)
  intro z hz
  exact boettcherPhi_ne_zero d ⟨(le_max_left 2 ‖c‖).trans_lt hz, (le_max_right 2 ‖c‖).trans hz.le⟩

/-- Likewise for the actual exterior parameter-coordinate germ. -/
theorem eventually_deriv_parameter_boettcher_ne_zero (d : ℕ) (hd : 2 ≤ d) :
    ∀ᶠ c in Bornology.cobounded ℂ, deriv (fun c => boettcherPhi d c c) c ≠ 0 := by
  refine eventually_deriv_ne_zero_of_normalized (R := 2) (differentiableOn_parameter_boettcher d hd)
    ?_ (tendsto_parameter_boettcher_at_infty d hd)
  intro c hc
  exact boettcherPhi_ne_zero d ⟨hc, le_rfl⟩

/-- A property holding at the cobounded filter holds outside some closed disk. -/
theorem eventually_cobounded_exists_radius {p : ℂ → Prop}
    (hp : ∀ᶠ z in Bornology.cobounded ℂ, p z) : ∃ R : ℝ, ∀ z : ℂ, R < ‖z‖ → p z := by
  have hb : Bornology.IsBounded {z : ℂ | p z}ᶜ := Bornology.isBounded_compl_iff.2 hp
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  refine ⟨R, fun z hz => ?_⟩
  by_contra hn
  exact hz.not_ge (hR z hn)

/-- Inverse function theorem at reciprocal zero gives injectivity on some full exterior disk. -/
theorem exists_injOn_exterior_of_normalized {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f {z : ℂ | R < ‖z‖})
    (hzero : ∀ z : ℂ, R < ‖z‖ → f z ≠ 0)
    (hnorm : Tendsto (fun z : ℂ => f z / z) (Bornology.cobounded ℂ) (𝓝 1)) :
    ∃ T : ℝ, R ≤ T ∧ 0 < T ∧ Set.InjOn f {z : ℂ | T < ‖z‖} := by
  have ha := reciprocalChart_analyticAt_zero hf hzero hnorm
  have hDer := (reciprocalChart_hasDerivAt_zero hnorm).deriv
  have hs : HasStrictDerivAt (reciprocalChart f) 1 0 := by
    rw [← hDer]
    exact ha.hasStrictDerivAt
  let I := HasStrictDerivAt.localInverse (reciprocalChart f) 1 0 hs (show (1 : ℂ) ≠ 0 by norm_num)
  have hleft : ∀ᶠ w in 𝓝 (0 : ℂ), I (reciprocalChart f w) = w :=
    hs.eventually_left_inverse (show (1 : ℂ) ≠ 0 by norm_num)
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  obtain ⟨T, hT⟩ := eventually_cobounded_exists_radius (hinv.eventually hleft)
  refine ⟨max (max R T) 1, (le_max_left R T).trans (le_max_left _ _),
    zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro z hz w hw heq
  change max (max R T) 1 < ‖z‖ at hz
  change max (max R T) 1 < ‖w‖ at hw
  have hzT := hT z ((le_max_right R T).trans (le_max_left _ _)|>.trans_lt hz)
  have hwT := hT w ((le_max_right R T).trans (le_max_left _ _)|>.trans_lt hw)
  have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ((le_max_right _ _).trans_lt hz))
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans ((le_max_right _ _).trans_lt hw))
  have hrec : reciprocalChart f z⁻¹ = reciprocalChart f w⁻¹ := by
    simp [reciprocalChart, inv_ne_zero hz0, inv_ne_zero hw0, heq]
  apply inv_injective
  exact hzT.symm.trans ((congrArg I hrec).trans hwT)

theorem exists_injOn_boettcher_exterior (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    ∃ T : ℝ, max 2 ‖c‖ ≤ T ∧ 0 < T ∧ Set.InjOn (boettcherPhi d c) {z : ℂ | T < ‖z‖} := by
  refine exists_injOn_exterior_of_normalized
    (differentiableOn_boettcherPhi_fixed_parameter d hd c) ?_ (tendsto_boettcherPhi_at_infty d hd c)
  intro z hz
  exact boettcherPhi_ne_zero d ⟨(le_max_left 2 ‖c‖).trans_lt hz, (le_max_right 2 ‖c‖).trans hz.le⟩

/-- Any nonvanishing holomorphic function has a local holomorphic k-th root,
    with a branch explicitly determined by its value and the principal log of its ratio. -/
theorem exists_local_holomorphic_root {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) {a : ℂ} (ha : a ∈ U) (hga : g a ≠ 0)
    (m : ℕ) (hm : 0 < m) :
    ∃ V : Set ℂ, IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧ ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H V ∧ ∀ w ∈ V, H w ^ m = g w ∧ H w ≠ 0 := by
  let q : ℂ → ℂ := fun w => g w / g a
  have hq : DifferentiableOn ℂ q U := hg.div_const _
  have hqa : q a = 1 := by dsimp [q]; exact div_self hga
  have hqn : ∀ᶠ w in 𝓝 a, q w ∈ Complex.slitPlane := by
    have ht := (hq.differentiableAt (hU.mem_nhds ha)).continuousAt.tendsto
    rw [hqa] at ht
    exact ht.eventually (Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane)
  have hUm : ∀ᶠ w in 𝓝 a, w ∈ U := hU.mem_nhds ha
  obtain ⟨V, hV, hVopen, hVa⟩ := _root_.mem_nhds_iff.1
    (show {w : ℂ | w ∈ U ∧ q w ∈ Complex.slitPlane} ∈ 𝓝 a from
      hUm.and hqn)
  let H : ℂ → ℂ := fun w => Complex.exp ((Complex.log (g a) + Complex.log (q w)) / (m : ℂ))
  refine ⟨V, hVopen, hVa, fun w hw => (hV hw).1, H, ?_, ?_⟩
  · have hlog := (hq.mono (fun w hw => (hV hw).1)).clog (fun w hw => (hV hw).2)
    exact (((differentiableOn_const (Complex.log (g a))).add hlog).div_const _).cexp
  · intro w hw
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hqnz := Complex.slitPlane_ne_zero (hV hw).2
    refine ⟨?_, Complex.exp_ne_zero _⟩
    unfold H
    rw [← Complex.exp_nat_mul]
    have hcancel : (m : ℂ) * ((Complex.log (g a) + Complex.log (q w)) / (m : ℂ)) =
        Complex.log (g a) + Complex.log (q w) := by field_simp
    rw [hcancel]
    rw [Complex.exp_add, Complex.exp_log hga, Complex.exp_log hqnz]
    dsimp [q]
    field_simp

/-- A local root inherits derivative nonvanishing from its m-th power. -/
theorem derivative_ne_zero_of_local_root {g H : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hH : DifferentiableOn ℂ H V) {a : ℂ} (ha : a ∈ V) {m : ℕ}
    (hroot : ∀ w ∈ V, H w ^ m = g w) (hg' : deriv g a ≠ 0) : deriv H a ≠ 0 := by
  intro hzero
  have hd : HasDerivAt H 0 a := by rw [← hzero]; exact (hH.differentiableAt (hV.mem_nhds ha)).hasDerivAt
  have hd' : HasDerivAt (fun w => H w ^ m) 0 a := by simpa using hd.fun_pow' m
  have hmem : ∀ᶠ w in 𝓝 a, w ∈ V := hV.mem_nhds ha
  have heq : g =ᶠ[𝓝 a] (fun w => H w ^ m) := hmem.mono fun w hw => (hroot w hw).symm
  exact hg' (hd'.congr_of_eventuallyEq heq).deriv

/-- The reciprocal inverse yields preimages beyond any prescribed source radius. -/
theorem eventually_surj_exterior_of_normalized {f : ℂ → ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f {z : ℂ | R < ‖z‖})
    (hzero : ∀ z : ℂ, R < ‖z‖ → f z ≠ 0)
    (hnorm : Tendsto (fun z : ℂ => f z / z) (Bornology.cobounded ℂ) (𝓝 1)) (R₀ : ℝ) :
    ∀ᶠ y in Bornology.cobounded ℂ, ∃ z : ℂ, R₀ < ‖z‖ ∧ f z = y := by
  have ha := reciprocalChart_analyticAt_zero hf hzero hnorm
  have hDer := (reciprocalChart_hasDerivAt_zero hnorm).deriv
  have hs : HasStrictDerivAt (reciprocalChart f) 1 0 := by
    rw [← hDer]
    exact ha.hasStrictDerivAt
  let I := HasStrictDerivAt.localInverse (reciprocalChart f) 1 0 hs (show (1 : ℂ) ≠ 0 by norm_num)
  have hleft : ∀ᶠ w in 𝓝 (0 : ℂ), I (reciprocalChart f w) = w :=
    hs.eventually_left_inverse (show (1 : ℂ) ≠ 0 by norm_num)
  have hright : ∀ᶠ w in 𝓝 (0 : ℂ), reciprocalChart f (I w) = w := by
    simpa only [reciprocalChart_zero] using hs.eventually_right_inverse (show (1 : ℂ) ≠ 0 by norm_num)
  have hI0 : I 0 = 0 := by
    have h0 := mem_of_mem_nhds hleft
    change I (reciprocalChart f 0) = 0 at h0
    rwa [reciprocalChart_zero] at h0
  have hIc : ContinuousAt I 0 := by
    simpa only [reciprocalChart_zero] using (hs.to_localInverse (show (1 : ℂ) ≠ 0 by norm_num)).hasDerivAt.continuousAt
  have hinv : Tendsto (fun y : ℂ => y⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hIlim : Tendsto (fun y : ℂ => I y⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := by
    have ht := hIc.tendsto
    rw [hI0] at ht
    exact ht.comp hinv
  let B : ℝ := max R₀ 1 + 1
  have hB : 0 < B := by dsimp [B]; linarith [le_max_right R₀ 1]
  have hRB : R₀ < B := by dsimp [B]; linarith [le_max_left R₀ 1]
  have hn : Tendsto (fun y : ℂ => ‖y‖) (Bornology.cobounded ℂ) atTop := tendsto_norm_cobounded_atTop
  have hsmall : ∀ᶠ y in Bornology.cobounded ℂ, ‖I y⁻¹‖ < B⁻¹ := by
    have hball := hIlim.eventually (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hB))
    exact hball.mono fun y hy => by simpa using hy
  filter_upwards [hinv.eventually hright, hsmall, hn.eventually_gt_atTop (0 : ℝ)] with y hy hys hy0
  let u := I y⁻¹
  have hy' : y ≠ 0 := norm_pos_iff.mp hy0
  have hu : u ≠ 0 := by
    intro hu0
    change reciprocalChart f u = y⁻¹ at hy
    rw [hu0, reciprocalChart_zero] at hy
    exact inv_ne_zero hy' hy.symm
  refine ⟨u⁻¹, ?_, ?_⟩
  · rw [norm_inv]
    have hi := (inv_lt_inv₀ (inv_pos.mpr hB) (norm_pos_iff.mpr hu)).2 hys
    rw [inv_inv] at hi
    exact hRB.trans hi
  · change reciprocalChart f u = y⁻¹ at hy
    simp only [reciprocalChart, hu, ite_false] at hy
    exact inv_injective hy

/-- The actual outer Böttcher germ covers every sufficiently large target,
    by preimages outside an arbitrary prescribed disk. -/
theorem eventually_surj_boettcher_exterior (d : ℕ) (hd : 2 ≤ d) (c : ℂ) (R₀ : ℝ) :
    ∀ᶠ y in Bornology.cobounded ℂ, ∃ z : ℂ, R₀ < ‖z‖ ∧ boettcherPhi d c z = y := by
  refine eventually_surj_exterior_of_normalized (differentiableOn_boettcherPhi_fixed_parameter d hd c)
    ?_ (tendsto_boettcherPhi_at_infty d hd c) R₀
  intro z hz
  exact boettcherPhi_ne_zero d ⟨(le_max_left 2 ‖c‖).trans_lt hz, (le_max_right 2 ‖c‖).trans hz.le⟩

set_option maxHeartbeats 1000000 in
/-- The local Böttcher germ gives an actual conformal homeomorphism of a full
    high-potential superlevel onto the corresponding round exterior, with exact
    Green identity and conjugacy. No assumption on the critical orbit is needed. -/
theorem exists_high_green_boettcher_chart (d : ℕ) (hd : 2 ≤ d) (c : ℂ) :
    ∃ S : ℝ, 0 < S ∧ ∃ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = {z : ℂ | S < greenPotential d c z} ∧
      e.target = {w : ℂ | Real.exp S < ‖w‖} ∧
      (∀ z : ℂ, e z = boettcherPhi d c z) ∧ DifferentiableOn ℂ e e.source ∧
      (∀ z ∈ e.source, deriv e z ≠ 0) ∧
      (∀ z ∈ e.source, ‖e z‖ = Real.exp (greenPotential d c z)) ∧
      Set.MapsTo (criticalIter d c) e.source e.source ∧
      (∀ z ∈ e.source, e (criticalIter d c z) = (e z) ^ d) := by
  obtain ⟨Ri, hRi, hRi0, hinj⟩ := exists_injOn_boettcher_exterior d hd c
  obtain ⟨Rd, hRd⟩ := eventually_cobounded_exists_radius (eventually_deriv_boettcher_ne_zero d hd c)
  let R := max Ri (max Rd 3)
  have hR3 : 3 ≤ R := (le_max_right Rd 3).trans (le_max_right _ _)
  have hRiR : Ri ≤ R := le_max_left _ _
  have hRdR : Rd ≤ R := (le_max_left Rd 3).trans (le_max_right _ _)
  have hRmax : max 2 ‖c‖ ≤ R := hRi.trans hRiR
  obtain ⟨Ry, hRy⟩ := eventually_cobounded_exists_radius (eventually_surj_boettcher_exterior d hd c R)
  let C := Real.log (1 + ‖c‖)
  let S := max (Real.log R + C) (Real.log (max 1 Ry)) + 1
  have hC : 0 ≤ C := Real.log_nonneg (by linarith [norm_nonneg c])
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hS : 0 < S := by dsimp [S]; linarith [le_max_left (Real.log R + C) (Real.log (max 1 Ry))]
  have hSR : Real.log R + C < S := by dsimp [S]; linarith [le_max_left (Real.log R + C) (Real.log (max 1 Ry))]
  have hS_y : Real.log (max 1 Ry) < S := by dsimp [S]; linarith [le_max_right (Real.log R + C) (Real.log (max 1 Ry))]
  have hRyS : Ry < Real.exp S := by
    have h := Real.exp_lt_exp.mpr hS_y
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left 1 Ry))] at h
    exact (le_max_right 1 Ry).trans_lt h
  let U : Set ℂ := {z | S < greenPotential d c z}
  let W : Set ℂ := {w | Real.exp S < ‖w‖}
  let F : ℂ → ℂ := boettcherPhi d c
  have hU : IsOpen U := by
    have hpair : Continuous (fun z : ℂ => (c,z)) := continuous_const.prodMk continuous_id
    have hG : Continuous (fun z : ℂ => greenPotential d c z) := by
      change Continuous ((fun p : ℂ × ℂ => greenPotential d p.1 p.2) ∘ (fun z : ℂ => (c,z)))
      exact (continuous_greenPotential d hd).comp hpair
    exact isOpen_lt continuous_const hG
  have hUR : ∀ z ∈ U, R < ‖z‖ := by
    intro z hz
    change S < greenPotential d c z at hz
    have herr := greenPotential_error d hd c z
    have hlog : Real.log R < logPlus z := by
      change |logPlus z - greenPotential d c z| ≤ C at herr
      linarith [neg_abs_le (logPlus z - greenPotential d c z)]
    unfold logPlus at hlog
    have hmax := (Real.log_lt_log_iff (by linarith : 0 < R)
      (lt_of_lt_of_le one_pos (le_max_left 1 ‖z‖))).1 hlog
    rcases max_cases 1 ‖z‖ with ⟨h1, _⟩ | ⟨h2, _⟩
    · rw [h1] at hmax
      linarith
    · rwa [h2] at hmax
  have hreg : ∀ z : ℂ, R < ‖z‖ → outerRegion c z := fun z hz =>
    ⟨(le_max_left 2 ‖c‖).trans_lt (hRmax.trans_lt hz), (le_max_right 2 ‖c‖).trans (hRmax.trans hz.le)⟩
  have hmod : ∀ z : ℂ, R < ‖z‖ → ‖F z‖ = Real.exp (greenPotential d c z) := by
    intro z hz
    change ‖boettcherPhi d c z‖ = _
    rw [← log_norm_boettcherPhi_eq_greenPotential d hd (hreg z hz),
      Real.exp_log (norm_pos_iff.mpr (boettcherPhi_ne_zero d (hreg z hz)))]
  have hhol : DifferentiableOn ℂ F U := (differentiableOn_boettcherPhi_fixed_parameter d hd c).mono
    (fun z hz => hRmax.trans_lt (hUR z hz))
  have hder : ∀ z ∈ U, deriv F z ≠ 0 := fun z hz => hRd z (hRdR.trans_lt (hUR z hz))
  have hmap : Set.MapsTo F U W := by
    intro z hz
    change Real.exp S < ‖F z‖
    rw [hmod z (hUR z hz)]
    exact Real.exp_lt_exp.mpr hz
  have hinjU : Set.InjOn F U := hinj.mono fun z hz => hRiR.trans_lt (hUR z hz)
  have hsur : Set.SurjOn F U W := by
    intro w hw
    change Real.exp S < ‖w‖ at hw
    obtain ⟨z, hzR, heq⟩ := hRy w (hRyS.trans hw)
    refine ⟨z, ?_, heq⟩
    change S < greenPotential d c z
    change F z = w at heq
    rw [← heq, hmod z hzR] at hw
    exact Real.exp_lt_exp.mp hw
  have hbij : Set.BijOn F U W := ⟨hmap, hinjU, hsur⟩
  let e := hbij.toPartialEquiv F U W
  have hOp : IsOpenMap (U.domRestrict F) := by
    intro A hA
    have hA' := hU.isOpenMap_subtype_val A hA
    have eq : (U.domRestrict F) '' A = F '' ((Subtype.val : U → ℂ) '' A) := by rw [image_image]; rfl
    rw [eq]
    apply isOpen_iff_mem_nhds.2
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hz
    have hstrict := (hhol.analyticAt (hU.mem_nhds x.property)).hasStrictDerivAt
    have hm := hstrict.map_nhds_eq (hder x x.property)
    rw [← hm]
    exact image_mem_map (hA'.mem_nhds ⟨x,hx,rfl⟩)
  let H := OpenPartialHomeomorph.ofContinuousOpenRestrict e hhol.continuousOn hOp hU
  refine ⟨S,hS,H,rfl,rfl,fun _ => rfl,hhol,hder,fun z hz => hmod z (hUR z hz),?_,?_⟩
  · intro z hz
    change S < greenPotential d c (criticalIter d c z)
    rw [greenPotential_step d hd]
    have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
    change S < greenPotential d c z at hz
    nlinarith
  · intro z hz
    exact boettcherPhi_step d hd (hreg z (hUR z hz))

end GeneralMultibrot.BoettcherLocalExtension
