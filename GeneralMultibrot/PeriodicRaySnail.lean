/-
Adaptation of the degree-free snail argument in Kaarel Kurik,
mandelbrot-mlc, RayLC.lean §4 and CoverF.lean attr_intK, pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
Here all rays, Green potentials, parameter sets and derivatives are the
actual degree-d unicritical objects, and the analytic inequalities have
been checked separately (KoebeQuarter and RayHarnack).
-/
module

public import GeneralMultibrot.KoebeQuarter
public import GeneralMultibrot.RayHarnack

noncomputable section

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.RayHarnack

namespace GeneralMultibrot.PeriodicRaySnail
set_option maxHeartbeats 1000000

/-- An attracting fixed point of a positive actual return iterate lies
in the interior of the filled Julia set. This follows directly from
a contracting disk and the Green rescaling identity. -/
theorem attracting_fixed_interior {d : ℕ} (hd : 2≤d) {c x : ℂ} {m : ℕ}
    (hm : 0<m) (hx : (criticalIter d c)^[m] x = x)
    (hattr : ‖deriv (criticalIter d c)^[m] x‖ < 1) :
    x ∈ interior (filledJuliaSet d c) := by
  let F := (criticalIter d c)^[m]
  obtain ⟨k,hk,hk1⟩ := exists_between hattr
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hk.le
  have hdiff : Differentiable ℂ (criticalIter d c) := by unfold criticalIter; fun_prop
  have hder := (hdiff.iterate m x).hasDerivAt
  have hsmall := hder.isLittleO.def (sub_pos.mpr hk)
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  have hcontract : ∀ z ∈ ball x r, ‖F z-x‖ ≤ k * ‖z-x‖ := by
    intro z hz
    have h₁ := hr' z hz
    rw [hx] at h₁
    have h₂ := norm_add_le (F z - x - (z-x) • deriv F x) ((z-x) • deriv F x)
    rw [sub_add_cancel,norm_smul] at h₂
    change ‖F z - x - (z-x) • deriv F x‖ ≤
      (k-‖deriv F x‖) * ‖z-x‖ at h₁
    nlinarith
  have hmap : MapsTo F (ball x r) (ball x r) := by
    intro z hz
    rw [mem_ball_iff_norm] at hz ⊢
    exact (hcontract z (mem_ball_iff_norm.2 hz)).trans_lt
      ((mul_le_of_le_one_left (norm_nonneg _) hk1.le).trans_lt hz)
  refine mem_interior.mpr ⟨ball x r,fun z hz => ?_,isOpen_ball,mem_ball_self hr⟩
  apply (mem_filledJuliaSet_iff_green hd).mpr
  have hG0 := greenPotential_nonneg d hd c z
  by_contra! hn
  have hGpos : 0 < greenPotential d c z := lt_of_le_of_ne hG0 hn.symm
  have hGcont : Continuous (fun y : ℂ => greenPotential d c y) := by
    have hp : Continuous (fun y : ℂ => (c,y)) := continuous_const.prodMk continuous_id
    have h := (continuous_greenPotential d hd).comp hp
    exact h
  obtain ⟨B,hB⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hGcont.continuousOn
  have hb (j : ℕ) : greenPotential d c (F^[j] z) ≤ B := by
    have hmem : F^[j] z ∈ ball x r := hmap.iterate j hz
    have h := hB _ (ball_subset_closedBall hmem)
    simpa [Real.norm_of_nonneg (greenPotential_nonneg d hd c _)] using h
  have hpow : 1 < (d:ℝ)^m := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hm.ne'
  have hlim : Tendsto (fun j : ℕ => ((d:ℝ)^m)^j * greenPotential d c z) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hpow).atTop_mul_const hGpos
  have he := hlim.eventually_gt_atTop B
  obtain ⟨j,hj⟩ := he.exists
  have hb' := hb j
  have hF : F^[j] = (criticalIter d c)^[m*j] := by rw [Function.iterate_mul]
  rw [hF,greenPotential_iterate d hd,pow_mul] at hb'
  exact (not_le_of_gt hj) hb'

section Chart
variable {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    {c : ℂ} (hc : c∈multibrotSet d)
include hd C hc

/-- Logarithmic dynamical rays are injective on fixed-width disks far
to the left. The two exponential coordinates are each injective
on their actual imaginary ranges. -/
theorem logRay_injOn_ball {u : ℂ} (hu : ‖u‖=1) {s : ℝ}
    (hs : s ≤ Real.log (Real.pi/2) - Real.pi/4) :
    InjOn (logRay χ c u) (ball (s:ℂ) (Real.pi/4)) := by
  have hnorm : ∀ v ∈ ball (s:ℂ) (Real.pi/4), ‖Complex.exp v‖ < Real.pi/2 := by
    intro v hv
    have h := Complex.re_le_norm (v-(s:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re] at h
    rw [mem_ball_iff_norm] at hv
    have hre : v.re < Real.log (Real.pi/2) := by linarith
    rw [Complex.norm_exp,← Real.exp_log Real.pi_div_two_pos]
    exact Real.exp_lt_exp.mpr hre
  have hIm : ∀ v ∈ logStrip, -Real.pi < v.im ∧ v.im ≤ Real.pi := by
    intro v hv
    change |v.im| < Real.pi/2 at hv
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hv
    constructor <;> linarith [Real.pi_pos]
  have hExpIm : ∀ v ∈ ball (s:ℂ) (Real.pi/4),
      -Real.pi < (Complex.exp v).im ∧ (Complex.exp v).im ≤ Real.pi := by
    intro v hv
    have h := (Complex.abs_im_le_norm (Complex.exp v)).trans_lt (hnorm v hv)
    obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    constructor <;> linarith [Real.pi_pos]
  intro v hv w hw he
  have hvs := ball_real_subset_logStrip s hv
  have hws := ball_real_subset_logStrip s hw
  have h₁ := C.phi_chi _ (logRay_target hd hc hu hvs)
  have h₂ := C.phi_chi _ (logRay_target hd hc hu hws)
  change φ (c,logRay χ c u v) = Complex.exp (Complex.exp v)*u at h₁
  change φ (c,logRay χ c u w) = Complex.exp (Complex.exp w)*u at h₂
  rw [he] at h₁
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; exact one_pos)
  have hexp := mul_right_cancel₀ hu0 (h₁.symm.trans h₂)
  have hexp' := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hExpIm v hv).1 (hExpIm v hv).2
    (hExpIm w hw).1 (hExpIm w hw).2 hexp
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (hIm v hvs).1 (hIm v hvs).2
    (hIm w hws).1 (hIm w hws).2 hexp'

/-- Actual Koebe distance bound along the low-potential part of every
external ray. This is a true derivative estimate linear in the
distance to the filled set. -/
theorem logRay_koebe {u : ℂ} (hu : ‖u‖=1) {s : ℝ}
    (hs : s ≤ Real.log (Real.pi/2) - Real.pi/4) :
    (Real.pi/4) * ‖deriv (logRay χ c u) (s:ℂ)‖ / 4 ≤
      infDist (logRay χ c u (s:ℂ)) (filledJuliaSet d c) := by
  have hK : (filledJuliaSet d c).Nonempty :=
    ⟨0,(mem_filledJuliaSet_iff_green hd).mpr (greenPotential_zero_of_mem hd hc)⟩
  have hq := KoebeQuarter.quarter' (by positivity : 0<Real.pi/4)
    ((logRay_differentiableOn hd C hc hu).mono (ball_real_subset_logStrip s))
    (logRay_injOn_ball hd C hc hu hs)
  apply (le_infDist hK).mpr
  intro y hy
  by_contra! hn
  obtain ⟨v,hv,he⟩ := hq (mem_ball'.2 hn)
  have hg := logRay_green hd C hc hu (ball_real_subset_logStrip s hv)
  rw [he,greenPotential_zero_of_mem_filled hd hy] at hg
  have hp := exp_exp_norm_gt_one (ball_real_subset_logStrip s hv)
  rw [Complex.norm_exp,Real.one_lt_exp_iff] at hp
  linarith

/-- A periodic ray landing is repelling or has return multiplier
exactly one. This degree-general snail lemma excludes every attracting
and irrationally indifferent periodic landing. -/
theorem periodic_ray_snail {u x : ℂ} (hu : ‖u‖=1) {m : ℕ}
    (hm : 0<m) (hper : u^(d^m)=u)
    (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 x)) :
    deriv (criticalIter d c)^[m] x = 1 ∨ 1 < ‖deriv (criticalIter d c)^[m] x‖ := by
  let F := (criticalIter d c)^[m]
  set l := deriv F x
  let p := fun s : ℝ => logRay χ c u (s:ℂ)
  have hlim : Tendsto p atBot (𝓝 x) := by
    apply (hland.comp Real.tendsto_exp_atBot_nhdsGT).congr
    intro s
    exact (logRay_real u s).symm
  obtain ⟨x',hx',_,hl'⟩ := periodic_ray_lands hd C hc hu hm hper
  have hxEq := tendsto_nhds_unique hl' hland
  have hx : F x=x := by simpa [F,hxEq] using hx'
  have hxJ := landing_mem_boundary hd C hc hu hland
  have hxK : x ∈ filledJuliaSet d c := by
    have hcl := frontier_subset_closure hxJ
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at hcl
  have hxint : x ∉ interior (filledJuliaSet d c) := fun h =>
    ((isClosed_filledJuliaSet hd c).frontier_eq ▸ hxJ).2 h
  by_contra! hcon
  obtain ⟨hl1,hl2⟩ := hcon
  have hln : ‖l‖=1 := by
    refine le_antisymm hl2 (not_lt.mp fun h => hxint (attracting_fixed_interior hd hm hx h))
  have hK : (filledJuliaSet d c).Nonempty := ⟨x,hxK⟩
  set κ := ‖l-1‖ with hκ
  have hκ0 : 0<κ := norm_pos_iff.mpr (sub_ne_zero.mpr hl1)
  let L := Real.log ((d:ℝ)^m)
  have hL : 0<L := Real.log_pos (one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hm.ne')
  let A := 4/(Real.pi/4)
  have hA : 0<A := by dsimp [A]; positivity
  let B := A*L+2*A*L/κ
  have hB : 0<B := by dsimp [B]; positivity
  obtain ⟨n,hn,hn1⟩ := exists_pow_near_one hln (ε:=1/(8*B)) (by positivity)
  have hf : Differentiable ℂ (criticalIter d c) := by unfold criticalIter; fun_prop
  have hder : HasDerivAt F l x := (hf.iterate m x).hasDerivAt
  have hdn : HasDerivAt (F^[n]) (l^n) x := HasDerivAt.iterate x hder hx n
  have e1 : ∀ᶠ z in 𝓝 x, κ/2*‖z-x‖ ≤ ‖F z-z‖ := by
    filter_upwards [(hasDerivAt_iff_isLittleO.1 hder).def (half_pos hκ0)] with z hz
    rw [hx,smul_eq_mul] at hz
    have h1 : (z-x)*(l-1) = (F z-z)-(F z-x-(z-x)*l) := by ring
    have h2 := norm_sub_le (F z-z) (F z-x-(z-x)*l)
    rw [← h1,norm_mul] at h2
    linarith
  have e2 : ∀ᶠ z in 𝓝 x, ‖F^[n] z-z‖ ≤ 1/(4*B)*‖z-x‖ := by
    filter_upwards [(hasDerivAt_iff_isLittleO.1 hdn).def (by positivity : 0<1/(8*B))] with z hz
    rw [Function.iterate_fixed hx,smul_eq_mul] at hz
    have h1 : F^[n] z-z = (F^[n] z-x-(z-x)*l^n)+(z-x)*(l^n-1) := by ring
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    calc _ ≤ 1/(8*B)*‖z-x‖+‖z-x‖*(1/(8*B)) := by gcongr
      _ = _ := by field_simp; ring
  obtain ⟨S,hS⟩ := eventually_atBot.mp ((hlim.eventually (e1.and e2)).and
    (eventually_le_atBot (Real.log (Real.pi/2)-Real.pi/4)))
  let s := S-L
  have hdc : Continuous (fun t : ℝ => infDist (p t) (filledJuliaSet d c)) :=
    (continuous_infDist_pt _).comp (logRay_real_continuous hd C hc hu)
  obtain ⟨t,ht,hmax⟩ := (isCompact_Icc (a:=s) (b:=s+L)).exists_isMaxOn
    ⟨s,le_rfl,by linarith⟩ hdc.continuousOn
  let q := p t
  let D := infDist q (filledJuliaSet d c)
  have hstep : ∀ v ∈ Icc s (s+L), ‖p v-p s‖ ≤ A*D*L := by
    intro v hv
    have hpDer (b : ℝ) : HasDerivAt p (deriv (logRay χ c u) (b:ℂ)) b := by
      have hb := ball_real_subset_logStrip b (mem_ball_self (by positivity : 0<Real.pi/4))
      exact ((logRay_differentiableOn hd C hc hu).differentiableAt
        (isOpen_logStrip.mem_nhds hb)).hasDerivAt.comp_ofReal
    have hbound : ∀ b ∈ Icc s (s+L), ‖deriv p b‖ ≤ A*D := by
      intro b hb
      rw [(hpDer b).deriv]
      have h₁ := logRay_koebe hd C hc hu ((hb.2.trans (show s+L≤S by dsimp [s]; linarith)).trans
        (hS S le_rfl).2)
      have h₂ : infDist (logRay χ c u (b:ℂ)) (filledJuliaSet d c) ≤ D := hmax hb
      have hr : 0<Real.pi/4 := by positivity
      dsimp [A]
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      nlinarith
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ)
      (fun b _ => (hpDer b).differentiableAt) hbound (convex_Icc s (s+L))
      (show s∈Icc s (s+L) from ⟨le_rfl,by linarith⟩) hv
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hv.1)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hv.2]) (mul_nonneg hA.le infDist_nonneg))
  have hsx := (hS s (by dsimp [s]; linarith)).1.1
  have htS : t≤S := ht.2.trans (by dsimp [s]; linarith)
  have hqx := (hS t htS).1.2
  have hshift : F (p s) = p (s+L) := logRay_periodic_shift hd C hc hu hper s
  rw [hshift] at hsx
  have h1 : κ/2*‖p s-x‖ ≤ A*D*L :=
    hsx.trans (hstep (s+L) ⟨by linarith,le_rfl⟩)
  have h2 : ‖q-x‖ ≤ B*D := by
    have h3 := norm_add_le (q-p s) (p s-x)
    rw [sub_add_sub_cancel] at h3
    have h4 : ‖p s-x‖ ≤ 2*A*L/κ*D := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hκ0]
      nlinarith
    have h5 := hstep t ht
    change ‖q-p s‖≤A*D*L at h5
    dsimp [B]
    nlinarith
  have hGq : 0<greenPotential d c q := by
    change 0<greenPotential d c (logRay χ c u (t:ℂ))
    rw [logRay_real,ray_green hd C hc hu (Real.exp_pos _)]
    exact Real.exp_pos _
  have hD0 : 0<D := ((isClosed_filledJuliaSet hd c).notMem_iff_infDist_pos hK).mp
    (fun h => hGq.ne' (greenPotential_zero_of_mem_filled hd h))
  have h6 : ‖F^[n] q-q‖ ≤ D/4 := by
    refine hqx.trans ?_
    calc _ ≤ 1/(4*B)*(B*D) := by gcongr
      _ = D/4 := by field_simp
  have hball : ∀ z ∈ ball q D, 0<greenPotential d c z := by
    intro z hz
    refine lt_of_le_of_ne (greenPotential_nonneg d hd c z) fun h => ?_
    have hmem := (mem_filledJuliaSet_iff_green hd).mpr h.symm
    have hh := infDist_le_dist_of_mem (x:=q) hmem
    rw [mem_ball'] at hz
    exact (not_le_of_gt hz) hh
  have h8 := green_harnack hd C hc hball
    (mem_ball_iff_norm.2 (h6.trans_lt (by linarith)))
  have hF : F^[n] = (criticalIter d c)^[m*n] := by rw [Function.iterate_mul]
  rw [hF,greenPotential_iterate d hd] at h8
  rw [hF] at h6
  set e := ‖(criticalIter d c)^[m*n] q-q‖
  have h9 : (2:ℝ) ≤ (d:ℝ)^(m*n) := by
    calc _ ≤ (d:ℝ) := by exact_mod_cast hd
         _ ≤ (d:ℝ)^(m*n) := le_self_pow₀ (by exact_mod_cast (show 1≤d by omega))
             (Nat.mul_pos hm hn).ne'
  have h10 : 0<D-e := by linarith
  have h11 : (D-e)*(2*greenPotential d c q) ≤ (D-e)*((d:ℝ)^(m*n)*greenPotential d c q) := by gcongr
  have h12 := h11.trans h8
  nlinarith [mul_nonneg (sub_nonneg.mpr h6) hGq.le,mul_pos hD0 hGq]

end Chart
end GeneralMultibrot.PeriodicRaySnail
