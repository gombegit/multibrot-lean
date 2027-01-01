module

public import GeneralMultibrot.DynamicalRays
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! A convergent noncritical power image of a continuous ray has a unique
landing root. This is an actual finite-cover argument; no assumption of
local connectivity or global logarithmic branch is used. -/

open Set Filter Topology Metric Complex
open GeneralMultibrot.PowerCovering

namespace GeneralMultibrot.RayPullbackLanding

set_option maxHeartbeats 800000

/-- A continuous complex curve approaching a finite value under the d-th
power map has a genuine finite landing point, even if the target is the
critical value. -/
theorem exists_landing_of_power_landing {d : ℕ} (hd : 0<d)
    {f : ℝ→ℂ} (hf : ContinuousOn f (Ioi 0)) {a : ℂ}
    (hlim : Tendsto (fun t=>f t^d) (𝓝[>] 0) (𝓝 a)) :
    ∃ b : ℂ,b^d=a ∧ Tendsto f (𝓝[>] 0) (𝓝 b) := by
  by_cases ha : a=0
  · subst a
    refine ⟨0,zero_pow hd.ne',?_⟩
    rw [Metric.tendsto_nhds] at hlim ⊢
    intro ε hε
    filter_upwards [hlim (ε^d) (pow_pos hε _)] with t ht
    rw [dist_zero_right,norm_pow] at ht
    rw [dist_zero_right]
    by_contra! hn
    exact (not_lt_of_ge (pow_le_pow_left₀ hε.le hn d)) ht
  · let b := a^((d:ℂ)⁻¹)
    have hb : b^d=a := Complex.cpow_nat_inv_pow _ hd.ne'
    have hb0 : b≠0 := fun he => ha (hb.symm.trans (by simp [he,hd.ne']))
    let r : ℝ→ℂ := fun t=>f t^d/a
    have hr : Tendsto r (𝓝[>] 0) (𝓝 1) := by
      have h := hlim.div_const a
      simpa [r,ha,div_self ha] using h
    have hr_near : ∀ᶠ t in 𝓝[>] 0, r t∈slitPlane :=
      hr.eventually (isOpen_slitPlane.mem_nhds (by simp))
    obtain ⟨η,hη,hηsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hr_near
    let g : ℝ→ℂ := fun t=>b*Complex.exp (Complex.log (r t)/(d:ℂ))
    have hdc : (d:ℂ)≠0 := Nat.cast_ne_zero.mpr hd.ne'
    have hglim : Tendsto g (𝓝[>] 0) (𝓝 b) := by
      have hc : ContinuousAt Complex.log (1:ℂ) := (continuousAt_clog (by simp))
      have hlog := hc.tendsto.comp hr
      have hgexp := Complex.continuous_exp.continuousAt.tendsto.comp (hlog.div_const (d:ℂ))
      simpa [g] using hgexp.const_mul b
    have hI : Ioc 0 η ⊆ Ioi 0 := fun _ h=>h.1
    have hrc : ContinuousOn r (Ioc 0 η) := ((hf.mono hI).pow d).div_const a
    have hg : ContinuousOn g (Ioc 0 η) := by
      unfold g
      exact continuousOn_const.mul (Complex.continuous_exp.continuousOn.comp
        ((hrc.clog fun t ht=>hηsub ht).div_const _) (mapsTo_univ _ _))
    have hg0 : ∀ t∈Ioc 0 η,g t≠0 := fun t _=>mul_ne_zero hb0 (Complex.exp_ne_zero _)
    have hp : ∀ t∈Ioc 0 η,f t^d=g t^d := by
      intro t ht
      have hrt := hηsub ht
      change f t^d = (b*Complex.exp (Complex.log (r t)/(d:ℂ)))^d
      rw [mul_pow,hb,← Complex.exp_nat_mul]
      have hprod : (d:ℂ)*(Complex.log (r t)/(d:ℂ))=Complex.log (r t) := by field_simp
      rw [hprod,Complex.exp_log (slitPlane_ne_zero hrt)]
      dsimp [r]
      field_simp
    let ζ := f η/g η
    have hηI : η∈Ioc 0 η := ⟨hη,le_rfl⟩
    have heq : ∀ t∈Ioc 0 η, f t=ζ*g t := by
      intro t ht
      have he := root_ratio_eqOn hd isPreconnected_Ioc (hf.mono hI) hg hp hg0 hηI t ht
      exact (div_eq_iff (hg0 t ht)).mp he
    have hzeta : ζ^d=1 := by
      unfold ζ
      rw [div_pow,hp η hηI,div_self (pow_ne_zero _ (hg0 η hηI))]
    refine ⟨ζ*b,by rw [mul_pow,hzeta,hb,one_mul],?_⟩
    apply (hglim.const_mul ζ).congr'
    filter_upwards [show ∀ᶠ t in 𝓝[>] 0,t∈Ioc 0 η from mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨η,hη,Subset.rfl⟩] with t ht
    exact (heq t ht).symm

open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal

/-- Landing pulls back under the actual degree-d dynamics. If the image
phase ray lands, the original ray lands at an actual preimage of its
landing point. The landing point is on the actual Julia boundary. -/
theorem ray_landing_pullback {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d) {u w : ℂ}
    (hu : ‖u‖=1)
    (hland : Tendsto (rayPt χ c (u^d)) (𝓝[>] 0) (𝓝 w)) :
    ∃ z : ℂ, criticalIter d c z=w ∧ z∈frontier (filledJuliaSet d c) ∧
      Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z) := by
  have hdR : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have ht : Tendsto (fun t:ℝ => (d:ℝ)*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    have h := (show Tendsto (id:ℝ→ℝ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul (d:ℝ)
    simpa using h
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos hdR ht
  have hmap : Tendsto (fun t=>criticalIter d c (rayPt χ c u t)) (𝓝[>] 0) (𝓝 w) :=
    (hland.comp ht).congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (map_ray hd C hc hu ht).symm)
  have hpow : Tendsto (fun t=>rayPt χ c u t ^ d) (𝓝[>] 0) (𝓝 (w-c)) := by
    simpa [criticalIter] using hmap.sub_const c
  obtain ⟨z,hz,hlim⟩ := exists_landing_of_power_landing (by omega : 0<d)
    (continuousOn_ray hd C hc hu) hpow
  exact ⟨z,by simp [criticalIter,hz],landing_mem_boundary hd C hc hu hlim,hlim⟩


/-- Preperiodic landing is reduced to periodic landing through arbitrarily
many genuine unicritical pullbacks. -/
theorem ray_landing_pullback_iterate {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d) {u w : ℂ}
    (hu : ‖u‖=1) (n : ℕ)
    (hland : Tendsto (rayPt χ c (u^(d^n))) (𝓝[>] 0) (𝓝 w)) :
    ∃ z : ℂ, (criticalIter d c)^[n] z=w ∧ z∈frontier (filledJuliaSet d c) ∧
      Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z) := by
  induction n generalizing u with
  | zero =>
      have h : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 w) := by simpa using hland
      exact ⟨w,rfl,landing_mem_boundary hd C hc hu h,h⟩
  | succ n ih =>
      have hu' : ‖u^d‖=1 := by simp [norm_pow,hu]
      have h' : Tendsto (rayPt χ c ((u^d)^(d^n))) (𝓝[>] 0) (𝓝 w) := by
        simpa [pow_mul,pow_succ,mul_comm] using hland
      obtain ⟨y,hy,hyJ,hyl⟩ := ih hu' h'
      obtain ⟨z,hz,hzJ,hzl⟩ := ray_landing_pullback hd C hc hu hyl
      exact ⟨z,by rw [Function.iterate_succ_apply,hz,hy],hzJ,hzl⟩

/-- At a noncritical landing value, distinct phases that lift the same
image phase land at distinct preimages. This is a local inverse theorem,
not an assumption that ray landings are globally injective. -/
theorem distinct_lifted_rays_distinct_landings {d : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d)
    {u v z z' w : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (hphase : u^d=v^d)
    (huv : u≠v) (hw : w≠c)
    (hz : criticalIter d c z=w) (hz' : criticalIter d c z'=w)
    (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z))
    (hland' : Tendsto (rayPt χ c v) (𝓝[>] 0) (𝓝 z')) :
    z≠z' := by
  intro he
  subst z'
  have hz0 : z≠0 := by
    intro he
    rw [he,criticalIter,zero_pow (by omega : d≠0),zero_add] at hz
    exact hw hz.symm
  have hdf0 : (d:ℂ)*z^(d-1)≠0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ hz0)
  have hdf : HasStrictDerivAt (criticalIter d c) ((d:ℂ)*z^(d-1)) z :=
    (hasStrictDerivAt_pow d z).add_const c
  have hleft := hdf.eventually_left_inverse hdf0
  obtain ⟨t,ht,h1,h2⟩ := ( (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t from self_mem_nhdsWithin).and
    ((hland.eventually hleft).and (hland'.eventually hleft))).exists
  have heF : criticalIter d c (rayPt χ c u t)=criticalIter d c (rayPt χ c v t) := by
    rw [map_ray hd C hc hu ht,map_ray hd C hc hv ht,hphase]
  have heray : rayPt χ c u t=rayPt χ c v t := h1.symm.trans ((congrArg _ heF).trans h2)
  have heφ := congrArg (fun q=>φ (c,q)) heray
  rw [ray_phi hd C hc hu ht,ray_phi hd C hc hv ht] at heφ
  exact huv (mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') heφ)


/-- All actual d phase lifts of a noncritical landing value land at
exactly its d distinct preimages. The exact correspondence follows from
the true local inverse theorem and the verified power-fiber count. -/
theorem exact_landing_preimages {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d) {v w : ℂ}
    (hv : ‖v‖=1) (hw : w≠c)
    (hland : Tendsto (rayPt χ c v) (𝓝[>] 0) (𝓝 w)) :
    ∃ e : {u : ℂ // u^d = v} ≃ {z : ℂ // z^d = w-c},
      ∀ u : {u : ℂ // u^d = v}, Tendsto (rayPt χ c (u:ℂ)) (𝓝[>] 0) (𝓝 (e u : ℂ)) := by
  have hd0 : 0<d := by omega
  have hnorm (u : {u : ℂ // u^d=v}) : ‖(u:ℂ)‖=1 := by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1) hd0.ne').mp
    rw [← norm_pow,u.2,hv,one_pow]
  have hroot (u : {u : ℂ // u^d=v}) :
      ∃ z : ℂ, criticalIter d c z=w ∧ z∈frontier (filledJuliaSet d c) ∧
        Tendsto (rayPt χ c (u:ℂ)) (𝓝[>] 0) (𝓝 z) := by
    exact ray_landing_pullback hd C hc (hnorm u) (by rw [u.2]; exact hland)
  choose z hz hzJ hzLand using hroot
  let F : {u : ℂ // u^d = v} → {z : ℂ // z^d=w-c} := fun u =>
    ⟨z u,eq_sub_of_add_eq (hz u)⟩
  have hi : Function.Injective F := by
    intro u u' he
    by_contra huu
    exact distinct_lifted_rays_distinct_landings hd C hc (hnorm u) (hnorm u')
      (u.2.trans u'.2.symm) (fun h=>huu (Subtype.ext h)) hw (hz u) (hz u')
      (hzLand u) (hzLand u') (congrArg Subtype.val he)
  have hv0 : v≠0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have hw0 : w-c≠0 := sub_ne_zero.mpr hw
  have : Finite {z : ℂ // z^d=w-c} := (powerFiber_finite d hd0 _ hw0).to_subtype
  have hcard : Nat.card {u : ℂ // u^d=v}=Nat.card {z : ℂ // z^d=w-c} := by
    rw [powerFiber_natCard d hd0 _ hv0,powerFiber_natCard d hd0 _ hw0]
  have hbij := (Nat.bijective_iff_injective_and_card F).2 ⟨hi,hcard⟩
  exact ⟨Equiv.ofBijective F hbij,fun u=>hzLand u⟩

end GeneralMultibrot.RayPullbackLanding
