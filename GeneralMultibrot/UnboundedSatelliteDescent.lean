/-
Private GeneralMultibrot research development.
Analytic descent of the actual child multiplier through the ramified
satellite parameter graph. Descent is proved by local inverse branches
and removable singularities, not assumed from the graph notation.
-/
module

public import GeneralMultibrot.UnboundedSatelliteBifurcation
public import Mathlib.Analysis.Complex.RemovableSingularity

@[expose] public section

noncomputable section

open Filter Topology Set Function Metric Complex
open scoped ContDiff

namespace GeneralMultibrot.UnboundedSatelliteDescent

def powerRoot (k : ℕ) (hk : 0<k) (t : ℂ) : ℂ := Classical.choose (IsAlgClosed.exists_pow_nat_eq t hk)

theorem powerRoot_pow (k : ℕ) (hk : 0<k) (t : ℂ) : (powerRoot k hk t)^k=t :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq t hk)

theorem powerRoot_zero (k : ℕ) (hk : 0<k) : powerRoot k hk 0=0 := by
  exact (pow_eq_zero_iff hk.ne').1 (powerRoot_pow k hk 0)

theorem powerRoot_norm_lt {k : ℕ} (hk : 0<k) {t : ℂ} {r : ℝ} (hr : 0<r) (ht : ‖t‖<r^k) :
    ‖powerRoot k hk t‖<r := by
  by_contra h
  have hh := pow_le_pow_left₀ hr.le (le_of_not_gt h) k
  rw [← norm_pow,powerRoot_pow] at hh
  exact (not_le_of_gt ht) hh

theorem powerRoot_continuousAt_zero (k : ℕ) (hk : 0<k) : ContinuousAt (powerRoot k hk) 0 := by
  apply Metric.continuousAt_iff.2
  intro ε hε
  refine ⟨ε^k,pow_pos hε _,?_⟩
  intro t ht
  rw [powerRoot_zero,dist_zero_right]
  exact powerRoot_norm_lt hk hε (by rwa [dist_zero_right] at ht)

/-- Analytic descent for an actual invariant function on the fibers of
the power map. At each nonzero parameter the inverse power branch is
genuinely analytic; continuity at zero removes the singularity. -/
theorem analytic_descend_power {k : ℕ} (hk : 0<k) {f : ℂ→ℂ} (hf : AnalyticAt ℂ f 0)
    (hinv : ∃ r : ℝ, 0<r ∧ ∀ x y : ℂ, ‖x‖<r → ‖y‖<r → x^k=y^k → f x=f y) :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g 0 ∧ g 0=f 0 ∧ ∀ᶠ x in 𝓝 (0:ℂ), g (x^k)=f x := by
  obtain ⟨r0,hr0,H0⟩ := hinv
  obtain ⟨r1,hr1,H1⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  let r := min r0 r1
  have hr : 0<r := lt_min hr0 hr1
  let g := f ∘ powerRoot k hk
  have hg0 : g 0=f 0 := by unfold g; rw [Function.comp_apply,powerRoot_zero]
  have hgc : ContinuousAt g 0 := by
    have h := hf.continuousAt.comp_of_eq (powerRoot_continuousAt_zero k hk) (powerRoot_zero k hk)
    exact h
  have hInv : ∀ x y : ℂ, ‖x‖<r → ‖y‖<r → x^k=y^k → f x=f y := fun x y hx hy h=>
    H0 x y (lt_of_lt_of_le hx (min_le_left _ _)) (lt_of_lt_of_le hy (min_le_left _ _)) h
  have hga : AnalyticAt ℂ g 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hgc
    have hnear : ∀ᶠ t : ℂ in 𝓝[≠] (0:ℂ), ‖t‖<r^k ∧ t≠0 := by
      have he : ∀ᶠ t : ℂ in 𝓝 (0:ℂ), t∈ball (0:ℂ) (r^k) := ball_mem_nhds _ (pow_pos hr k)
      have hball : ∀ᶠ t : ℂ in 𝓝 (0:ℂ), ‖t‖<r^k := he.mono (fun _ h=>mem_ball_zero_iff.1 h)
      exact (hball.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    filter_upwards [hnear] with t ht
    let z := powerRoot k hk t
    have hzt : z^k=t := powerRoot_pow k hk t
    have hz : ‖z‖<r := powerRoot_norm_lt hk hr ht.1
    have hz0 : z≠0 := by intro h; rw [h,zero_pow hk.ne'] at hzt; exact ht.2 hzt.symm
    let P := fun w : ℂ=>w^k
    have hP : AnalyticAt ℂ P z := (analyticAt_id : AnalyticAt ℂ (id:ℂ→ℂ) z).pow k
    have hPd : deriv P z≠0 := by
      rw [show deriv P z=(k:ℂ)*z^(k-1) from (hasDerivAt_pow k z).deriv]
      exact mul_ne_zero (Nat.cast_ne_zero.2 hk.ne') (pow_ne_zero _ hz0)
    let I := hP.hasStrictDerivAt.localInverse P (deriv P z) z hPd
    have hI : AnalyticAt ℂ I t := hzt ▸ hP.analyticAt_localInverse hPd
    have hI0 : I t=z := hzt ▸ (hP.hasStrictDerivAt.eventually_left_inverse hPd).self_of_nhds
    have hIright : ∀ᶠ s in 𝓝 t,(I s)^k=s := hzt ▸ hP.hasStrictDerivAt.eventually_right_inverse hPd
    have hfz : AnalyticAt ℂ f z := H1 z (Metric.mem_ball.2 (by rw [dist_zero_right]; exact lt_of_lt_of_le hz (min_le_right _ _)))
    have hInear : ∀ᶠ s in 𝓝 t,‖I s‖<r := hI.continuousAt.norm.eventually_lt continuousAt_const (by rw [hI0]; exact hz)
    have hsnear : ∀ᶠ s in 𝓝 t,‖s‖<r^k := continuous_norm.continuousAt.eventually_lt continuousAt_const ht.1
    have he : (f ∘ I) =ᶠ[𝓝 t] g := by
      filter_upwards [hIright,hInear,hsnear] with s hs1 hs2 hs3
      exact hInv (I s) (powerRoot k hk s) hs2 (powerRoot_norm_lt hk hr hs3) (hs1.trans (powerRoot_pow k hk s).symm)
    have hfI : AnalyticAt ℂ (f ∘ I) t := (hI0 ▸ hfz).comp hI
    exact (hfI.congr he).differentiableAt
  refine ⟨g,hga,hg0,?_⟩
  have he : ∀ᶠ x : ℂ in 𝓝 (0:ℂ), x∈ball (0:ℂ) r := ball_mem_nhds _ hr
  have hball : ∀ᶠ x : ℂ in 𝓝 (0:ℂ), ‖x‖<r := he.mono (fun _ h=>mem_ball_zero_iff.1 h)
  filter_upwards [hball] with x hx
  have hp : ‖x^k‖<r^k := by rw [norm_pow]; exact pow_lt_pow_left₀ hx (norm_nonneg _) hk.ne'
  exact hInv _ x (powerRoot_norm_lt hk hr hp) hx (powerRoot_pow k hk (x^k))

/-! ## Actual analytic parameter graph from the petal factorization -/

private theorem descent_scalar_invertible {a : ℂ} (ha : a ≠ 0) :
    (ContinuousLinearMap.toSpanSingleton ℂ a).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := ContinuousLinearMap.toSpanSingleton ℂ a⁻¹)
  · apply ContinuousLinearMap.ext
    intro v
    change (v * a⁻¹) * a = v
    rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]
  · apply ContinuousLinearMap.ext
    intro v
    change (v * a) * a⁻¹ = v
    rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]

theorem actual_satellite_parameter_graph_complete {d p q k : ℕ} (hd : 2≤d) (hp : 0<p) (hq : 0<q) (hk : 0<k)
    {γ : ℂ→ℂ} {c0 : ℂ} (hγ : AnalyticAt ℂ γ c0)
    (hfix : ∀ᶠ c in 𝓝 c0,orbitPoint d c (γ c) p=γ c)
    (hroot : (cycleMultiplier d c0 (γ c0) p)^q=1)
    (hDeriv : deriv (fun c=>cycleMultiplier d c (γ c) p) c0≠0)
    (hPetalLow : ∀ i : ℕ, 2 ≤ i → i ≤ k → UnboundedSatelliteBifurcation.movedCoefficient d (p*q) γ i c0=0)
    (hPetalHigh : UnboundedSatelliteBifurcation.movedCoefficient d (p*q) γ (k+1) c0≠0) :
    ∃ C Z : ℂ→ℂ, AnalyticAt ℂ C 0 ∧ AnalyticAt ℂ Z 0 ∧ C 0=c0 ∧ Z 0=γ c0 ∧
      (∀ᶠ s in 𝓝 (0:ℂ), (cycleMultiplier d (C s) (γ (C s)) p)^q-1=s^k ∧
        orbitPoint d (C s) (Z s) (p*q)=Z s ∧ (s≠0→Z s≠γ (C s))) ∧
      (∃ r : ℝ, 0<r ∧ ∀ x y : ℂ, ‖x‖<r → ‖y‖<r → x^k=y^k → C x=C y ∧ (x≠y→Z x≠Z y)) ∧
      Tendsto (fun s : ℂ=>(cycleMultiplier d (C s) (Z s) (p*q)-1)/s^k) (𝓝[≠] (0:ℂ)) (𝓝 (-(k:ℂ))) ∧
      (∀ U : Set ℂ, U∈𝓝 (0:ℂ) → ∀ᶠ v : ℂ × ℂ in 𝓝 (c0,γ c0),
        v.2≠γ v.1 → orbitPoint d v.1 v.2 (p*q)=v.2 → ∃ s∈U,C s=v.1 ∧ Z s=v.2) := by
  open UnboundedSatelliteBifurcation in
  obtain ⟨H,J,hH0,hHa,hJa,hHc,hJc,hHd,hJd,hDiff,hFact⟩ :=
    actual_petal_factorization_general hd hp hq hk hγ hfix hroot hDeriv hPetalLow hPetalHigh
  let L := fun c=>cycleMultiplier d c (γ c) p
  let a := fun c=>L c^q-1
  have ha0 : a c0=0 := by unfold a L; rw [hroot,sub_self]
  have hL : AnalyticAt ℂ L c0 := analyticAt_branch_multiplier hγ
  have ha : AnalyticAt ℂ a c0 := (hL.pow q).sub analyticAt_const
  have hane : deriv a c0≠0 := by
    have hh := (hL.differentiableAt.hasDerivAt.pow q).sub_const 1
    have hEq : deriv a c0=(q:ℂ)*L c0^(q-1)*deriv L c0 := hh.deriv
    have hLne : L c0≠0 := by intro h; change (L c0)^q=1 at hroot; rw [h,zero_pow hq.ne'] at hroot; norm_num at hroot
    rw [hEq]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.2 hq.ne') (pow_ne_zero _ hLne)) hDeriv
  let G : ℂ × ℂ→ℂ := fun v=>a v.2+v.1^k*H v.2 v.1+a v.2*v.1*J v.2 v.1
  have hG : AnalyticAt ℂ G (0,c0) := by
    have hAs := ha.comp (analyticAt_snd : AnalyticAt ℂ (fun v : ℂ × ℂ=>v.2) (0,c0))
    have hswap : AnalyticAt ℂ (fun v : ℂ × ℂ=>(v.2,v.1)) (0,c0) := analyticAt_snd.prod analyticAt_fst
    have hHs := AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>H v.1 v.2) hHa hswap rfl
    have hJs := AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>J v.1 v.2) hJa hswap rfl
    have hU := (analyticAt_fst : AnalyticAt ℂ (fun v : ℂ × ℂ=>v.1) (0,c0))
    exact (hAs.fun_add ((hU.pow k).fun_mul hHs)).fun_add ((hAs.fun_mul hU).fun_mul hJs)
  have hG0 : G (0,c0)=0 := by unfold G; simp [ha0,zero_pow hk.ne']
  have hcd : ContDiffAt ℂ ω G (0,c0) := hG.contDiffAt
  have hcomp : HasFDerivAt (G ∘ fun b : ℂ=>(0,b))
      (fderiv ℂ G (0,c0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) c0 :=
    hG.differentiableAt.hasFDerivAt.comp c0 (hasFDerivAt_prodMk_right 0 c0)
  have hscalar : HasFDerivAt (G ∘ fun b : ℂ=>(0,b))
      (ContinuousLinearMap.toSpanSingleton ℂ (deriv a c0)) c0 := by
    have he : (G ∘ fun b : ℂ=>(0,b))=a := by funext b; simp [G,zero_pow hk.ne']
    rw [he]
    exact ha.differentiableAt.hasDerivAt.hasFDerivAt
  have hE := hcomp.unique hscalar
  have hinv : (fderiv ℂ G (0,c0) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := hE.symm ▸ descent_scalar_invertible hane
  let Cg := hcd.implicitFunction (by simp : (ω : ℕ∞ω)≠0) hinv
  have hCg0 : Cg 0=c0 := hcd.implicitFunction_apply_self _ _
  have hCg : AnalyticAt ℂ Cg 0 := (hcd.contDiffAt_implicitFunction (by simp) hinv).analyticAt
  have hGEq : ∀ᶠ u in 𝓝 (0:ℂ), G (u,Cg u)=0 := by
    filter_upwards [hcd.eventually_apply_implicitFunction (by simp) hinv] with u hu
    simpa [hG0] using hu
  let T := a ∘ Cg
  have hT : AnalyticAt ℂ T 0 := (hCg0 ▸ ha).comp hCg
  have hT0 : T 0=0 := by unfold T; rw [Function.comp_apply,hCg0,ha0]
  let K := fun u : ℂ=>-H (Cg u) u/(1+u*J (Cg u) u)
  have hK : AnalyticAt ℂ K 0 := by
    have hpair : AnalyticAt ℂ (fun u : ℂ=>(Cg u,u)) 0 := hCg.prod analyticAt_id
    have hHa' : AnalyticAt ℂ (fun u : ℂ=>H (Cg u) u) 0 := AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>H v.1 v.2) hHa hpair (by simp [hCg0])
    have hJa' : AnalyticAt ℂ (fun u : ℂ=>J (Cg u) u) 0 := AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>J v.1 v.2) hJa hpair (by simp [hCg0])
    have hden : AnalyticAt ℂ (fun u : ℂ=>1+u*J (Cg u) u) 0 := analyticAt_const.fun_add (analyticAt_id.fun_mul hJa')
    exact hHa'.neg.fun_div hden (by simp)
  have hK0 : K 0≠0 := by unfold K; simp [hCg0,hH0]
  have hdenA : AnalyticAt ℂ (fun u : ℂ=>1+u*J (Cg u) u) 0 := by
    have hpair : AnalyticAt ℂ (fun u : ℂ=>(Cg u,u)) 0 := hCg.prod analyticAt_id
    have hJa' : AnalyticAt ℂ (fun u : ℂ=>J (Cg u) u) 0 := AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>J v.1 v.2) hJa hpair (by simp [hCg0])
    exact analyticAt_const.fun_add (analyticAt_id.fun_mul hJa')
  have hdenNe : ∀ᶠ u in 𝓝 (0:ℂ), 1+u*J (Cg u) u≠0 := hdenA.continuousAt.eventually_ne (by simp)
  have hfactor : ∀ᶠ u in 𝓝 (0:ℂ), T u=(u-0)^k • K u := by
    filter_upwards [hGEq,hdenNe] with u hu hne
    unfold T K G at *
    simp only [Function.comp_apply,sub_zero,smul_eq_mul]
    rw [← mul_div_assoc]
    apply (eq_div_iff hne).2
    change a (Cg u)+u^k*H (Cg u) u+a (Cg u)*u*J (Cg u) u=0 at hu
    linear_combination hu
  have horder : analyticOrderAt T 0=(↑k:ℕ∞) := (hT.analyticOrderAt_eq_natCast).2 ⟨K,hK,hK0,hfactor⟩
  obtain ⟨r,η,hr,hη0,hηd,hη,hηmap,hηinj,hηeq⟩ :=
    exists_local_root_chart hk hT horder (show (univ:Set ℂ)∈𝓝 (0:ℂ) from univ_mem)
  have hηa := hη 0 (mem_ball_self hr)
  let C := Cg ∘ η
  let Z := fun s=>γ (C s)+η s
  have hC0 : C 0=c0 := by unfold C; rw [Function.comp_apply,hη0,hCg0]
  have hC : AnalyticAt ℂ C 0 := (hη0 ▸ hCg).comp hηa
  have hZ0 : Z 0=γ c0 := by unfold Z; rw [hC0,hη0,add_zero]
  have hZ : AnalyticAt ℂ Z 0 := ((hC0 ▸ hγ).comp hC).fun_add hηa
  have hηevent : ∀ᶠ s in 𝓝 (0:ℂ), s∈ball 0 r := ball_mem_nhds _ hr
  have hηlim : Tendsto η (𝓝 0) (𝓝 0) := by convert hηa.continuousAt.tendsto using 1; rw [hη0]
  have hCylim : Tendsto C (𝓝 0) (𝓝 c0) := hC0 ▸ hC.continuousAt.tendsto
  have hTevent : ∀ᶠ s in 𝓝 (0:ℂ), a (C s)=s^k := hηevent.mono (fun s hs=>hηeq _ hs)
  have hGevent := hηlim.eventually hGEq
  have hFactEvent := (hCylim.prodMk_nhds hηlim).eventually hFact
  have hVisit : ∀ᶠ s in 𝓝 (0:ℂ), a (C s)=s^k ∧ orbitPoint d (C s) (Z s) (p*q)=Z s ∧ (s≠0→Z s≠γ (C s)) := by
    filter_upwards [hTevent,hGevent,hFactEvent,hηevent] with s hs hgs hfs hsη
    have hfix' : orbitPoint d (C s) (Z s) (p*q)=Z s := by
      unfold UnboundedSatelliteBifurcation.displacedReturn UnboundedSatelliteBifurcation.factoredReturn at hfs
      unfold G at hgs
      change a (C s)+(η s)^k*H (C s) (η s)+a (C s)*η s*J (C s) (η s)=0 at hgs
      change orbitPoint d (C s) (Z s) (p*q)-γ (C s)=η s+η s*(a (C s)+(η s)^k*H (C s) (η s)+a (C s)*η s*J (C s) (η s)) at hfs
      rw [hgs,mul_zero,add_zero] at hfs
      unfold Z at *
      linear_combination hfs
    refine ⟨hs,hfix',?_⟩
    intro hsn h
    have hηzero : η s=0 := by unfold Z at h; linear_combination h
    have he : η s=η 0 := hηzero.trans hη0.symm
    exact hsn (hηinj hsη (mem_ball_self hr) he)
  let I := ha.hasStrictDerivAt.localInverse a (deriv a c0) c0 hane
  have hIevent : ∀ᶠ s in 𝓝 (0:ℂ), I (a (C s))=C s := hCylim.eventually (ha.hasStrictDerivAt.eventually_left_inverse hane)
  obtain ⟨r',hr',Hr'⟩ := Metric.eventually_nhds_iff_ball.1 (hIevent.and hTevent)
  have hsame : ∃ r : ℝ, 0<r ∧ ∀ x y : ℂ, ‖x‖<r → ‖y‖<r → x^k=y^k → C x=C y ∧ (x≠y→Z x≠Z y) := by
    refine ⟨min r' r,lt_min hr' hr,?_⟩
    intro x y hx hy hxy
    have hx' := Hr' x (mem_ball_zero_iff.2 (lt_of_lt_of_le hx (min_le_left _ _)))
    have hy' := Hr' y (mem_ball_zero_iff.2 (lt_of_lt_of_le hy (min_le_left _ _)))
    have hCD : C x=C y := by rw [← hx'.1,← hy'.1,hx'.2,hy'.2,hxy]
    refine ⟨hCD,?_⟩
    intro hne hz
    apply hne
    have hh : η x=η y := by unfold Z at hz; rw [hCD] at hz; linear_combination hz
    exact hηinj (mem_ball_zero_iff.2 (lt_of_lt_of_le hx (min_le_right _ _))) (mem_ball_zero_iff.2 (lt_of_lt_of_le hy (min_le_right _ _))) hh
  let l : Filter ℂ := 𝓝[≠] (0:ℂ)
  have hcLim : Tendsto C l (𝓝 c0) := hCylim.mono_left nhdsWithin_le_nhds
  have hzLim : Tendsto Z l (𝓝 (γ c0)) := (hZ0 ▸ hZ.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hsne : ∀ᶠ s : ℂ in l,s≠0 := self_mem_nhdsWithin
  have hVisit' := hVisit.filter_mono (show l≤𝓝 (0:ℂ) from nhdsWithin_le_nhds)
  have hData : ∀ᶠ s : ℂ in l,Z s≠γ (C s) ∧ L (C s)^q≠1 ∧ orbitPoint d (C s) (Z s) (p*q)=Z s ∧
      DifferentiableAt ℂ (H (C s)) (Z s-γ (C s)) ∧ DifferentiableAt ℂ (J (C s)) (Z s-γ (C s)) := by
    filter_upwards [hsne,hVisit'] with s hs hv
    have hne : a (C s)≠0 := hv.1.symm ▸ pow_ne_zero _ hs
    exact ⟨hv.2.2 hs,sub_ne_zero.1 hne,hv.2.1,(hDiff _ _).1,(hDiff _ _).2⟩
  have hratio := UnboundedSatelliteBifurcation.actual_satellite_multiplier_ratio_tendsto_general (γ:=γ) (L:=L) (c0:=c0) (z0:=γ c0) rfl hγ.continuousAt rfl hcLim hzLim hHc hH0 hJc hHd hJd hFact hData
  have hratio' : Tendsto (fun s : ℂ=>(cycleMultiplier d (C s) (Z s) (p*q)-1)/s^k) l (𝓝 (-(k:ℂ))) := by
    apply hratio.congr'
    filter_upwards [hVisit'] with s hs
    change _/a (C s)=_
    rw [hs.1]
  refine ⟨C,Z,hC,hZ,hC0,hZ0,hVisit,hsame,hratio',?_⟩
  intro U hU
  let u := fun v : ℂ × ℂ=>v.2-γ v.1
  have hu : Tendsto u (𝓝 (c0,γ c0)) (𝓝 (0:ℂ)) := by
    have hc : Tendsto (fun v : ℂ × ℂ=>γ v.1) (𝓝 (c0,γ c0)) (𝓝 (γ c0)) :=
      hγ.continuousAt.tendsto.comp continuous_fst.continuousAt.tendsto
    simpa [u] using continuous_snd.continuousAt.tendsto.sub hc
  have hc : Tendsto (fun v : ℂ × ℂ=>v.1) (𝓝 (c0,γ c0)) (𝓝 c0) := continuous_fst.continuousAt.tendsto
  have hloc : ∀ᶠ v : ℂ × ℂ in 𝓝 (0,c0), G v=G (0,c0) ↔ Cg v.1=v.2 :=
    hcd.eventually_apply_eq_iff_implicitFunction (by simp) hinv
  have hloc' := (hu.prodMk_nhds hc).eventually hloc
  have hfac' := (hc.prodMk_nhds hu).eventually hFact
  let W := hηa.hasStrictDerivAt.localInverse η (deriv η 0) 0 hηd
  have hW0 : W 0=0 := (congrArg W hη0.symm).trans (hηa.hasStrictDerivAt.eventually_left_inverse hηd).self_of_nhds
  have hWa : AnalyticAt ℂ W 0 := by rw [← hη0]; exact hηa.analyticAt_localInverse hηd
  have hWright : ∀ᶠ w in 𝓝 (0:ℂ),η (W w)=w := by
    rw [← hη0]
    exact hηa.hasStrictDerivAt.eventually_right_inverse hηd
  have hWs : ∀ᶠ w in 𝓝 (0:ℂ),W w∈U := hWa.continuousAt.eventually (by simpa [hW0] using hU)
  filter_upwards [hloc',hfac',hu.eventually hWright,hu.eventually hWs] with v hv1 hv2 hv3 hv4
  intro hne hfixv
  have hu0 : u v≠0 := sub_ne_zero.2 hne
  have heq : displacedReturn d (p*q) γ v.1 (u v)=u v := by
    unfold displacedReturn u
    rw [show γ v.1+(v.2-γ v.1)=v.2 by ring,hfixv]
  have hF : u v+u v*G (u v,v.1)=u v := by
    rw [hv2] at heq
    exact heq
  have hGval : G (u v,v.1)=0 := by
    exact (mul_eq_zero.1 (show u v*G (u v,v.1)=0 by linear_combination hF)).resolve_left hu0
  have hcval : Cg (u v)=v.1 := hv1.1 (hGval.trans hG0.symm)
  refine ⟨W (u v),hv4,?_,?_⟩
  · exact (congrArg Cg hv3).trans hcval
  · unfold Z C
    change γ (Cg (η (W (u v))))+η (W (u v))=v.2
    rw [hv3,hcval]
    unfold u
    ring

theorem actual_satellite_parameter_graph_general {d p q k : ℕ} (hd : 2≤d) (hp : 0<p) (hq : 0<q) (hk : 0<k)
    {γ : ℂ→ℂ} {c0 : ℂ} (hγ : AnalyticAt ℂ γ c0)
    (hfix : ∀ᶠ c in 𝓝 c0,orbitPoint d c (γ c) p=γ c)
    (hroot : (cycleMultiplier d c0 (γ c0) p)^q=1)
    (hDeriv : deriv (fun c=>cycleMultiplier d c (γ c) p) c0≠0)
    (hPetalLow : ∀ i : ℕ, 2 ≤ i → i ≤ k → UnboundedSatelliteBifurcation.movedCoefficient d (p*q) γ i c0=0)
    (hPetalHigh : UnboundedSatelliteBifurcation.movedCoefficient d (p*q) γ (k+1) c0≠0) :
    ∃ C Z : ℂ→ℂ, AnalyticAt ℂ C 0 ∧ AnalyticAt ℂ Z 0 ∧ C 0=c0 ∧ Z 0=γ c0 ∧
      (∀ᶠ s in 𝓝 (0:ℂ), (cycleMultiplier d (C s) (γ (C s)) p)^q-1=s^k ∧
        orbitPoint d (C s) (Z s) (p*q)=Z s ∧ (s≠0→Z s≠γ (C s))) ∧
      (∃ r : ℝ, 0<r ∧ ∀ x y : ℂ, ‖x‖<r → ‖y‖<r → x^k=y^k → C x=C y ∧ (x≠y→Z x≠Z y)) ∧
      Tendsto (fun s : ℂ=>(cycleMultiplier d (C s) (Z s) (p*q)-1)/s^k) (𝓝[≠] (0:ℂ)) (𝓝 (-(k:ℂ))) := by
  obtain ⟨C,Z,hC,hZ,hC0,hZ0,hGraph,hSame,hRatio,_⟩ :=
    actual_satellite_parameter_graph_complete hd hp hq hk hγ hfix hroot hDeriv hPetalLow hPetalHigh
  exact ⟨C,Z,hC,hZ,hC0,hZ0,hGraph,hSame,hRatio⟩

/-! ## Descent through actual attracting uniqueness -/

/-- A controlled initial multiplier slope yields attraction on a
positive real normalized parameter ray. -/
theorem attracting_of_positive_power {k : ℕ} (hk : 0<k) {v s : ℂ} {t : ℝ}
    (hs : s^k=(t:ℂ)) (ht : 0<t) (hsmall : (k:ℝ)*t<1)
    (herr : ‖(v-1)/s^k+(k:ℂ)‖<(k:ℝ)/2) : ‖v‖<1 := by
  have htne : (t:ℂ)≠0 := by exact_mod_cast ht.ne'
  rw [hs] at herr
  let e := (v-1)/(t:ℂ)+(k:ℂ)
  have hev : v=(↑(1-(k:ℝ)*t):ℂ)+(t:ℂ)*e := by
    dsimp [e]
    push_cast
    field_simp [htne]
    ring
  calc
    ‖v‖ ≤ ‖(↑(1-(k:ℝ)*t):ℂ)‖+‖(t:ℂ)*e‖ := by rw [hev]; exact norm_add_le _ _
    _ = 1-(k:ℝ)*t+t*‖e‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hsmall),norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    _ < 1 := by
      have hkR : 0<(k:ℝ) := by exact_mod_cast hk
      have he : ‖e‖<(k:ℝ)/2 := herr
      have hh := mul_lt_mul_of_pos_left he ht
      nlinarith

/-- Actual analytic periodic multiplier on a ramified satellite graph
is constant on its local power fibers. The equality is first obtained
on a positive parameter ray using the actual unicritical attracting
orbit uniqueness theorem, then propagated by analytic identity. -/
theorem actual_multiplier_power_fiber_invariance {d p q k : ℕ} (hd : 2≤d) (hp : 0<p) (hq : 0<q) (hk : 0<k)
    {C Z : ℂ→ℂ} (hC : AnalyticAt ℂ C 0) (hZ : AnalyticAt ℂ Z 0)
    (hper : ∀ᶠ s in 𝓝 (0:ℂ),orbitPoint d (C s) (Z s) (p*q)=Z s)
    (hCpow : ∃ r : ℝ, 0<r ∧ ∀ x y : ℂ, ‖x‖<r → ‖y‖<r → x^k=y^k → C x=C y)
    (hratio : Tendsto (fun s : ℂ=>(cycleMultiplier d (C s) (Z s) (p*q)-1)/s^k) (𝓝[≠] (0:ℂ)) (𝓝 (-(k:ℂ)))) :
    ∃ r : ℝ, 0<r ∧ ∀ x y : ℂ, ‖x‖<r → ‖y‖<r → x^k=y^k →
      cycleMultiplier d (C x) (Z x) (p*q)=cycleMultiplier d (C y) (Z y) (p*q) := by
  let f := fun s : ℂ=>cycleMultiplier d (C s) (Z s) (p*q)
  have hf : AnalyticAt ℂ f 0 := AnalyticAt.comp_of_eq (g:=fun v : ℂ × ℂ=>cycleMultiplier d v.1 v.2 (p*q))
    (analyticAt_cycleMultiplier_joint d (p*q) (C 0,Z 0)) (hC.prod hZ) rfl
  obtain ⟨r0,hr0,H0⟩ := hCpow
  obtain ⟨r1,hr1,H1⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  obtain ⟨r2,hr2,H2⟩ := Metric.eventually_nhds_iff_ball.1 hper
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have he : ∀ᶠ s : ℂ in 𝓝[≠] (0:ℂ), ‖(f s-1)/s^k+(k:ℂ)‖<(k:ℝ)/2 := by
    filter_upwards [Metric.tendsto_nhds.1 hratio ((k:ℝ)/2) (by positivity)] with s hs
    rwa [dist_eq_norm,sub_neg_eq_add] at hs
  obtain ⟨r3,hr3,H3⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 he)
  have H3' : ∀ s : ℂ, ‖s‖<r3 → s≠0 → ‖(f s-1)/s^k+(k:ℂ)‖<(k:ℝ)/2 :=
    fun s hs hn=>H3 s (mem_ball_zero_iff.2 hs) hn
  let r := min (min r0 r1) (min r2 r3)
  have hr : 0<r := lt_min (lt_min hr0 hr1) (lt_min hr2 hr3)
  have R0 : r≤r0 := (min_le_left _ _).trans (min_le_left _ _)
  have R1 : r≤r1 := (min_le_left _ _).trans (min_le_right _ _)
  have R2 : r≤r2 := (min_le_right _ _).trans (min_le_left _ _)
  have R3 : r≤r3 := (min_le_right _ _).trans (min_le_right _ _)
  have hEq : ∀ ζ : ℂ, ζ^k=1 → EqOn (fun s=>f (ζ*s)) f (ball (0:ℂ) r) := by
    intro ζ hζ
    have hζnorm : ‖ζ‖=1 := Complex.norm_eq_one_of_pow_eq_one hζ hk.ne'
    have hnorm (s : ℂ) : ‖ζ*s‖=‖s‖ := by rw [norm_mul,hζnorm,one_mul]
    have hζne : ζ≠0 := by intro h; rw [h,zero_pow hk.ne'] at hζ; norm_num at hζ
    have hfn : AnalyticOnNhd ℂ f (ball (0:ℂ) r) := fun s hs=>H1 s (mem_ball_zero_iff.2 (lt_of_lt_of_le (mem_ball_zero_iff.1 hs) R1))
    have hfw : AnalyticOnNhd ℂ (fun s=>f (ζ*s)) (ball (0:ℂ) r) := by
      intro s hs
      have hs' : ζ*s∈ball (0:ℂ) r := mem_ball_zero_iff.2 (by rw [hnorm]; exact mem_ball_zero_iff.1 hs)
      exact (hfn _ hs').comp (analyticAt_const.fun_mul analyticAt_id)
    apply hfw.eqOn_of_preconnected_of_frequently_eq hfn isPreconnected_ball (mem_ball_self hr)
    by_contra hnot
    have hbad := eventually_nhdsWithin_iff.1 (Filter.not_frequently.1 hnot)
    obtain ⟨ε,hε,Hε⟩ := Metric.eventually_nhds_iff_ball.1 hbad
    have hcsmall : Continuous (fun t : ℝ=>(k:ℝ)*t^k) := continuous_const.mul (continuous_id.pow _)
    have hsmall := (hcsmall.continuousAt (x:=(0:ℝ))).eventually_lt (show ContinuousAt (fun _ : ℝ=>(1:ℝ)) 0 from continuousAt_const)
      (show (k:ℝ)*(0:ℝ)^k<1 by rw [zero_pow hk.ne',mul_zero]; norm_num)
    obtain ⟨δ,hδ,Hδ⟩ := Metric.eventually_nhds_iff_ball.1 hsmall
    let t := min (min r ε) δ/2
    have ht : 0<t := by unfold t; positivity
    have htr : t<r := by
      have h := min_le_left (min r ε) δ |>.trans (min_le_left r ε)
      unfold t at *
      linarith
    have htε : t<ε := by
      have h := min_le_left (min r ε) δ |>.trans (min_le_right r ε)
      unfold t at *
      linarith
    have htδ : t<δ := by have h := min_le_right (min r ε) δ; unfold t at *; linarith
    let x : ℂ := (t:ℂ)
    have hxn : ‖x‖=t := by simp [x,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    have hx0 : x≠0 := by unfold x; exact_mod_cast ht.ne'
    have hζx0 := mul_ne_zero hζne hx0
    have hxp : x^k=((t^k:ℝ):ℂ) := by exact (Complex.ofReal_pow t k).symm
    have hwxp : (ζ*x)^k=((t^k:ℝ):ℂ) := by rw [mul_pow,hζ,one_mul,hxp]
    have htpk : 0<t^k := pow_pos ht _
    have htsp : (k:ℝ)*t^k<1 := Hδ t (mem_ball_zero_iff.2 (by simpa [Real.norm_eq_abs,abs_of_pos ht] using htδ))
    have hxR : ‖x‖<r := hxn ▸ htr
    have hwxR : ‖ζ*x‖<r := (hnorm x).symm ▸ hxR
    have hxc : C x=C (ζ*x) := H0 _ _ (hxR.trans_le R0) (hwxR.trans_le R0) (hxp.trans hwxp.symm)
    have hxper := H2 x (mem_ball_zero_iff.2 (hxR.trans_le R2))
    have hwper := H2 (ζ*x) (mem_ball_zero_iff.2 (hwxR.trans_le R2))
    have hxat : ‖f x‖<1 := attracting_of_positive_power hk hxp htpk htsp (H3' _ (hxR.trans_le R3) hx0)
    have hwat : ‖f (ζ*x)‖<1 := attracting_of_positive_power hk hwxp htpk htsp (H3' _ (hwxR.trans_le R3) hζx0)
    change ‖cycleMultiplier d (C x) (Z x) (p*q)‖<1 at hxat
    change ‖cycleMultiplier d (C (ζ*x)) (Z (ζ*x)) (p*q)‖<1 at hwat
    rw [← hxc] at hwper hwat
    have hxpp : PeriodicPointOfPeriod d (C x) (Z x) (p*q) := ⟨Nat.mul_pos hp hq,hxper⟩
    have hwpp : PeriodicPointOfPeriod d (C x) (Z (ζ*x)) (p*q) := ⟨Nat.mul_pos hp hq,hwper⟩
    obtain ⟨i,hi⟩ := attracting_cycles_same_orbit hd hxpp hwpp hxat hwat
    have hm : f (ζ*x)=f x := by
      unfold f
      rw [← hxc,← hi,cycleMultiplier_periodic_shift hxpp]
    exact Hε x (mem_ball_zero_iff.2 (by rw [hxn];exact htε)) hx0 hm
  refine ⟨r,hr,?_⟩
  intro x y hx hy hxy
  by_cases hx0 : x=0
  · have hy0 : y=0 := (pow_eq_zero_iff hk.ne').1 (by rw [← hxy,hx0,zero_pow hk.ne'])
    rw [hx0,hy0]
  · let ζ := y/x
    have hζ : ζ^k=1 := by rw [show ζ^k=(y/x)^k from rfl,div_pow,← hxy,div_self (pow_ne_zero _ hx0)]
    have he := hEq ζ hζ (mem_ball_zero_iff.2 hx)
    have hζx : ζ*x=y := div_mul_cancel₀ _ hx0
    change f (ζ*x)=f x at he
    rw [hζx] at he
    exact he.symm

end GeneralMultibrot.UnboundedSatelliteDescent
