/-
Global (not polynomial-like) Pommerenke–Levin–Yoccoz disk inequality
for actual ordered periodic dynamical rays of z^d+c. The external
circle map is literally w↦w^d and its derivative is exact. The
physical RayData and logarithmic rotation are the previously verified
all-degree ray-fan and cylinder theorems.
-/
module
public import GeneralMultibrot.UnboundedPLYActualRays
public import GeneralMultibrot.ParameterRayClassification
public import GeneralMultibrot.UnbrokenPeriodicProfile
@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.UnboundedPLYActualRays
open GeneralMultibrot.UnboundedPLYRayFan GeneralMultibrot.UnboundedPLYBound
open GeneralMultibrot.ParameterRayClassification GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.UnbrokenPeriodicProfile
noncomputable section
namespace GeneralMultibrot.ActualGlobalPLY
set_option maxHeartbeats 2400000

/-- All required exterior data for the actual global polynomial,
specialized directly with no auxiliary marked loop or PL annulus. -/
theorem global_rayData {d n q:ℕ} (hd:2≤d) {c z μ:ℂ} (hc:c∈multibrotSet d)
    {a:ℤ} {e:ℝ} {P L:ℤ→ℝ→ℂ}
    (Q:RayFan ((criticalIter d c)^[n]) z μ q a e P L)
    (hzK:z∈filledJuliaSet d c) (hout:∀s,P 0 s∉filledJuliaSet d c) :
    RayData (criticalIter d c) (globalPhi d hd c) (globalChi d hd c) (fun w:ℂ=>w^d)
      (filledJuliaSet d c) univ z μ
      (fun t=>P 0 (-t*(q*e))) (fun j=>range (P j)) n q a := by
  let F:=criticalIter d c
  let K:=filledJuliaSet d c
  let φ:=globalChi d hd c
  let Θ:=globalPhi d hd c
  let A:=fun w:ℂ=>w^d
  let C:=globalChart d hd
  have hG0:greenPotential d c 0=0 := greenPotential_zero_of_mem hd hc
  have hDom(z:ℂ):z∉K↔(c,z)∈dynamicalDomain d := by
    rw [←show z∈Kᶜ↔z∉K from Iff.rfl,←actual_domain_eq_basin d hd hc]
    rfl
  have hRound(w:ℂ):1<‖w‖↔(c,w)∈dynamicalRound d := by
    change 1<‖w‖↔Real.exp (greenPotential d c 0)<‖w‖
    rw [hG0,Real.exp_zero]
  have hφD:∀w:ℂ,1<‖w‖→φ w∉K :=
    fun w hw=>(hDom _).mpr (C.chi_maps (c,w) ((hRound w).mp hw))
  have hΘnorm:∀z∉K,‖Θ z‖=Real.exp (greenPotential d c z) :=
    fun z hz=>C.phi_norm (c,z) ((hDom z).mp hz)
  have hleft:∀w:ℂ,1<‖w‖→Θ (φ w)=w :=
    fun w hw=>C.phi_chi (c,w) ((hRound w).mp hw)
  have hright:∀z∉K,φ (Θ z)=z :=
    fun z hz=>C.chi_phi (c,z) ((hDom z).mp hz)
  have hnorm:∀w:ℂ,1<‖w‖→‖w‖=Real.exp (greenPotential d c (φ w)) := by
    intro w hw
    have h:=hΘnorm _ (hφD w hw)
    rwa [hleft w hw] at h
  have hφbdd:∃ B:ℝ,∀w:ℂ,1<‖w‖→‖w‖<2→‖φ w‖≤B := by
    refine ⟨Real.exp (Real.log 2+Real.log (1+‖c‖)),?_⟩
    intro w hw hw2
    have hg:greenPotential d c (φ w)≤Real.log 2 := by
      apply le_of_lt
      exact (Real.lt_log_iff_exp_lt (by norm_num:0<(2:ℝ))).mpr (hnorm w hw ▸ hw2)
    have hsub:=greenSet_subset_closedBall hd c (I:=Iic (Real.log 2)) (fun s hs=>hs)
    exact mem_closedBall_zero_iff.1 (hsub hg)
  have hφfar:Tendsto φ (cobounded ℂ) (cobounded ℂ) := by
    rw [←tendsto_norm_atTop_iff_cobounded,Filter.tendsto_atTop]
    intro R
    let B:=Real.exp (Real.log (max 1 R)+Real.log (1+‖c‖))
    filter_upwards [(tendsto_norm_cobounded_atTop (E:=ℂ)).eventually_gt_atTop (max 1 B)] with w hw
    have hw1:1<‖w‖ := (le_max_left _ _).trans_lt hw
    have hwB:B<‖w‖ := (le_max_right _ _).trans_lt hw
    by_contra! hn
    have hlog:logPlus (φ w)≤Real.log (max 1 R) := by
      unfold logPlus
      exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl hn.le)
    have hErr:=greenPotential_error d hd c (φ w)
    have hg:greenPotential d c (φ w)≤Real.log (max 1 R)+Real.log (1+‖c‖) := by
      linarith [neg_le_abs (logPlus (φ w)-greenPotential d c (φ w))]
    have hh:=Real.exp_le_exp.2 hg
    dsimp [B] at hwB
    rw [←hnorm w hw1] at hh
    exact (not_lt_of_ge hh) hwB
  have hE:0<(q:ℝ)*e := mul_pos (by exact_mod_cast Q.p_pos) Q.e_pos
  exact {
    F_diff := (differentiable_id.pow d).add_const c
    U_open := isOpen_univ
    K_sub := subset_univ _
    K_inv := fun u hu=>by
      have h: u∈criticalIter d c ⁻¹' K:=by rw [preimage_filledJuliaSet hd c];exact hu
      exact h
    K_back := fun u _ hu=>by
      have h:u∈criticalIter d c ⁻¹' K:=hu
      rwa [preimage_filledJuliaSet hd c] at h
    φ_diff := by
      have h:=inverse_differentiableOn_round hd C c
      rw [hG0,Real.exp_zero] at h
      exact h
    φ_notMem := hφD
    φ_bdd := hφbdd
    φ_inf := hφfar
    Θ_norm := fun u hu=>by
      rw [hΘnorm u hu]
      exact Real.one_lt_exp_iff.mpr (greenPotential_pos_of_not_mem_filled hd hu)
    Θ_φ := hleft
    φ_Θ := hright
    conj := fun u hu=>(C.conjugacy (c,u) ((hDom u).mp hu.2)).symm
    A_an := fun w _=>analyticAt_id.pow d
    A_circle := fun w hw=>by simp [A,norm_pow,hw]
    A_exp := by
      refine ⟨1,?_⟩
      intro w hw
      have hDer:deriv A^[1] w=(d:ℂ)*w^(d-1) := by rw [iterate_one];exact (hasDerivAt_pow d w).deriv
      rw [hDer,norm_mul,Complex.norm_natCast,norm_pow,hw,one_pow,mul_one]
      exact_mod_cast (show 1<d by omega)
    z_mem := hzK
    z_fix := Q.G_z
    z_deriv := Q.G_d
    lam_gt := Q.lam_gt
    p_pos := Q.p_pos
    coprime := Q.cop
    R_per := fun j=>by simp only [Q.per]
    R_disj := fun i j hij=>by
      rw [Set.disjoint_left]
      rintro _ ⟨s,rfl⟩ ⟨t,h⟩
      obtain ⟨⟨k,hk⟩,-⟩:=Q.dis _ _ _ _ h.symm
      exact hij ⟨k,by rw [hk];ring⟩
    R_perm := Q.perm
    ρ_cont := ((Q.cont 0).comp (by fun_prop)).continuousOn
    ρ_inj := fun t _ t' _ h=>by
      exact neg_injective (mul_right_cancel₀ hE.ne' (Q.dis _ _ _ _ h).2)
    ρ_out := fun t _=>hout _
    ρ_ray := fun t _=>⟨_,rfl⟩
    ρ_dyn := fun t _=>by
      rw [Function.iterate_mul,Q.iter,zero_add,show (q:ℤ)*a=0+q*a by ring,Q.per_int]
      congr 1;ring
    ρ_land := (Q.land 0).comp ((tendsto_neg_atTop_atBot).atBot_mul_const hE)
    ρ_germ := fun T=>by
      filter_upwards [Q.far (-T*(q*e))] with u hu
      rintro ⟨s,h⟩
      have h1:=hu 0 s h
      refine ⟨-s/(q*e),?_,?_⟩
      · change T≤_;rw [le_div_iff₀ hE];linarith
      · rw [←h,neg_div,neg_neg,div_mul_cancel₀ _ hE.ne'] }

/-- Exact global PLY logarithmic disk. This is the sharp angular
inequality with the actual degree d and absolute dynamical period n.
In particular its contact with the unit circle is the rational
rotation marker, not a fixed-radius disk. -/
theorem actual_global_PLY_disk {d n q:ℕ} (hd:2≤d) (hn:0<n)
    {c z:ℂ} (hc:c∈multibrotSet d) (hz:orbitPoint d c z n=z)
    (hRep:1<‖cycleMultiplier d c z n‖) (hzK:z∈filledJuliaSet d c)
    (hq:0<q) {a:ℤ} (hcop:IsCoprime a (q:ℤ)) {θ:ℤ→ℝ}
    (hθ:Angles d n q a θ) (hland:∀j,θ j∈landingAngles d hd c z) :
    ∃ Λ:ℂ,exp Λ=cycleMultiplier d c z n ∧
      ‖Λ-2*π*I*((a:ℂ)/q)‖^2≤(2*((n:ℝ)*Real.log d)/(q:ℝ))*Λ.re := by
  obtain ⟨L,Q⟩:=actual_ray_fan hd hn hc hz hRep hzK hq hcop hθ hland
  let P:=fun j=>pr d hd c (θ j)
  let μ:=cycleMultiplier d c z n
  have hout:∀s,P 0 s∉filledJuliaSet d c := fun s h=>
    ray_not_mem_filledJulia hd (globalChart d hd) hc (norm_phaseAngle (θ 0)) (Real.exp_pos s) h
  have RD:=global_rayData hd hc Q hzK hout
  obtain ⟨y,hy,hyF,hyLim,D,hD,hDgt,⟨ν,k,hν,hB⟩,hRest⟩:=RD.prop_3_7 (Q.raysCcw RD)
  let Λ:=log μ+2*π*I*k
  have hμ0:μ≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hExp:exp Λ=μ := by
    dsimp [Λ]
    rw [exp_add,exp_log hμ0,show 2*π*I*(k:ℂ)=(k:ℂ)*(2*π*I) by ring,exp_int_mul_two_pi_mul_I,mul_one]
  have hPow:(fun w:ℂ=>w^d)^[n*q]=(fun w:ℂ=>w^(d^(n*q))) :=
    funext (iterate_phase_power d (n*q))
  have hDval:D=(d:ℝ)^(n*q) := by
    have hder:deriv ((fun w:ℂ=>w^d)^[n*q]) y=((d^(n*q):ℕ):ℂ)*y^(d^(n*q)-1) := by
      rw [hPow]
      exact (hasDerivAt_pow (d^(n*q)) y).deriv
    have he:=congrArg norm (hD.symm.trans hder)
    rw [norm_mul,Complex.norm_natCast,norm_pow,hy,one_pow,mul_one,norm_real,Real.norm_of_nonneg (by linarith : 0≤D)] at he
    simpa only [Nat.cast_pow] using he
  have hΛre:Λ.re=Real.log ‖μ‖ := by
    dsimp [Λ]
    rw [log_re]
    have hz:(2*π*I*(k:ℂ)).re=0:=by
      rw [show 2*π*I*(k:ℂ)=((2*π*(k:ℝ):ℝ):ℂ)*I by push_cast;ring]
      simp
    rw [hz,add_zero]
  have hνEq:ν=(q:ℂ)*(Λ-2*π*I*((a:ℂ)/q)) := by
    rw [hν]
    dsimp [Λ,μ]
    field_simp [show (q:ℂ)≠0 from Nat.cast_ne_zero.2 hq.ne'] <;> ring
  rw [hνEq,norm_mul,Complex.norm_natCast,mul_pow,hDval,Real.log_pow,←hΛre] at hB
  have hqR:0<(q:ℝ):=by exact_mod_cast hq
  have hq2:0<(q:ℝ)^2:=by positivity
  have hB':‖Λ-2*π*I*((a:ℂ)/q)‖^2≤(2*((n:ℝ)*Real.log d)/(q:ℝ))*Λ.re := by
    apply (le_of_mul_le_mul_right ?_ hq2)
    have he:((2*((n:ℝ)*Real.log d)/(q:ℝ))*Λ.re)*(q:ℝ)^2=2*Λ.re*((n*q:ℕ):ℝ)*Real.log d:=by
      push_cast;field_simp [hqR.ne'] <;> ring
    rw [he]
    nlinarith only [hB]
  exact ⟨Λ,hExp,hB'⟩

end GeneralMultibrot.ActualGlobalPLY
