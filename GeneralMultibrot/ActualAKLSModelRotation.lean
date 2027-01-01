/- Actual (d−1)-root rotation of unicritical models, including their
genuine Green/Böttcher coordinates and repelling infinite-orbit class.
Normalization at infinity fixes the phase covariance. -/
module
public import GeneralMultibrot.ParameterSymmetry
public import GeneralMultibrot.ActualCanonicalExteriorPair
public import GeneralMultibrot.RepellingLandingMotion

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityGlobalTransfer GeneralMultibrot.ActualCanonicalExteriorPair
namespace GeneralMultibrot.ActualAKLSModelRotation
set_option maxHeartbeats 3000000

theorem orbitPoint_rotation {d:ℕ}(hd:2≤d){ω:ℂ}(hω:ω^(d-1)=1)(c z:ℂ)(m:ℕ):
    orbitPoint d (ω*c) (ω*z) m=ω*orbitPoint d c z m:=
  rotation_iterate (by omega:d≥1) hω c z m

theorem multiplier_rotation {d:ℕ}(hd:2≤d){ω:ℂ}(hω:ω^(d-1)=1)(c z:ℂ)(n:ℕ):
    cycleMultiplier d (ω*c) (ω*z) n=cycleMultiplier d c z n:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [cycleMultiplier_succ,cycleMultiplier_succ,ih,orbitPoint_rotation hd hω,mul_pow,hω,one_mul]

theorem actual_repellingInfinite_rotation {d:ℕ}(hd:2≤d){ω:ℂ}(hω:ω^(d-1)=1)
    {c:ℂ}(hc:c∈RepellingInfinite d):ω*c∈RepellingInfinite d:=by
  have hωN:‖ω‖=1:=Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have hω0:ω≠0:=norm_ne_zero_iff.1 (hωN.trans_ne one_ne_zero)
  refine ⟨(mem_multibrotSet_rotation_iff hd hω c).2 hc.1,?_,?_⟩
  · intro w m hw
    let z:=w/ω
    have he:ω*z=w:=by dsimp [z];rw [mul_comm,div_mul_cancel₀ _ hω0]
    have hFix:orbitPoint d c z m=z:=mul_left_cancel₀ hω0 (by
      rw [←orbitPoint_rotation hd hω,he,hw.2])
    rw [←he,multiplier_rotation hd hω]
    exact hc.2.1 z m ⟨hw.1,hFix⟩
  · intro i j h
    rw [criticalOrbit_rotation hd hω,criticalOrbit_rotation hd hω] at h
    exact hc.2.2 (mul_left_cancel₀ hω0 h)

theorem actual_green_rotation {d:ℕ}(hd:2≤d){ω:ℂ}(hω:ω^(d-1)=1)(c z:ℂ):
    greenPotential d (ω*c) (ω*z)=greenPotential d c z:=by
  have hωN:‖ω‖=1:=Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have he:greenApprox d (ω*c) (ω*z)=greenApprox d c z:=by
    funext j
    unfold greenApprox logPlus
    rw [show (criticalIter d (ω*c))^[j] (ω*z)=ω*(criticalIter d c)^[j] z from orbitPoint_rotation hd hω c z j,norm_mul,hωN,one_mul]
  unfold greenPotential
  rw [he]

theorem actual_filled_rotation_iff {d:ℕ}(hd:2≤d){ω:ℂ}(hω:ω^(d-1)=1)(c z:ℂ):
    ω*z∈filledJuliaSet d (ω*c)↔z∈filledJuliaSet d c:=by
  constructor
  · intro h
    by_contra hn
    have he:=greenPotential_zero_of_mem_filled hd h
    rw [actual_green_rotation hd hω] at he
    exact (greenPotential_pos_of_not_mem_filled hd hn).ne' he
  · intro h
    by_contra hn
    have he:=greenPotential_pos_of_not_mem_filled hd hn
    rw [actual_green_rotation hd hω,greenPotential_zero_of_mem_filled hd h] at he
    exact lt_irrefl _ he

theorem actual_globalPhi_model_rotation {d:ℕ}(hd:2≤d){ω:ℂ}(hω:ω^(d-1)=1)
    {c z:ℂ}(hc:c∈multibrotSet d)(hz:z∉filledJuliaSet d c):
    globalPhi d hd (ω*c) (ω*z)=ω*globalPhi d hd c z:=by
  let C:=globalChart d hd
  let U:=(filledJuliaSet d c)ᶜ
  let f:=globalPhi d hd c
  let F:=globalPhi d hd (ω*c)
  let g:ℂ→ℂ:=fun v=>F (ω*v)
  let R:ℂ→ℂ:=fun v=>g v/(ω*f v)
  have hωN:‖ω‖=1:=Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have hω0:ω≠0:=norm_ne_zero_iff.1 (hωN.trans_ne one_ne_zero)
  have hc':ω*c∈multibrotSet d:=(mem_multibrotSet_rotation_iff hd hω c).2 hc
  have hUo:IsOpen U:=(isClosed_filledJuliaSet hd c).isOpen_compl
  have hdom(v:ℂ)(hv:v∈U):(c,v)∈dynamicalDomain d:=by
    change greenPotential d c 0<greenPotential d c v
    rw [greenPotential_zero_of_mem hd hc]
    exact greenPotential_pos_of_not_mem_filled hd hv
  have hdom'(v:ℂ)(hv:v∈U):(ω*c,ω*v)∈dynamicalDomain d:=by
    change greenPotential d (ω*c) 0<greenPotential d (ω*c) (ω*v)
    rw [greenPotential_zero_of_mem hd hc',actual_green_rotation hd hω]
    exact greenPotential_pos_of_not_mem_filled hd hv
  have hf:DifferentiableOn ℂ f U:=(differentiableOn_globalPhi d hd c).mono (fun v hv=>hdom v hv)
  have hg:DifferentiableOn ℂ g U:=(differentiableOn_globalPhi d hd (ω*c)).comp
    ((differentiableOn_const ω).mul differentiableOn_id) (fun v hv=>hdom' v hv)
  have hf0(v:ℂ)(hv:v∈U):f v≠0:=norm_ne_zero_iff.1 (by
    rw [show ‖f v‖=Real.exp (greenPotential d c v) from C.phi_norm _ (hdom v hv)]
    exact (Real.exp_pos _).ne')
  have hR:DifferentiableOn ℂ R U:=hg.div ((differentiableOn_const ω).mul hf)
    (fun v hv=>mul_ne_zero hω0 (hf0 v hv))
  have hN(v:ℂ)(hv:v∈U):‖R v‖=1:=by
    change ‖F (ω*v)/(ω*f v)‖=1
    rw [norm_div,norm_mul,hωN,one_mul,show ‖F (ω*v)‖=Real.exp (greenPotential d (ω*c) (ω*v))
      from C.phi_norm _ (hdom' v hv),actual_green_rotation hd hω,
      show ‖f v‖=Real.exp (greenPotential d c v) from C.phi_norm _ (hdom v hv),
      div_self (Real.exp_pos _).ne']
  have hMax:IsMaxOn (norm∘R) U z:=fun v hv=>by
    change ‖R v‖≤‖R z‖
    rw [hN v hv,hN z hz]
  have hC:=Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (filledJuliaSet_compl_connected hd c).isPreconnected hUo hR hz hMax
  have hF:Tendsto (fun v:ℂ=>F (ω*v)/(ω*v)) (cobounded ℂ) (𝓝 1):=
    (global_ratio_normalization d hd (ω*c)).comp
      (tendsto_homeomorph_cobounded (Homeomorph.mulLeft₀ ω hω0))
  have hfL:Tendsto (fun v:ℂ=>f v/v) (cobounded ℂ) (𝓝 1):=global_ratio_normalization d hd c
  have hUev:∀ᶠ v:ℂ in cobounded ℂ,v∈U:=by
    obtain ⟨B,hB⟩:=(isCompact_filledJuliaSet hd c).isBounded.subset_ball (0:ℂ)
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop B] with v hv
    exact fun he=>not_lt_of_ge hv (mem_ball_zero_iff.1 (hB he))
  have hRlim:Tendsto R (cobounded ℂ) (𝓝 1):=by
    have h:=hF.div hfL one_ne_zero
    rw [div_one] at h
    apply h.congr'
    filter_upwards [eventually_ne_zero_cobounded,hUev] with v hv hvU
    change (F (ω*v)/(ω*v))/(f v/v)=F (ω*v)/(ω*f v)
    field_simp [hv,hω0,hf0 v hvU]
  have hRc:Tendsto R (cobounded ℂ) (𝓝 (R z)):=
    tendsto_const_nhds.congr' (hUev.mono fun v hv=>(hC hv).symm)
  have he:R z=1:=tendsto_nhds_unique hRc hRlim
  change F (ω*z)/(ω*f z)=1 at he
  exact (div_eq_iff (mul_ne_zero hω0 (hf0 z hz))).1 he |>.trans (one_mul _)

/-- True dynamic external ray covariance under the same degree symmetry. -/
theorem actual_model_ray_rotation {d:ℕ}(hd:2≤d){ω:ℂ}(hω:ω^(d-1)=1)
    {c u:ℂ}(hc:c∈multibrotSet d)(hu:‖u‖=1){t:ℝ}(ht:0<t):
    rayPt (fun p=>globalChi d hd p.1 p.2) (ω*c) (ω*u) t=
      ω*rayPt (fun p=>globalChi d hd p.1 p.2) c u t:=by
  let C:=globalChart d hd
  let z:=rayPt (fun p=>globalChi d hd p.1 p.2) c u t
  let y:=rayPt (fun p=>globalChi d hd p.1 p.2) (ω*c) (ω*u) t
  have hc':ω*c∈multibrotSet d:=(mem_multibrotSet_rotation_iff hd hω c).2 hc
  have hωN:‖ω‖=1:=Complex.norm_eq_one_of_pow_eq_one hω (by omega)
  have hu':‖ω*u‖=1:=by rw [norm_mul,hωN,hu,mul_one]
  have hzOut:z∉filledJuliaSet d c:=ray_not_mem_filledJulia hd C hc hu ht
  have hDom:(ω*c,ω*z)∈dynamicalDomain d:=by
    change greenPotential d (ω*c) 0<greenPotential d (ω*c) (ω*z)
    rw [greenPotential_zero_of_mem hd hc',actual_green_rotation hd hω,show greenPotential d c z=t from ray_green hd C hc hu ht]
    exact ht
  have hyDom:(ω*c,y)∈dynamicalDomain d:=ray_domain hd C hc' hu' ht
  have he:globalPhi d hd (ω*c) y=globalPhi d hd (ω*c) (ω*z):=by
    rw [actual_globalPhi_model_rotation hd hω hc hzOut]
    change globalPhi d hd (ω*c) (rayPt _ (ω*c) (ω*u) t)=ω*globalPhi d hd c (rayPt _ c u t)
    rw [ray_phi hd C hc' hu' ht,ray_phi hd C hc hu ht]
    ring
  calc y=globalChi d hd (ω*c) (globalPhi d hd (ω*c) y):=(C.chi_phi _ hyDom).symm
       _=globalChi d hd (ω*c) (globalPhi d hd (ω*c) (ω*z)):=congrArg _ he
       _=ω*z:=C.chi_phi _ hDom

end GeneralMultibrot.ActualAKLSModelRotation
