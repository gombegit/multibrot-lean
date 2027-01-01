/- Actual Green and cusp heights on a hyperbolic geodesic joining the
ends of a genuine physical admissible path. Constants are uniform
over every center of fixed degree and neighboring-mark spacing. -/
module
public import GeneralMultibrot.UnboundedShortenGrowthP
public import GeneralMultibrot.UnboundedActualShortenRoom
public import GeneralMultibrot.UnboundedActualPairPath
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real UpperHalfPlane ENNReal
open GeneralMultibrot.UnboundedFiniteOrbitArea GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.UnboundedDelaySchottky
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
open GeneralMultibrot.UnboundedActualPairPath
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 2600000

theorem actual_room_far {d:ℕ} (hd:2≤d) (C:ℝ) (hC:1≤C):
    letI:DynamicsDegree:=⟨d,hd⟩
    ∃A E:ℝ,1≤A∧1≤E∧∀ n:ℕ,2≤n→∀ c:ℂ,∀ hc:IsCenter d c n,
      ∀ G:MarkedPhaseFamily d n c,
      (∀ j<n,∃ l<n,l≠j∧‖orbitPoint d c 0 l-orbitPoint d c 0 j‖≤C*‖deriv (G.H j) 0‖)→
      ∀ p:ℍ→ℂ,Hol p→(∀ z,∀ j<n,p z≠orbitPoint d c 0 j)→
      ∀ (N:ℕ) (z z':ℍ),PhysicalAdmissible d n c G (p z')→dist z z'≤N→
      greenPotential d c (p z)≤E*A^N∧
      ∀ j<n,∀ b:ℂ,‖b‖<1→G.H j b=p z→Real.exp (-(E*A^N))≤‖b‖:=by
  letI:DynamicsDegree:=⟨d,hd⟩
  obtain ⟨A,hA,hgr⟩:=halfplane_growthP (Deg:=inferInstance)
  have hA1:∀N:ℕ,1≤A^N:=fun _=>one_le_pow₀ hA
  have hl3:0≤Real.log 3:=Real.log_nonneg (by norm_num)
  have hl16:0≤Real.log 16:=Real.log_nonneg (by norm_num)
  have h6:1≤6*Real.exp 1:=by nlinarith [Real.one_le_exp_iff.2 (show 0≤(1:ℝ) by norm_num)]
  have h8:1≤8*C:=by linarith
  have hl6:0≤Real.log (6*Real.exp 1):=Real.log_nonneg h6
  have hl8:0≤Real.log (8*C):=Real.log_nonneg h8
  let E:=1+(1+Real.log (6*Real.exp 1))+(1+Real.log (8*C))+2*Real.log 3+Real.log 16
  refine ⟨A,E,hA,by dsimp [E];linarith,?_⟩
  intro n hn c hc G hSep p hp hAvoid N z z' hadm hzz
  let w:=orbitPoint d c 0
  have hM:=hc.mem_multibrotSet
  have hcB:‖c‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd hM)
  have hwB:∀ i,‖w i‖≤3:=by
    intro j
    have hwf:w j∈filledJuliaSet d c:=interior_subset (center_orbit_interior hd hc.periodic.1 hc.periodic.2 j)
    have hG:=greenPotential_zero_of_mem_filled hd hwf
    simpa using norm_le_of_actual_green hd hM (A:=0) hG.le
  have hPc:∀v,p v≠0:=fun v=>by simpa [w] using hAvoid v 0 (by omega)
  constructor
  · obtain ⟨l,hl,hBig⟩:=actual_center_exists_big hd hn hc
    have hBig':1/2≤‖w l‖:=hBig
    have hwl:0<‖w l‖:=by linarith
    have hwn:w l≠0:=norm_pos_iff.1 hwl
    let g:ℍ→ℂ:=fun v=>p v/w l
    have hg:Hol g:=hp.post (g:=fun a=>a/w l) (fun _=>by fun_prop)
    have hgn:∀v,g v≠0∧g v≠1:=fun v=>⟨div_ne_zero (hPc v) hwn,fun h=>hAvoid v l hl ((div_eq_one_iff_eq hwn).1 h)⟩
    have hBg:‖g z'‖≤6*Real.exp 1:=by
      dsimp [g];rw [norm_div,div_le_iff₀ hwl]
      nlinarith [norm_le_of_actual_green hd hM hadm.1,Real.exp_pos 1]
    have hgP:= (hgr g hg hgn N z z' hzz).trans
      (mul_le_mul_of_nonneg_left (P_le_norm_bound (hgn z').1 h6 hBg) (by positivity))
    have hq:logPlus (p z)≤P (g z)+Real.log 3:=by
      have he:‖p z‖=‖g z‖*‖w l‖:=by dsimp [g];rw [norm_div,div_mul_cancel₀ _ hwl.ne']
      have hB:logPlus (p z)≤Real.log (max 1 ‖g z‖)+Real.log 3:=by
        unfold logPlus
        rw [←Real.log_mul (by positivity) (by norm_num)]
        apply Real.log_le_log (by positivity)
        refine max_le (by linarith [le_max_left 1 ‖g z‖]) ?_
        rw [he];exact mul_le_mul (le_max_right _ _) (hwB l) (norm_nonneg _) (by positivity)
      have hP:Real.log (max 1 ‖g z‖)≤P (g z):=by
        unfold P
        by_cases hg1:‖g z‖≤1
        · rw [max_eq_left hg1,Real.log_one];positivity
        · rw [max_eq_right (le_of_not_ge hg1)];linarith [le_max_right 0 (Real.log ‖g z‖)]
      linarith
    have hG:greenPotential d c (p z)≤logPlus (p z)+Real.log 3:=by
      have hErr:=greenPotential_error d hd c (p z)
      have hlog:Real.log (1+‖c‖)≤Real.log 3:=Real.log_le_log (by positivity) (by linarith)
      linarith [neg_le_abs (logPlus (p z)-greenPotential d c (p z))]
    dsimp [E]
    nlinarith [hA1 N,mul_nonneg hl3 (sub_nonneg.2 (hA1 N)),mul_nonneg (by linarith:0≤1+Real.log (8*C)+Real.log 16) (show 0≤A^N by positivity)]
  · intro j hj b hb hbz
    obtain ⟨l,hl,hlj,hsep⟩:=hSep j hj
    obtain ⟨B,hB⟩:=G.chart j hj.le
    have hBd:DifferentiableOn ℂ (G.H j) (ball 0 1):=hB.symm ▸ B.holo
    have hBi:InjOn (G.H j) (ball 0 1):=hB.symm ▸ B.bijInner.injOn
    have hB0:G.H j 0=w j:=hB.symm ▸ B.base
    let r:=‖deriv (G.H j) 0‖
    have hr0:0<r:=norm_pos_iff.2 (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hBd hBi (mem_ball_self one_pos))
    have h1:r/4≤‖w l-w j‖:=by
      have hh:=actual_quarter_omitted hBd hBi one_pos le_rfl
        (z:=w l) (fun b hb=>phase_omits_other_mark hd hc G hj hl hlj.symm hb)
      simpa [hB0,r] using hh
    have h2:r/8≤‖p z'-w j‖:=by
      have hh:=actual_quarter_omitted hBd hBi (r:=1/2) (by norm_num) (by norm_num)
        (z:=p z') (fun a ha he=>by have :=hadm.2 j hj a (by linarith) he;linarith)
      rw [hB0] at hh
      dsimp [r];linarith
    have hwl:0<‖w l-w j‖:=by linarith
    have hne:∀v,p v-w j≠0:=fun v h=>hAvoid v j hj (sub_eq_zero.1 h)
    let g:ℍ→ℂ:=fun v=>(w l-w j)/(p v-w j)
    have hg:Hol g:=hp.post (g:=fun a=>(w l-w j)/(a-w j)) fun v=>(differentiableAt_const _).div
        (differentiableAt_id.sub (differentiableAt_const _)) (hne v)
    have hgn:∀v,g v≠0∧g v≠1:=fun v=>⟨div_ne_zero (norm_pos_iff.1 hwl) (hne v),fun h=>hAvoid v l hl
        (by dsimp [g] at h;rw [div_eq_one_iff_eq (hne v)] at h;linear_combination -h)⟩
    have hBg:‖g z'‖≤8*C:=by
      dsimp [g];rw [norm_div,div_le_iff₀ (by linarith)]
      dsimp [r,w] at *
      nlinarith
    have hgP:=(hgr g hg hgn N z z' hzz).trans
      (mul_le_mul_of_nonneg_left (P_le_norm_bound (hgn z').1 h8 hBg) (by positivity))
    have hb0:b≠0:=fun h=>hne z (by rw [←hbz,h,hB0,sub_self])
    have hbpos:0<‖b‖:=norm_pos_iff.2 hb0
    have hlog2:Real.log 2≤1:=by linarith [Real.log_le_sub_one_of_pos (x:=2) (by norm_num)]
    have hEa:1≤E*A^N:=one_le_mul_of_one_le_of_one_le (by dsimp [E];linarith) (hA1 N)
    rw [←Real.le_log_iff_exp_le hbpos]
    by_cases hbB:(1:ℝ)/2≤‖b‖
    · have hh:=Real.log_le_log (by norm_num:(0:ℝ)<(1/2)) hbB
      rw [one_div,Real.log_inv] at hh;linarith
    have hbb:‖b‖<1/2:=lt_of_not_ge hbB
    have h5:‖p z-w j‖≤r*‖b‖/(1-‖b‖)^2:=by
      have hh:=UnboundedKoebeGrowth.growth hBd hBi hb
      simpa [hbz,hB0,r] using hh
    have h6':‖p z-w j‖≤4*(r*‖b‖):=h5.trans (by
      rw [div_le_iff₀ (by nlinarith)]
      have h10:1/4≤(1-‖b‖)^2:=by nlinarith
      have hh:=mul_le_mul_of_nonneg_left h10 (mul_nonneg hr0.le hbpos.le)
      linarith)
    have h7:1/(16*‖b‖)≤‖g z‖:=by
      dsimp [g];rw [norm_div,div_le_div_iff₀ (by positivity) (norm_pos_iff.2 (hne z))]
      nlinarith [mul_le_mul_of_nonneg_right h1 hbpos.le]
    have h8':Real.log (1/(16*‖b‖))≤P (g z):=
      (Real.log_le_log (by positivity) h7).trans (log_le_P _)
    rw [one_div,Real.log_inv,Real.log_mul (by norm_num) hbpos.ne'] at h8'
    dsimp [E]
    nlinarith [hA1 N,mul_nonneg hl16 (sub_nonneg.2 (hA1 N)),mul_nonneg (show 0≤1+Real.log (6*Real.exp 1)+2*Real.log 3 by linarith) (show 0≤A^N by positivity)]

/-- The actual geodesic has controlled Green and internal heights,
polynomially in the original admissible path length. -/
theorem actual_geodesic_heights {d:ℕ}(hd:2≤d) (C:ℝ) (hC:1≤C):
    letI:DynamicsDegree:=⟨d,hd⟩
    ∃ H:ℝ,∃a:ℕ,1≤H∧∀ n:ℕ,2≤n→∀ c:ℂ,∀ hc:IsCenter d c n,
    ∀ G:MarkedPhaseFamily d n c,
    (∀ j<n,∃ l<n,l≠j∧‖orbitPoint d c 0 l-orbitPoint d c 0 j‖≤C*‖deriv (G.H j) 0‖)→
    ∀ p:ℍ→ℂ,Hol p→(∀ z,∀ j<n,p z≠orbitPoint d c 0 j)→
    ∀{x y:ℍ} (γ:Path x y) (ℓ:ℝ),1≤ℓ→eVariationOn γ univ≤ENNReal.ofReal ℓ→
    (∀t,PhysicalAdmissible d n c G (p (γ t)))→∀ m,dist x m+dist m y≤dist x y→
    greenPotential d c (p m)≤H*ℓ^a∧
    ∀j<n,∀b:ℂ,‖b‖<1→G.H j b=p m→Real.exp (-(H*ℓ^a))≤‖b‖:=by
  letI:DynamicsDegree:=⟨d,hd⟩
  obtain ⟨A,E,hA,hE,hroom⟩:=actual_room_far hd C hC
  obtain ⟨a,ha⟩:=exists_nat_ge (Real.log A)
  refine ⟨E*(A*32^a),a,by
    have h1:(1:ℝ)≤32^a:=one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le hE (one_le_mul_of_one_le_of_one_le hA h1),?_⟩
  intro n hn c hc G hSep p hp hAvoid x y γ ℓ hℓ hv hadm m hm
  obtain ⟨t,ht⟩:=near_geodesic γ hℓ hv hm
  have hlog:0≤Real.log (32*ℓ):=Real.log_nonneg (by linarith)
  obtain ⟨h1,h2⟩:=hroom n hn c hc G hSep p hp hAvoid ⌈Real.log (32*ℓ)⌉₊ m (γ t) (hadm t) (ht.trans (Nat.le_ceil _))
  have hA0:0<A:=by linarith
  have h3:A^⌈Real.log (32*ℓ)⌉₊≤A*32^a*ℓ^a:=by
    have h4:(⌈Real.log (32*ℓ)⌉₊:ℝ)≤Real.log (32*ℓ)+1:=(Nat.ceil_lt_add_one hlog).le
    calc A^⌈Real.log (32*ℓ)⌉₊=Real.exp (⌈Real.log (32*ℓ)⌉₊*Real.log A):=by rw [Real.exp_nat_mul,Real.exp_log hA0]
      _≤Real.exp (Real.log A+a*Real.log (32*ℓ)):=Real.exp_le_exp.2 (by nlinarith [Real.log_nonneg hA])
      _=A*32^a*ℓ^a:=by rw [Real.exp_add,Real.exp_log hA0,Real.exp_nat_mul,Real.exp_log (by positivity),mul_pow];ring
  have h5:E*A^⌈Real.log (32*ℓ)⌉₊≤E*(A*32^a)*ℓ^a:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left h3 (by linarith)
  exact ⟨h1.trans h5,fun j hj b hb hbz=>(Real.exp_le_exp.2 (by linarith)).trans (h2 j hj b hb hbz)⟩

end GeneralMultibrot.UnboundedShorten
