/- Physical admissible-point room for every degree, from actual Green
potential bounds, critical orbit marks, and genuine phase charts.
The uniform neighboring-mark radius estimate is an explicit input. -/
module
public import GeneralMultibrot.UnboundedShortenPacking
public import GeneralMultibrot.UnboundedKoebeGrowth
public import GeneralMultibrot.CenterPhaseDynamics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
open GeneralMultibrot.UnboundedFiniteOrbitArea GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 1600000
set_option linter.concreteInstances false

lemma norm_le_of_actual_green {d:ℕ}(hd:2≤d){c z:ℂ}(hc:c∈multibrotSet d)
    {A:ℝ}(h:greenPotential d c z≤A):‖z‖≤3*Real.exp A:=by
  have hcn:‖c‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd hc)
  have hlog:Real.log (1+‖c‖)≤Real.log 3:=Real.log_le_log (by positivity) (by linarith)
  have he:logPlus z≤A+Real.log 3:=by
    have hh:logPlus z-greenPotential d c z≤Real.log (1+‖c‖):=
      (le_abs_self _).trans (greenPotential_error d hd c z)
    linarith
  unfold logPlus at he
  have hl:=Real.exp_le_exp.2 he
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)),Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<3)] at hl
  exact (le_max_right _ _).trans (by linarith)

lemma actual_center_exists_big {d n:ℕ}(hd:2≤d)(hn:2≤n){c:ℂ}(hc:IsCenter d c n):
    ∃ j<n,1/2≤‖orbitPoint d c 0 j‖:=by
  let w:=orbitPoint d c 0
  let f:=criticalIter d c
  have hn0:0<n:=by omega
  have hPer:f^[n] 0=0:=hc.periodic.2
  have hw0:w 0=0:=rfl
  have hw1:w 1=c:=by
    change criticalIter d c 0=c
    simp [criticalIter,zero_pow (show d≠0 by omega)]
  have hc0:c≠0:=by
    intro he
    have h:False := by
      have hp:IsPeriodicPt f 1 0:=by
        change f^[1] 0=0
        rwa [Function.iterate_one,show f 0=c from hw1]
      have hm:=IsPeriodicPt.minimalPeriod_le one_pos hp
      rw [hc.2] at hm
      omega
    exact h.elim
  obtain ⟨j,hj,hmax⟩:=(Finset.range n).exists_max_image (norm ∘ w) ⟨0,Finset.mem_range.2 hn0⟩
  have hjn:j<n:=Finset.mem_range.1 hj
  let R:=‖w j‖
  have hR:∀ i<n,‖w i‖≤R:=fun i hi=>hmax _ (Finset.mem_range.2 hi)
  have hRpos:0<R:=(norm_pos_iff.2 hc0).trans_le (by simpa [hw1] using hR 1 (by omega))
  have hj0:0<j:=Nat.pos_of_ne_zero (by intro he;subst j;dsimp [R] at hRpos;rw [hw0,norm_zero] at hRpos;exact (lt_irrefl _) hRpos)
  have hcn:‖c‖≤R^d:=by
    have he:f (w (n-1))=0:=by
      change f (f^[n-1] 0)=0
      rw [←Function.iterate_succ_apply' f (n-1) 0,show (n-1).succ=n by omega,hPer]
    have hCe:c= -(w (n-1))^d:=by
      change (w (n-1))^d+c=0 at he
      linear_combination he
    rw [hCe,norm_neg,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR _ (by omega)) _
  have hjEq:w j=f (w (j-1)):=by
    calc w j=w ((j-1)+1):=congrArg w (by omega)
      _=f (w (j-1)):=orbitPoint_succ d c 0 (j-1)
  have hRle:R≤R^d+‖c‖:=by
    change ‖w j‖≤_
    rw [hjEq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]
    exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg (w (j-1))) (hR (j-1) (by omega)) d) _
  refine ⟨j,hjn,?_⟩
  change 1/2≤R
  by_contra! hRlt
  have hp:R^d≤R^2:=pow_le_pow_of_le_one hRpos.le (by linarith) hd
  have hRle':R≤2*R^2:=by linarith
  nlinarith

/-- Koebe quarter lower bound from an omitted point in a marked
phase chart. -/
lemma actual_quarter_omitted {B:ℂ→ℂ}(hB:DifferentiableOn ℂ B (ball 0 1))
    (hi:InjOn B (ball 0 1)){r:ℝ}(hr:0<r)(hr1:r≤1){z:ℂ}
    (hz:∀ b,‖b‖<r→B b≠z):
    r*‖deriv B 0‖/4≤‖z-B 0‖:=by
  by_contra! h
  have hs:ball (0:ℂ) r⊆ball 0 1:=ball_subset_ball hr1
  obtain ⟨b,hb,hEq⟩:=KoebeQuarter.quarter' hr (hB.mono hs) (hi.mono hs) (mem_ball_iff_norm.2 h)
  exact hz b (mem_ball_zero_iff.1 hb) hEq

lemma phase_omits_other_mark {d n:ℕ}(hd:2≤d){c:ℂ}(hc:IsCenter d c n)
    (G:MarkedPhaseFamily d n c){j l:ℕ}(hj:j<n)(hl:l<n)(hjl:j≠l)
    {b:ℂ}(hb:‖b‖<1):
    G.H j b≠orbitPoint d c 0 l:=by
  intro he
  obtain ⟨B,hB⟩:=G.chart j hj.le
  have hm:B.H b∈fatouComponent d c ((criticalIter d c)^[j] 0):=B.bijInner.mapsTo (mem_ball_zero_iff.2 hb)
  rw [←hB,he] at hm
  exact center_actual_phase_distinct hd hc hj hl hjl (connectedComponentIn_eq hm)

/-- All admissible points in an actual punctured-plane chart have
uniform room in a metric 2-neighborhood, for all d,n. -/
theorem actual_shorten_room {d:ℕ}(hd:2≤d)(C:ℝ)(hC:1≤C):
    letI:DynamicsDegree:=⟨d,hd⟩
    ∃ C₀:ℝ,1≤C₀ ∧ ∀ n:ℕ,2≤n→∀ c:ℂ,∀ hc:IsCenter d c n,
      ∀ G:MarkedPhaseFamily d n c,
      (∀ j<n,∃ l<n,l≠j∧‖orbitPoint d c 0 l-orbitPoint d c 0 j‖≤C*‖deriv (G.H j) 0‖)→
      ∀ p:ℍ→ℂ,Hol p→(∀ z,∀ j<n,p z≠orbitPoint d c 0 j)→
      ∀ z z':ℍ,greenPotential d c (p z')≤1→
      (∀ j<n,∀ b:ℂ,‖b‖<1→G.H j b=p z'→(1:ℝ)/2≤‖b‖)→dist z z'≤2→
      greenPotential d c (p z)≤C₀∧
      ∀ j<n,∀ b:ℂ,‖b‖<1→G.H j b=p z→Real.exp (-C₀)≤‖b‖:=by
  letI:DynamicsDegree:=⟨d,hd⟩
  obtain ⟨S₁,hS₁⟩:=schottkyH schottky (6*Real.exp 1) (r:=2) (R:=3) (by norm_num)
  obtain ⟨S₂,hS₂⟩:=schottkyH schottky (8*C) (r:=2) (R:=3) (by norm_num)
  let A₁:=max S₁ 1
  let A₂:=max S₂ 1
  have hA₁:1≤A₁:=le_max_right _ _
  have hA₂:1≤A₂:=le_max_right _ _
  have hl1:0≤Real.log (3*A₁):=Real.log_nonneg (by linarith)
  have hl2:0≤Real.log (16*A₂):=Real.log_nonneg (by linarith)
  have hl3:0≤Real.log 3:=Real.log_nonneg (by norm_num)
  let C₀:=1+Real.log (3*A₁)+Real.log 3+Real.log (16*A₂)
  refine ⟨C₀,by dsimp [C₀];linarith,?_⟩
  intro n hn c hc G hSep p hp hAvoid z z' hGr hAdm hzz
  let w:=orbitPoint d c 0
  have hM:=hc.mem_multibrotSet
  have hcB:‖c‖≤2:=mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall hd hM)
  have hwB:∀ i,‖w i‖≤3:=by
    intro j
    have hwf:w j∈filledJuliaSet d c:=interior_subset (center_orbit_interior hd hc.periodic.1 hc.periodic.2 j)
    have hG:=greenPotential_zero_of_mem_filled hd hwf
    simpa using norm_le_of_actual_green hd hM (A:=0) hG.le
  constructor
  · obtain ⟨l,hl,hBig⟩:=actual_center_exists_big hd hn hc
    have hBig':1/2≤‖w l‖:=hBig
    have hwl:0<‖w l‖:=by linarith
    have hwl':w l≠0:=norm_pos_iff.1 hwl
    have h1:=hS₁ (fun v=>p v/w l) (hp.post (g:=fun a=>a/w l) fun _=>by fun_prop) z' z
      (fun v _=>⟨div_ne_zero (by simpa [w] using hAvoid v 0 (by omega)) hwl',fun h=>hAvoid v l hl ((div_eq_one_iff_eq hwl').1 h)⟩)
      hzz (by rw [norm_div,div_le_iff₀ hwl];nlinarith [norm_le_of_actual_green hd hM hGr,Real.exp_pos 1])
    rw [norm_div,div_le_iff₀ hwl] at h1
    have h2:‖p z‖≤3*A₁:=h1.trans (by dsimp [A₁]; nlinarith [hwB l,le_max_left S₁ 1,hA₁])
    have h3:logPlus (p z)≤Real.log (3*A₁):=Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le (by linarith) h2)
    have h4:Real.log (1+‖c‖)≤Real.log 3:=Real.log_le_log (by positivity) (by linarith)
    have h5:greenPotential d c (p z)-logPlus (p z)≤Real.log (1+‖c‖):=by
      have hh:-(logPlus (p z)-greenPotential d c (p z))≤Real.log (1+‖c‖):=(neg_le_abs _).trans (greenPotential_error d hd c _)
      linarith
    dsimp [C₀];linarith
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
        (z:=p z') (fun a ha he=>by have :=hAdm j hj a (by linarith) he;linarith)
      rw [hB0] at hh
      dsimp [r];linarith
    have hwl:0<‖w l-w j‖:=by linarith
    have hne:∀ v,p v-w j≠0:=fun v h=>hAvoid v j hj (sub_eq_zero.1 h)
    have hhol:Hol fun v=>(w l-w j)/(p v-w j):=
      hp.post (g:=fun a=>(w l-w j)/(a-w j)) fun v=>(differentiableAt_const _).div
        (differentiableAt_id.sub (differentiableAt_const _)) (hne v)
    have h3:=hS₂ (fun v=>(w l-w j)/(p v-w j)) hhol z' z
      (fun v _=>⟨div_ne_zero (norm_pos_iff.1 hwl) (hne v),fun h=>hAvoid v l hl
        (by rw [div_eq_one_iff_eq (hne v)] at h;linear_combination -h)⟩)
      hzz (by rw [norm_div,div_le_iff₀ (by linarith)];dsimp [r,w] at *;nlinarith)
    have h4:0<‖p z-w j‖:=norm_pos_iff.2 (hne z)
    rw [norm_div,div_le_iff₀ h4] at h3
    have h5:‖p z-w j‖≤r*‖b‖/(1-‖b‖)^2:=by
      have hh:=UnboundedKoebeGrowth.growth hBd hBi hb
      simpa [hbz,hB0,r] using hh
    have h6:1/(16*A₂)≤‖b‖:=by
      by_contra! h7
      have h8:‖b‖<1/16:=h7.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
      have h9:r*‖b‖/(1-‖b‖)^2≤4*(r*‖b‖):=by
        rw [div_le_iff₀ (by nlinarith)]
        have h10:1/4≤(1-‖b‖)^2:=by nlinarith
        have:=mul_le_mul_of_nonneg_left h10 (mul_nonneg hr0.le (norm_nonneg b))
        linarith
      rw [lt_div_iff₀ (by positivity)] at h7
      have h10:‖w l-w j‖≤A₂*(4*(r*‖b‖)):=
        h3.trans (mul_le_mul (le_max_left _ _) (h5.trans h9) h4.le (by linarith))
      nlinarith
    refine le_trans ?_ h6
    calc _≤Real.exp (-Real.log (16*A₂)):=Real.exp_le_exp.2 (by dsimp [C₀];linarith)
      _=_:=by rw [Real.exp_neg,Real.exp_log (by positivity),one_div]

end GeneralMultibrot.UnboundedShorten
