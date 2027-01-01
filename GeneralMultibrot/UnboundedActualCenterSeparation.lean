/- Actual degree-d center cusp separation after h full returns. The
source bound 2^h log 2 is exactly d^h log 2. The actual orbit and all
covers are specialized from the verified center phase dynamics. -/
module
public import GeneralMultibrot.UnboundedActualCenterWind

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPLYNetLoop (S₀ Sh Sh_norm)
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.CenterPhaseJordan
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.UnboundedActualCenterSeparation
set_option maxHeartbeats 2500000

/-- True nontriviality of the orbit puncture set at every center of
exact period at least two. -/
lemma centerMarks_nontrivial {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (hp2le:2≤p):(centerMarks d c).Nontrivial:=by
  refine ⟨0,⟨0,by simp [orbitPoint]⟩,orbitPoint d c 0 1,⟨1,rfl⟩,?_⟩
  intro e
  have h:=center_actual_phase_distinct hd hc (i:=0) (j:=1) (by omega) (by omega) (by omega)
  apply h
  congr 1

/-- Cusp separation from a true marked phase subdisk to the deep spoke
set of another phase, in the actual punctured preimage domain. -/
theorem actual_center_deep_spoke_separation {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (hp2le:2≤p) (G:MarkedPhaseFamily d p c) {i j:ℕ} (hi:i<p) (hj:j<p)
    {C:ℝ} (hC:1≤C)
    (hInj:∀ b∈S₀,∀ P:ℂ→ℂ,Univ (centerMarks d c)ᶜ P→P 0=G.H j b→InjOn P (ball 0 (1/(4*C))))
    (h:ℕ) {P:ℂ→ℂ} (hP:Univ (((criticalIter d c)^[h*p])⁻¹' centerMarks d c)ᶜ P)
    {z b:ℂ} (hz:z∈G.H i '' ball 0 (1/2)) (hb:b∈Sh (d^h)) {S:ℝ}
    (hNear:Near P S z (G.H j b)) :
    (d:ℝ)^h*Real.log 2≤4*π*C*Real.exp S:=by
  obtain ⟨b₁,hb₁,rfl⟩:=hz
  obtain ⟨u,v,hu,hv,hPu,hPv,hdist⟩:=hNear
  have hb₁n:=mem_ball_zero_iff.mp hb₁
  let m:ℕ:=d^h
  have hm:0<m:=by dsimp [m];positivity
  have hC0:0<C:=by linarith
  have hπ:=Real.pi_pos
  have hb0:b₁≠0:=by
    intro hb0
    have h1:=hP.maps (mem_ball1.mpr hu)
    have hc0 := G.chart i hi.le
    obtain ⟨Ci,hCi⟩:=hc0
    rw [hPu,hb0,hCi,Ci.base] at h1
    apply h1
    change (criticalIter d c)^[h*p] ((criticalIter d c)^[i] 0)∈centerMarks d c
    exact ⟨h*p+i,by simp [orbitPoint,Function.iterate_add_apply]⟩
  obtain ⟨Ci,hCi⟩:=G.chart i hi.le
  let e:=orbitPoint d c 0 i
  have he:e∈centerMarks d c:=⟨i,rfl⟩
  obtain ⟨q,hq⟩:=UnboundedPunctureCharts.actual_cuspChart _ (centerMarks_finite hc) (centerMarks_nontrivial hd hc hp2le) _ he
  have hgdiff:DifferentiableOn ℂ (G.H i) (ball 0 1):=hCi.symm ▸ Ci.holo
  have hgzero:G.H i 0=e:=by rw [hCi];exact Ci.base
  obtain ⟨Fc,c1,c2,c3,c4,_,c6,_⟩:=hq.compare he hgdiff hgzero
    (fun x hx hx0=>actual_phase_chart_avoids_marks_except_center hd hc G hi x (ball_subset_closedBall hx) hx0)
  let x:=b₁^m
  have hx1:‖x‖≤(1/2:ℝ)^m:=by dsimp [x];rw [norm_pow];gcongr
  have hx1':‖x‖<1:=hx1.trans_lt (pow_lt_one₀ (by norm_num) (by norm_num) hm.ne')
  have hx0:x≠0:=pow_ne_zero _ hb0
  let t:=Fc x
  have ht0:t≠0:=c3 _ (mem_ball1.mpr hx1') hx0
  have htn:‖t‖≤(1/2:ℝ)^m:=(c6 _ (mem_ball1.mpr hx1')).trans hx1
  let y₁:ℂ:= -log t
  have hy₁e:exp (-y₁)=t:=by dsimp [y₁];rw [neg_neg,exp_log ht0]
  have hy₁r:(m:ℝ)*Real.log 2≤y₁.re:=by
    dsimp [y₁];rw [log_re]
    have e:=Real.log_le_log (norm_pos_iff.mpr ht0) htn
    rw [Real.log_pow,one_div,Real.log_inv] at e
    push_cast at e;linarith
  have hl2:=Real.log_pos (one_lt_two (α:=ℝ))
  have hy₁0:0<y₁.re:=lt_of_lt_of_le (by positivity) hy₁r
  let Q:ℂ→ℂ:=fun z=>(iteratedPolynomial d c (h*p)).eval (P z)
  have hq1:Q u=q (exp (-hp y₁ 0)):=by
    unfold Q
    rw [iteratedPolynomial_eval,hPu,actual_phase_power_return hd hc G hi h (by linarith),hp_zero,hy₁e]
    exact (c4 x (mem_ball1.mpr hx1')).symm
  obtain ⟨T,k1,k2,k3,k4,k5⟩:=transfer (actual_iterate_univ hd hc (h*p) hP) (hq.univ hy₁0)
    hu (b:=0) (by simp) hq1.symm
  have hv':‖T v‖<1:=mem_ball1.mp (k2 (mem_ball1.mpr hv))
  have hd':dd 0 (T v)≤S:=by rw [←k4,k5 _ _ hu hv];exact hdist
  set y₂:=hp y₁ (T v) with hy₂
  have hy₂0:0<y₂.re:=hp_re hy₁0 hv'
  have hp2:q (exp (-y₂))=G.H j (b^m):=by
    dsimp [y₂]
    rw [k3 v hv,iteratedPolynomial_eval,hPv,actual_phase_power_return hd hc G hj h (Sh_norm hm hb).1]
  have hinj:=hInj (b^m) hb _ (hq.univ hy₂0) (by simp only [hp_zero];exact hp2)
  have hy₂b:y₂.re≤4*π*C:=by
    set y₃:=y₂+2*π*I with hy₃
    have hy₃r:y₃.re=y₂.re:=by simp [y₃]
    have hy₃0:0<y₃.re:=hy₃r ▸ hy₂0
    have hlt:=hpi_lt hy₂0 hy₃0
    have hne:hpi y₂ y₃≠0:=by
      rw [hpi]
      refine div_ne_zero ?_ (hpi_den hy₂0 hy₃0)
      dsimp [y₃];rw [add_sub_cancel_left];exact two_pi_I_ne_zero
    have hge:1/(4*C)≤‖hpi y₂ y₃‖:=by
      by_contra! h
      apply hne
      refine hinj (mem_ball_zero_iff.mpr h) (mem_ball_self (by positivity)) ?_
      simp only [hp_hpi hy₂0 hy₃0,hp_zero]
      rw [hy₃,neg_add,exp_add,exp_neg (2*π*I),exp_two_pi_mul_I,inv_one,mul_one]
    have h1:‖hpi y₂ y₃‖≤2*π/(2*y₂.re):=by
      rw [hpi,hy₃,norm_div,add_sub_cancel_left]
      have e:‖(2*π*I:ℂ)‖=2*π:=by simp [abs_of_pos hπ]
      rw [e]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ((le_of_eq ?_).trans (re_le_norm _))
      simp;ring
    have h2:=hge.trans h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
    linarith
  have hE:y₁.re≤y₂.re*Pick.E (T v):=by
    have h1:y₁.re*(1-‖T v‖)/(1+‖T v‖)≤y₂.re:=by
      have h2:=normSq_pos.mpr (one_sub_ne hv')
      have h3:y₂.re=y₁.re*(1-‖T v‖^2)/normSq (1-T v):=by
        rw [hy₂,hp,div_re,←add_div,Complex.sq_norm,normSq_apply (T v)]
        congr 1
        simp only [add_re,add_im,mul_re,mul_im,conj_re,conj_im,sub_re,sub_im,one_re,one_im]
        ring
      have h4:normSq (1-T v)≤(1+‖T v‖)^2:=by
        rw [normSq_eq_norm_sq]
        have :=norm_sub_le 1 (T v);rw [norm_one] at this;gcongr
      have h5:=norm_nonneg (T v)
      rw [h3,div_le_div_iff₀ (by positivity) h2]
      calc y₁.re*(1-‖T v‖)*normSq (1-T v)≤y₁.re*(1-‖T v‖)*(1+‖T v‖)^2:=by
            have :0≤1-‖T v‖:=by linarith
            gcongr
        _=_:=by ring
    have h5:=norm_nonneg (T v)
    have h6:0<1-‖T v‖:=by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [Pick.E,←mul_div_assoc,le_div_iff₀ h6]
    exact h1
  have hES:Pick.E (T v)≤Real.exp S:=by rw [←exp_dd_zero hv'];exact Real.exp_le_exp.mpr hd'
  have hE0:=Pick.E_pos hv'
  change (d:ℝ)^h*Real.log 2≤_
  rw [←Nat.cast_pow,←show m=d^h from rfl]
  calc _≤y₁.re:=hy₁r
    _≤y₂.re*Pick.E (T v):=hE
    _≤_:=by gcongr

end GeneralMultibrot.UnboundedActualCenterSeparation
