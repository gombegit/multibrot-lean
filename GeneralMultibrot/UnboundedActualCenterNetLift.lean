/- True all-degree preimage-net lifting. Each actual deep spoke is a
root-of-unity lift of the normalized base arm-circle wire. Hyperbolic
distances between its chosen lifted net points are exactly inherited
through the actual universal covering isometry. -/
module
public import GeneralMultibrot.UnboundedActualCenterWind

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedActualCenterWind
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPLYNetLoop (S₀ Sh Sh_norm)
open GeneralMultibrot.UnboundedPLYLoopMetric (lift_continuous_convex)
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
open GeneralMultibrot.CenterPhaseDynamics GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.UnboundedActualCenterNetLift
set_option maxHeartbeats 2500000

def H : Set ℂ:={y|0≤y.re}
def wire : Set ℂ:={y|(∃ t∈Icc (0:ℝ) (Real.log 2),y=t)∨
  ∃ θ∈Icc (0:ℝ) (2*π),y=Real.log 2-θ*I}
lemma Hconvex:Convex ℝ H:=convex_halfSpace_re_ge 0
lemma wire_H {y:ℂ} (hy:y∈wire):y∈H:=by
  rcases hy with ⟨t,ht,rfl⟩|⟨θ,hθ,rfl⟩
  · simpa [H] using ht.1
  · simp only [H,mem_ofPred_eq,sub_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,sub_zero]
    exact Real.log_nonneg (one_le_two (α:=ℝ))
lemma wire_exp {y:ℂ} (hy:y∈wire):exp (-y)∈S₀:=by
  rcases hy with ⟨t,ht,rfl⟩|⟨θ,hθ,rfl⟩
  · right
    have h : Real.exp (-t) ∈ Icc (1/2:ℝ) 1:=by
      constructor
      · rw [Real.exp_neg,one_div,inv_le_inv₀ two_pos (Real.exp_pos _)]
        rw [←Real.exp_log two_pos];exact Real.exp_le_exp.mpr ht.2
      · exact Real.exp_le_one_iff.mpr (by linarith [ht.1])
    exact ⟨_,h,by rw [←ofReal_neg,←ofReal_exp]⟩
  · left;rw [norm_exp];simp only [neg_re,sub_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,sub_zero,Real.exp_neg,Real.exp_log two_pos];norm_num
lemma exists_wire {b:ℂ} (hb:b∈S₀):∃ y∈wire, exp (-y)=b:=by
  rcases hb with h|⟨t,ht,rfl⟩
  · have hb0:b≠0:=fun he=>by rw [he,norm_zero] at h;norm_num at h
    obtain ⟨θ,hθ,hθ'⟩:∃ θ∈Icc (0:ℝ) (2*π),exp (θ*I)=exp (arg b*I):=by
      have h1:=neg_pi_lt_arg b
      have h2:=arg_le_pi b
      rcases le_or_gt 0 (arg b) with h3|h3
      · exact ⟨arg b,⟨h3,by linarith [Real.pi_pos]⟩,rfl⟩
      · refine ⟨arg b+2*π,⟨by linarith,by linarith⟩,?_⟩
        push_cast;rw [add_mul,exp_add,exp_two_pi_mul_I,mul_one]
    refine ⟨_,Or.inr ⟨θ,hθ,rfl⟩,?_⟩
    rw [neg_sub,sub_eq_add_neg,exp_add,hθ',←ofReal_neg,←ofReal_exp,Real.exp_neg,Real.exp_log two_pos,←one_div,←h,mul_comm]
    exact norm_mul_exp_arg_mul_I b
  · have ht0:0<t:=by linarith [ht.1]
    refine ⟨_,Or.inl ⟨-Real.log t,⟨neg_nonneg.mpr (Real.log_nonpos ht0.le ht.2),?_⟩,rfl⟩,?_⟩
    · have h:=Real.log_le_log (by norm_num) ht.1
      rw [one_div,Real.log_inv] at h;linarith
    · rw [←ofReal_neg,neg_neg,←ofReal_exp,Real.exp_log ht0]

lemma exp_H_ne_zero_le {y:ℂ} (hy:y∈H): exp (-y)≠0 ∧ ‖exp (-y)‖≤1:=by
  refine ⟨exp_ne_zero _,?_⟩
  rw [norm_exp,neg_re,Real.exp_le_one_iff]
  exact neg_nonpos.mpr hy
lemma wire_zero:(0:ℂ)∈H:=by simp [H]

/-- Actual continuous lift of the full closed half-plane, including
the true boundary vertices away from orbit punctures. -/
theorem actual_center_base_wire_lift {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p)
    {Q:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q):
    ∃ A:ℂ→ℂ,ContinuousOn A H ∧ (∀ y∈H,‖A y‖<1) ∧
      ∀ y∈H,Q (A y)=G.H j (exp (-y)):=by
  obtain ⟨C,hC⟩:=G.chart j hj.le
  have he: MapsTo (fun y:ℂ=>exp (-y)) H (closedBall 0 1):=fun y hy=>
    mem_closedBall_zero_iff.mpr (exp_H_ne_zero_le hy).2
  have hG:ContinuousOn (G.H j) (closedBall 0 1):=hC.symm ▸ C.cont
  have hm:MapsTo (fun y=>G.H j (exp (-y))) H (centerMarks d c)ᶜ:=fun y hy=>
    actual_phase_chart_avoids_marks_except_center hd hc G hj _ (he hy) (exp_ne_zero _)
  have ho: IsOpen (centerMarks d c)ᶜ:=(centerMarks_finite hc).isClosed.isOpen_compl
  obtain ⟨a,ha,hea⟩:=hQ.surj ho (isPathConnected_compl (centerMarks_finite hc)).isConnected.isPreconnected _ (hm wire_zero)
  obtain ⟨A,hAc,hAm,hAe,_⟩:=lift_continuous_convex hQ ho Hconvex (hG.comp (by fun_prop) he) hm
    wire_zero (mem_ball_zero_iff.mp ha) hea
  exact ⟨A,hAc,hAm,hAe⟩

lemma root_spoke_power {m:ℕ} (hm:0<m) {ζ:ℂ} (hζ:ζ^m=1) (y:ℂ):
    (ζ*exp (-y/(m:ℂ)))^m=exp (-y):=by
  rw [mul_pow,hζ,one_mul,←exp_nat_mul]
  congr 1
  have hmC:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  field_simp

/-- Every M=d^h spoke is the exact isometric lift of the marked base
half-plane when measured by the genuine preimage universal cover. -/
theorem actual_root_spoke_lift {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p) (h:ℕ)
    {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y)))
    {P:ℂ→ℂ} (hP:Univ (((criticalIter d c)^[h*p])⁻¹' centerMarks d c)ᶜ P)
    {ζ:ℂ} (hζ:ζ^(d^h)=1):
    ∃ B:ℂ→ℂ,ContinuousOn B H ∧ (∀ y∈H,‖B y‖<1) ∧
      (∀ y∈H,P (B y)=G.H j (ζ*exp (-y/((d^h:ℕ):ℂ)))) ∧
      ∀ x∈H,∀ y∈H,dd (B x) (B y)=dd (A x) (A y):=by
  let m:ℕ:=d^h
  have hm:0<m:=by dsimp [m];positivity
  have hζnorm:‖ζ‖=1:=Complex.norm_eq_one_of_pow_eq_one hζ hm.ne'
  let f:=fun y:ℂ=>ζ*exp (-y/(m:ℂ))
  have hf:∀ y∈H,‖f y‖≤1:=by
    intro y hy
    rw [show ‖f y‖ = ‖ζ‖*‖exp (-y/(m:ℂ))‖ from norm_mul _ _,hζnorm,one_mul,norm_exp,Real.exp_le_one_iff]
    have he:(-y/(m:ℂ)).re= -y.re/(m:ℝ):=by
      rw [div_natCast_re,neg_re]
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) (by positivity)
  have hpow:∀ y:ℂ,(f y)^m=exp (-y):=root_spoke_power hm hζ
  let Y:=(((criticalIter d c)^[h*p])⁻¹' centerMarks d c)ᶜ
  have hY:IsOpen Y:=(preMarks_finite hd hc _).isClosed.isOpen_compl
  have hMap:MapsTo (fun y=>G.H j (f y)) H Y:=by
    intro y hy hw
    change (criticalIter d c)^[h*p] (G.H j (f y))∈centerMarks d c at hw
    rw [actual_phase_power_return hd hc G hj h (hf y hy),hpow] at hw
    exact actual_phase_chart_avoids_marks_except_center hd hc G hj _ (mem_closedBall_zero_iff.mpr (exp_H_ne_zero_le hy).2) (exp_ne_zero _) hw
  obtain ⟨C,hC⟩:=G.chart j hj.le
  have hg:ContinuousOn (fun y=>G.H j (f y)) H:=(hC.symm ▸ C.cont).comp (by dsimp [f];fun_prop)
    (fun y hy=>mem_closedBall_zero_iff.mpr (hf y hy))
  obtain ⟨a,ha,hea⟩:=hP.surj hY (isPathConnected_compl (preMarks_finite hd hc _)).isConnected.isPreconnected _ (hMap wire_zero)
  obtain ⟨B,hBc,hBm,hBe,_⟩:=lift_continuous_convex hP hY Hconvex hg hMap wire_zero (mem_ball1.mp ha) hea
  let P₁:=fun z=>(iteratedPolynomial d c (h*p)).eval (P z)
  have hP₁:Univ (centerMarks d c)ᶜ P₁:=actual_iterate_univ hd hc _ hP
  have hEval:∀ y∈H,P₁ (B y)=G.H j (exp (-y)):=by
    intro y hy
    dsimp [P₁]
    rw [iteratedPolynomial_eval,hBe y hy,actual_phase_power_return hd hc G hj h (hf y hy),hpow]
  obtain ⟨T,hTd,hTm,hPT,hT0,hTiso⟩:=transfer hP₁ hQ (hBm 0 wire_zero) (hAm 0 wire_zero)
    (by rw [hEval 0 wire_zero,hAe 0 wire_zero])
  have hEq:∀ y∈H,T (B y)=A y:=lift_eq Hconvex.isPreconnected
    (hTd.continuousOn.comp hBc (fun y hy=>mem_ball1.mpr (hBm y hy))) hAc
    (fun y hy=>hQ.inj_near (mem_ball1.mp (hTm (mem_ball1.mpr (hBm y hy)))))
    (fun y hy=>by rw [hPT _ (hBm y hy),hEval y hy,hAe y hy]) wire_zero hT0
  exact ⟨B,hBc,hBm,hBe,fun x hx y hy=>by rw [←hEq x hx,←hEq y hy,hTiso _ _ (hBm x hx) (hBm y hy)]⟩

/-- Exact finite preimage-net cardinality, using the actual base-wire
lift. The bound is M times the base-net cardinality, with no repeated
inter-center or degree-two convention. -/
theorem actual_center_deep_net {d p:ℕ} (hd:2≤d) {c:ℂ} (hc:IsCenter d c p)
    (G:MarkedPhaseFamily d p c) {j:ℕ} (hj:j<p) (h:ℕ)
    {Q A:ℂ→ℂ} (hQ:Univ (centerMarks d c)ᶜ Q)
    (hAc:ContinuousOn A H) (hAm:∀ y∈H,‖A y‖<1)
    (hAe:∀ y∈H,Q (A y)=G.H j (exp (-y)))
    {Ns:Finset ℂ} (hNs:(Ns:Set ℂ)⊆wire)
    (hnet:∀ y∈wire, ∃ y'∈Ns,dd (A y) (A y')≤1):
    ∃ N:Finset ℂ,(N:Set ℂ)⊆Sh (d^h) ∧ N.card≤d^h*Ns.card ∧
      ∀ P:ℂ→ℂ,Univ (((criticalIter d c)^[h*p])⁻¹' centerMarks d c)ᶜ P→
        ∀ b∈Sh (d^h),∃ b'∈N,Near P 1 (G.H j b) (G.H j b'):=by
  classical
  let m:ℕ:=d^h
  have hm:0<m:=by dsimp [m];positivity
  let R:Finset ℂ:=(Polynomial.nthRoots m (1:ℂ)).toFinset
  have hRmem:∀ ζ:ℂ,ζ∈R↔ζ^m=1:=fun ζ=>by change ζ∈(Polynomial.nthRoots m (1:ℂ)).toFinset↔ζ^m=1;rw [Multiset.mem_toFinset,Polynomial.mem_nthRoots hm]
  have hRc:R.card≤m:=(Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  refine ⟨(R ×ˢ Ns).image (fun x=>x.1*exp (-x.2/(m:ℂ))),?_,?_,?_⟩
  · intro b hb
    obtain ⟨⟨ζ,y⟩,hx,rfl⟩:=Finset.mem_image.mp hb
    obtain ⟨hx1,hx2⟩:=Finset.mem_product.mp hx
    change (ζ*exp (-y/(m:ℂ)))^m∈S₀
    rw [root_spoke_power hm ((hRmem _).mp hx1)]
    exact wire_exp (hNs hx2)
  · exact Finset.card_image_le.trans (by rw [Finset.card_product];gcongr)
  · intro P hP b hb
    obtain ⟨y,hy,hyb⟩:=exists_wire (show b^m∈S₀ from hb)
    let ζ:=b/exp (-y/(m:ℂ))
    have hζb:ζ*exp (-y/(m:ℂ))=b:=div_mul_cancel₀ _ (exp_ne_zero _)
    have hζ:ζ^m=1:=by
      have he:exp (-y/(m:ℂ))^m=exp (-y):=by simpa using root_spoke_power hm (one_pow m) y
      dsimp [ζ]
      rw [div_pow,he,hyb,div_self (pow_ne_zero _ (Sh_norm hm hb).2)]
    obtain ⟨y',hy',hd'⟩:=hnet y hy
    obtain ⟨B,hBc,hBm,hBe,hIso⟩:=actual_root_spoke_lift hd hc G hj h hQ hAc hAm hAe hP hζ
    refine ⟨_,Finset.mem_image.mpr ⟨(ζ,y'),Finset.mem_product.mpr ⟨(hRmem _).mpr hζ,hy'⟩,rfl⟩,
      B y,B y',hBm _ (wire_H hy),hBm _ (wire_H (hNs hy')),?_,hBe _ (wire_H (hNs hy')),?_⟩
    · rw [hBe _ (wire_H hy),hζb]
    · rw [hIso _ (wire_H hy) _ (wire_H (hNs hy'))];exact hd'

end GeneralMultibrot.UnboundedActualCenterNetLift
