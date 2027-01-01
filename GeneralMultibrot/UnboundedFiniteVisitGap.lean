/- Copyright (c) 2026 Kaarel Kurik and contributors, Apache-2.0.
Degree-independent Dirichlet conversion from finite/escaping orbit
area to the actual near-neutral finite-visit gap, corresponding to
[Jas26b, Corollary A.7]. Constants are uniform in period and visit count. -/
module
public import GeneralMultibrot.UnboundedFiniteOrbitEscapeArea
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedFiniteOrbitArea
namespace GeneralMultibrot.UnboundedFiniteVisitGap
set_option maxHeartbeats 2000000

/-- Elementary finite pigeonhole on J equal fractional-part bins.
This avoids adding a new number-theory import/cache to the project. -/
lemma real_dirichlet (ξ:ℝ) {J:ℕ} (hJ:0<J):
    ∃ h:ℕ,1≤h∧h≤J∧∃ m:ℤ,|(h:ℝ)*ξ-(m:ℝ)|≤1/(J:ℝ):=by
  classical
  have hJR:0<(J:ℝ):=by exact_mod_cast hJ
  let a:Fin (J+1)→ℝ:=fun i=>Int.fract ((i.val:ℝ)*ξ)
  have ha:∀ i,0≤a i:=fun i=>Int.fract_nonneg _
  have ha1:∀ i,a i<1:=fun i=>Int.fract_lt_one _
  let code:Fin (J+1)→Fin J:=fun i=>⟨⌊(J:ℝ)*a i⌋₊,Nat.floor_lt (by positivity : 0≤(J:ℝ)*a i) |>.2
    (by have hh:=mul_lt_mul_of_pos_left (ha1 i) hJR;simpa using hh)⟩
  have hNI:=Fintype.not_injective_of_card_lt code (by simp)
  have hcol:∃i j:Fin (J+1),code i=code j∧i≠j:=by
    classical
    by_contra! h
    exact hNI fun i j he=>h i j he
  obtain ⟨i,j,he,hne⟩:=hcol
  have hAux:∀ i j:Fin (J+1),i<j→code i=code j→
      ∃ h:ℕ,1≤h∧h≤J∧∃ m:ℤ,|(h:ℝ)*ξ-(m:ℝ)|≤1/(J:ℝ):=by
    intro i j hlt hE
    let q:=j.val-i.val
    have hij:i.val<j.val:=hlt
    have hq:1≤q:=by dsimp [q];omega
    have hqJ:q≤J:=by have hj:=j.isLt;dsimp [q];omega
    have hF:⌊(J:ℝ)*a i⌋₊=⌊(J:ℝ)*a j⌋₊:=congrArg Fin.val hE
    have hiL:=Nat.floor_le (show 0≤(J:ℝ)*a i by positivity)
    have hjL:=Nat.floor_le (show 0≤(J:ℝ)*a j by positivity)
    have hiU:=Nat.lt_floor_add_one ((J:ℝ)*a i)
    have hjU:=Nat.lt_floor_add_one ((J:ℝ)*a j)
    rw [hF] at hiL hiU
    have hfrac:|a j-a i|≤1/(J:ℝ):=by
      rw [abs_le]
      constructor
      · have hh:(a i-a j)≤1/(J:ℝ):=(le_div_iff₀ hJR).2 (by nlinarith)
        linarith
      · exact (le_div_iff₀ hJR).2 (by nlinarith)
    let m:ℤ:=⌊(j.val:ℝ)*ξ⌋-⌊(i.val:ℝ)*ξ⌋
    have heq:(q:ℝ)*ξ-(m:ℝ)=a j-a i:=by
      change (((j.val-i.val:ℕ):ℝ)*ξ-((⌊(j.val:ℝ)*ξ⌋-⌊(i.val:ℝ)*ξ⌋:ℤ):ℝ)) =
        Int.fract ((j.val:ℝ)*ξ)-Int.fract ((i.val:ℝ)*ξ)
      rw [Nat.cast_sub hij.le,Int.cast_sub,Int.fract,Int.fract]
      ring
    exact ⟨q,hq,hqJ,m,by rwa [heq]⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact hAux i j h he
  · exact hAux j i h he.symm

lemma dirich {u : ℂ} (hu : ‖u‖ = 1) {J : ℕ} (hJ : 0 < J) : ∃ h : ℕ, 1 ≤ h ∧ h ≤ J ∧ ‖u ^ h - 1‖ ≤ 2 * π / J := by
  obtain ⟨k,hk,hkJ,m,hr⟩:=real_dirichlet (arg u/(2*π)) hJ
  refine ⟨k,hk,hkJ,?_⟩
  let r:=(k:ℝ)*(arg u/(2*π))-(m:ℝ)
  have h1:u^k=exp (I*((2*π*r:ℝ):ℂ)):=by
    have h2:u=exp (arg u*I):=by have :=norm_mul_exp_arg_mul_I u;rwa [hu,ofReal_one,one_mul,eq_comm] at this
    conv_lhs=>rw [h2]
    rw [←exp_nat_mul,exp_eq_exp_iff_exists_int]
    refine ⟨m,?_⟩
    simp only [r];push_cast
    have :(π:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
    field_simp;ring
  rw [h1]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos Real.two_pi_pos]
  calc 2*π*|r|≤2*π*(1/J):=by gcongr
    _=_:=by ring

/-- Convert the uniform area counting inequality into a quadratic
finite-visit scale gap for the logarithm of the multiplier norm. -/
theorem actual_log_gap_of_area {C:ℝ} (hC:0<C):∃ a:ℝ,0<a∧∀ {j:ℕ},2≤j→∀ {μ:ℂ},1≤‖μ‖→
    (∀ (h:ℕ),0<h→∀ δ:ℝ,0<δ→δ≤1/2→‖1-(μ^h)⁻¹‖≤δ→1≤C*(j:ℝ)*δ)→
      a/(j:ℝ)^2≤Real.log ‖μ‖:=by
  let B:=max 1 C
  let T:=8*π*B+1
  let a:=1/(4*B*T)
  have hB:1≤B:=le_max_left _ _
  have hBC:C≤B:=le_max_right _ _
  have hB0:0<B:=by linarith
  have hT0:0<T:=by dsimp [T];positivity
  refine ⟨a,by positivity,?_⟩
  intro j hj μ hμ hArea
  have hjR:(2:ℝ)≤j:=by exact_mod_cast hj
  have hj0:0<(j:ℝ):=by linarith
  have hμ0:μ≠0:=norm_ne_zero_iff.1 (by linarith)
  let r:=‖μ‖
  have hr:0<r:=by dsimp [r];linarith
  have hr1:1≤r:=hμ
  let u:=μ/(r:ℂ)
  have hu:‖u‖=1:=by dsimp [u];rw [norm_div,norm_real,Real.norm_of_nonneg hr.le,show ‖μ‖=r from rfl,div_self hr.ne']
  have hu0:u≠0:=norm_ne_zero_iff.1 (by rw [hu];norm_num)
  let J:ℕ:=⌈8*π*B*(j:ℝ)⌉₊
  have hJ0:0<J:=Nat.cast_pos.1 ((show 0<8*π*B*(j:ℝ) by positivity).trans_le (Nat.le_ceil _))
  have hJ1:8*π*B*(j:ℝ)≤J:=Nat.le_ceil _
  have hJ2:(J:ℝ)≤T*j:=by
    have hh:=Nat.ceil_lt_add_one (show 0≤8*π*B*(j:ℝ) by positivity)
    dsimp [T,J];nlinarith
  obtain ⟨h,hh0,hhJ,hang⟩:=dirich hu hJ0
  have hhR:(h:ℝ)≤J:=by exact_mod_cast hhJ
  have hangle:‖u^h-1‖≤1/(4*B*j):=by
    refine hang.trans ?_
    rw [div_le_div_iff₀ (by exact_mod_cast hJ0) (by positivity)]
    convert hJ1 using 1 <;> ring
  by_contra! hsmall
  have hlog:0≤Real.log r:=Real.log_nonneg hr1
  have hrad:(h:ℝ)*Real.log r≤1/(4*B*j):=by
    calc (h:ℝ)*Real.log r≤(T*j)*Real.log r:=mul_le_mul_of_nonneg_right (hhR.trans hJ2) hlog
      _≤T*j*(a/(j:ℝ)^2):=mul_le_mul_of_nonneg_left hsmall.le (by positivity)
      _=1/(4*B*j):=by dsimp [a];field_simp
  have hμE:μ=(r:ℂ)*u:=by dsimp [u];field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne']
  have huPow:‖u^h‖=1:=by rw [norm_pow,hu,one_pow]
  have hru:‖(u^h)⁻¹‖=1:=by rw [norm_inv,huPow,inv_one]
  have hradInv:0≤1-Real.exp (-(h:ℝ)*Real.log r):=by
    rw [sub_nonneg,Real.exp_le_one_iff];nlinarith
  have hExp:Real.exp (-(h:ℝ)*Real.log r)=(r^h)⁻¹:=by
    rw [show -(h:ℝ)*Real.log r=-((h:ℝ)*Real.log r) by ring,Real.exp_neg,Real.exp_nat_mul,Real.exp_log hr]
  have hRadD:‖1-((r:ℂ)^h)⁻¹‖≤1/(4*B*j):=by
    rw [←Complex.ofReal_pow,←Complex.ofReal_inv]
    have heC:(1:ℂ)-((r^h)⁻¹:ℝ)=((1-(r^h)⁻¹:ℝ):ℂ):=by push_cast;ring
    rw [heC,norm_real,←hExp,Real.norm_of_nonneg hradInv]
    have he:=Real.add_one_le_exp (-(h:ℝ)*Real.log r)
    linarith
  have hAngD:‖1-(u^h)⁻¹‖≤1/(4*B*j):=by
    have he:1-(u^h)⁻¹=(u^h-1)*(u^h)⁻¹:=by field_simp [pow_ne_zero _ hu0] <;> ring
    rw [he,norm_mul,hru,mul_one];exact hangle
  have hD:‖1-(μ^h)⁻¹‖≤1/(2*B*j):=by
    have he:1-(μ^h)⁻¹=(1-(u^h)⁻¹)+(1-((r:ℂ)^h)⁻¹)*(u^h)⁻¹:=by rw [hμE,mul_pow,mul_inv_rev];ring
    rw [he];refine (norm_add_le _ _).trans ?_
    rw [norm_mul,hru,mul_one]
    calc _ ≤ 1/(4*B*j)+1/(4*B*j):=add_le_add hAngD hRadD
      _=1/(2*B*j):=by ring
  have hδ:0<1/(2*B*j):=by positivity
  have hδ1:1/(2*B*j)≤1/2:=by
    apply one_div_le_one_div_of_le two_pos
    nlinarith [mul_le_mul hB hjR (by norm_num:0≤(2:ℝ)) hB0.le]
  have h:=hArea h hh0 _ hδ hδ1 hD
  have hc:C*(j:ℝ)*(1/(2*B*j))≤1/2:=by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hBC hj0.le]
  linarith

end GeneralMultibrot.UnboundedFiniteVisitGap
