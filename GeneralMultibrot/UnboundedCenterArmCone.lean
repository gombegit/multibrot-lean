/- Copyright (c) 2026 Kaarel Kurik and contributors, Apache-2.0.
Degree-d proof of the actual lifted-arm cone, [Jas26b, Lemma 6.9(b)].
The initial dyadic interval is replaced by [1/d,1], with uniform
Harnack constants depending only on d and the center-frame constant. -/
module
public import GeneralMultibrot.UnboundedCenterStolzOrbit
public import GeneralMultibrot.UnboundedActualCenterFrame
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedCenterPick
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
open GeneralMultibrot.UnboundedActualCenterAreaStep (pt)
open GeneralMultibrot.UnboundedActualArmCusp (tReal)
namespace GeneralMultibrot.UnboundedCenterGeometry.Data
set_option maxHeartbeats 3000000
variable [Deg:CuspDegree]
variable {C:ℝ}

lemma cay_add {η z : ℂ} {y : ℝ} (hη : ‖η‖ = 1) (hy : 0 < y) (hz : 0 < z.im) :
    0 < ‖z + Complex.I * y‖ ∧ ‖η - cay η y z‖ * ‖z + Complex.I * y‖ = 2 * y ∧
      (1 - ‖cay η y z‖ ^ 2) * ‖z + Complex.I * y‖ ^ 2 = 4 * y * z.im ∧ ‖cay η y z‖ < 1 := by
  have h0 : z + Complex.I * y ≠ 0 := fun h => by
    have := congrArg im h; simp at this; linarith
  have h1 := norm_pos_iff.2 h0
  have h2 : (1 - ‖cay η y z‖ ^ 2) * ‖z + Complex.I * y‖ ^ 2 = 4 * y * z.im := by
    rw [cay, norm_mul, hη, one_mul, norm_div, div_pow, sub_mul, one_mul, div_mul_cancel₀ _ (by positivity)]
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
  refine ⟨h1, ?_, h2, ?_⟩
  · have : (η - cay η y z) * (z + Complex.I * y) = η * (2 * Complex.I * y) := by rw [cay]; field_simp; ring
    rw [← norm_mul, this, norm_mul, hη, norm_mul, norm_mul, norm_I, norm_real, Real.norm_of_nonneg hy.le, Complex.norm_two]; ring
  · have h3 : 0 < 1 - ‖cay η y z‖ ^ 2 := by
      by_contra! h4
      nlinarith [mul_pos hy hz, sq_nonneg ‖z + Complex.I * y‖, pow_pos h1 2]
    nlinarith [norm_nonneg (cay η y z)]

lemma pt_lt (D:Data C) (A:CuspData D) (i:ℤ) {s:ℝ} (hs:0<s):
    ‖pt (D.η i) (D.y i) (A.τ i) s‖<1:=by
  have hb:‖tReal s‖<1:=by rw [tReal,norm_exp,ofReal_re,Real.exp_lt_one_iff];linarith [mul_pos Real.pi_pos hs]
  have hz:0<(Complex.I*(s:ℂ)+A.τ i (tReal s)).im:=by
    have :=A.τ_im i _ hb
    simp only [add_im,mul_im,I_re,I_im,ofReal_re,ofReal_im];linarith
  exact (cay_add (D.norm_η i) (D.y_pos i) hz).2.2.2

/-- Uniform initial cone and initial radial deficit, using the exact
physical cusp coordinates. -/
theorem uniform_initial_arm_cone (hC:1≤C):
    ∃ Q B:ℝ,1≤Q∧1≤B∧∀ (D:Data C) (A:CuspData D) (i:ℤ) (s:ℝ),
      1/(Deg.d:ℝ)≤s→
      ‖pt (D.η i) (D.y i) (A.τ i) s-D.η i‖≤Q*(1-‖pt (D.η i) (D.y i) (A.τ i) s‖) ∧
      (s≤1→‖D.η i-pt (D.η i) (D.y i) (A.τ i) s‖≤B/D.k ∧
        1/(B*D.k)≤1-‖pt (D.η i) (D.y i) (A.τ i) s‖):=by
  have hdR:(2:ℝ)≤Deg.d:=by exact_mod_cast Deg.hd
  have hd0:0<(Deg.d:ℝ):=by linarith
  obtain ⟨C₈,hC₈,h68⟩:=lemma_6_8 hC
  let r:=Real.exp (-(2*Real.pi/(Deg.d:ℝ)))
  have hr0:0<r:=Real.exp_pos _
  have hr: r<1:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  let M₀:=4*(256*(Deg.d:ℝ)*(1+C₈)+2)+1
  let M:=(M₀+1)*(2/(1-r))+1
  let Q:=1+(Deg.d:ℝ)*(M+C₈)
  let P:=1+M+C₈
  let B:=1+2*(Deg.d:ℝ)*C₈+(Deg.d:ℝ)*P^2*C₈
  have hM:0<M:=by dsimp [M,M₀];positivity
  have hQ:1≤Q:=by dsimp [Q];linarith [show 0≤(Deg.d:ℝ)*(M+C₈) by positivity]
  have hP:0<P:=by dsimp [P];positivity
  have hB:1≤B:=by dsimp [B];linarith [show 0≤2*(Deg.d:ℝ)*C₈ by positivity,show 0≤(Deg.d:ℝ)*P^2*C₈ by positivity]
  refine ⟨Q,B,hQ,hB,?_⟩
  intro D A i s hs
  have hs0:0<s:=(one_div_pos.mpr hd0).trans_le hs
  have hk:=D.k_pos
  have hk1:(1:ℝ)≤D.k:=by exact_mod_cast (show 1≤D.k from le_trans (by decide) D.two_le)
  obtain ⟨hyL,hyU⟩:=(h68 D A).2.2 i
  have hy:=D.y_pos i
  have hyC:D.y i≤C₈:=hyU.trans (div_le_self (by linarith) hk1)
  have hτhalf:‖A.τ i (1/2)‖≤256*(Deg.d:ℝ)*(1+C₈)+1:=by
    have he:A.τ i (1/2)=A.Z i-Complex.I*(Real.log 2/(2*Real.pi):ℝ):=by rw [CuspData.Z];ring
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg (by linarith [CuspData.s₀_bounds.1])]
    linarith [A.Z_bound i hyC,CuspData.s₀_bounds.2]
  have hτ0:‖A.τ i 0‖≤M₀:=by
    have hh:=CuspData.harnack_im (A.τ_diff i) (A.τ_im i) one_pos (u:=0) (v:=1/2) (by simp) (by norm_num)
    have he:‖UnboundedCenterPick.φ (1/2) 0‖=1/2:=by norm_num [UnboundedCenterPick.φ,Complex.norm_real]
    rw [he] at hh
    dsimp [M₀];linarith
  let b:=tReal s
  have hb:‖b‖≤r:=by
    dsimp [b,tReal,r];rw [norm_exp,ofReal_re,Real.exp_le_exp]
    have he:2*Real.pi/(Deg.d:ℝ)=2*Real.pi*(1/(Deg.d:ℝ)):=by ring
    rw [he];nlinarith [mul_le_mul_of_nonneg_left hs (show 0≤2*Real.pi by positivity)]
  have hb1:‖b‖<1:=hb.trans_lt hr
  have hτ:‖A.τ i b‖≤M:=by
    have hh:=CuspData.harnack_im (A.τ_diff i) (A.τ_im i) one_pos (u:=b) (v:=0) hb1 (by simp)
    have he:UnboundedCenterPick.φ 0 b=b:=by simp [UnboundedCenterPick.φ]
    rw [he] at hh
    have hden:2/(1-‖b‖)≤2/(1-r):=div_le_div_of_nonneg_left two_pos.le (by linarith) (by linarith)
    exact hh.trans (by dsimp [M];gcongr)
  let z:=Complex.I*(s:ℂ)+A.τ i b
  have hz:s≤z.im:=by
    have hh:=A.τ_im i b hb1
    dsimp [z];simp only [add_im,mul_im,I_re,I_im,ofReal_re,ofReal_im];linarith
  let W:=‖z+Complex.I*(D.y i:ℂ)‖
  let u:=pt (D.η i) (D.y i) (A.τ i) s
  obtain ⟨hW,hu1,hu2,hu3⟩:=cay_add (D.norm_η i) hy (hs0.trans_le hz)
  change 0<W at hW
  change ‖D.η i-u‖*W=2*D.y i at hu1
  change (1-‖u‖^2)*W^2=4*D.y i*z.im at hu2
  change ‖u‖<1 at hu3
  have hWU: W≤s+M+C₈:=by
    dsimp [W,z]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg hy.le]
    have hh:=norm_add_le (Complex.I*(s:ℂ)) (A.τ i b)
    rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg hs0.le] at hh
    linarith
  have hWL:1/(Deg.d:ℝ)≤W:=by
    have hh: z.im+D.y i≤W:=by
      refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
      simp [W,add_im,mul_im,I_re,I_im,ofReal_re,ofReal_im]
    linarith
  have hWZ:W≤Q*z.im:=by
    have hds:1≤(Deg.d:ℝ)*s:=by have hh:1≤s*(Deg.d:ℝ):=(div_le_iff₀ hd0).1 hs;simpa [mul_comm] using hh
    have hh:=mul_le_mul_of_nonneg_right hds (show 0≤M+C₈ by positivity)
    calc W≤s+M+C₈:=hWU
      _ ≤ Q*s:=by dsimp [Q];nlinarith
      _ ≤ Q*z.im:=mul_le_mul_of_nonneg_left hz (by linarith)
  constructor
  · change ‖u-D.η i‖≤Q*(1-‖u‖)
    rw [norm_sub_rev]
    have hp: 1-‖u‖^2≤2*(1-‖u‖):=by nlinarith
    apply le_of_mul_le_mul_right _ (show 0<W^2 by positivity)
    calc ‖D.η i-u‖*W^2=2*D.y i*W:=by rw [pow_two,←mul_assoc,hu1]
      _ ≤ 2*D.y i*(Q*z.im):=mul_le_mul_of_nonneg_left hWZ (by positivity)
      _ = Q*((1-‖u‖^2)*W^2)/2:=by rw [hu2];ring
      _ ≤ Q*(2*(1-‖u‖)*W^2)/2:=by gcongr
      _ = _:=by ring
  · intro hs1
    change ‖D.η i-u‖≤B/D.k ∧ 1/(B*D.k)≤1-‖u‖
    have hWP:W≤P:=by dsimp [P];linarith
    have hdist:‖D.η i-u‖≤2*(Deg.d:ℝ)*D.y i:=by
      have hh:=mul_le_mul_of_nonneg_left hWL (norm_nonneg (D.η i-u))
      rw [hu1,←div_eq_mul_one_div] at hh
      rw [div_le_iff₀ hd0] at hh
      linarith
    have hB1:2*(Deg.d:ℝ)*C₈≤B:=by dsimp [B];nlinarith [show 0≤(Deg.d:ℝ)*P^2*C₈ by positivity]
    have hB2:(Deg.d:ℝ)*P^2*C₈≤B:=by dsimp [B];nlinarith [show 0≤2*(Deg.d:ℝ)*C₈ by positivity]
    refine ⟨hdist.trans (by calc _ ≤ 2*(Deg.d:ℝ)*(C₈/D.k):=by gcongr
      _ = (2*(Deg.d:ℝ)*C₈)/D.k:=by ring
      _ ≤ B/D.k:=div_le_div_of_nonneg_right hB1 hk.le),?_⟩
    have hlow:4*D.y i*(1/(Deg.d:ℝ))≤(1-‖u‖^2)*P^2:=by
      calc _ ≤ 4*D.y i*z.im:=by gcongr;exact hs.trans hz
        _ = (1-‖u‖^2)*W^2:=hu2.symm
        _ ≤ _:=by gcongr;exact (UnboundedCenterPick.pos hu3).le
    have hdiff:1-‖u‖^2≤2*(1-‖u‖):=by nlinarith
    have hY:D.y i≤((Deg.d:ℝ)*P^2)*(1-‖u‖):=by
      have hh:=mul_le_mul_of_nonneg_right hdiff (sq_nonneg P)
      rw [←div_eq_mul_one_div] at hlow
      rw [div_le_iff₀ hd0] at hlow
      nlinarith [mul_le_mul_of_nonneg_right hh hd0.le]
    calc
      1/(B*D.k) ≤ 1/((Deg.d:ℝ)*P^2*(C₈*D.k)):=by
        apply one_div_le_one_div_of_le (by positivity)
        rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hB2 hk.le
      _ = (1/(C₈*D.k))/((Deg.d:ℝ)*P^2):=by field_simp
      _ ≤ D.y i/((Deg.d:ℝ)*P^2):=div_le_div_of_nonneg_right hyL (by positivity)
      _ ≤ 1-‖u‖:=(div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using hY)

/-- The true entire lifted arm remains in a uniform Stolz cone. The
return identity is exact physical rescaling, supplied by Frame. -/
theorem uniform_arm_cone (hC:1≤C):
    ∃ K:ℝ,1≤K∧∀ (D:Data C) (A:CuspData D),
      (∀ i s,0<s→D.R i (pt (D.η i) (D.y i) (A.τ i) s)=
         pt (D.η i) (D.y i) (A.τ i) (s/(Deg.d:ℝ)))→
      ∀ i s,0<s→‖pt (D.η i) (D.y i) (A.τ i) s-D.η i‖≤K*(1-‖pt (D.η i) (D.y i) (A.τ i) s‖):=by
  have hdR:(2:ℝ)≤Deg.d:=by exact_mod_cast Deg.hd
  have hd0:0<(Deg.d:ℝ):=by linarith
  obtain ⟨Q,B,hQ,hB,hInit⟩:=uniform_initial_arm_cone hC
  obtain ⟨K,hK,hStolz⟩:=stolz hC hB hB
  refine ⟨max Q K,le_max_of_le_left hQ,?_⟩
  intro D A hret i s hs
  by_cases hsBig:1/(Deg.d:ℝ)≤s
  · exact ((hInit D A i s hsBig).1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr (pt_lt D A i hs).le))
  · have hs1:s≤1:=by
      have hh:1/(Deg.d:ℝ)≤1:=by rw [div_le_one hd0];linarith
      linarith
    obtain ⟨j,hj,hj'⟩:=exists_nat_pow_near (one_le_one_div hs hs1) (show (1:ℝ)<Deg.d by linarith)
    let t:=s*(Deg.d:ℝ)^j
    have ht1:t≤1:=by dsimp [t];rw [mul_comm];exact (le_div_iff₀ hs).1 hj
    have ht0:0<t:=by dsimp [t];positivity
    have ht:1/(Deg.d:ℝ)≤t:=by
      rw [div_le_iff₀ hd0]
      have hh:1<s*(Deg.d:ℝ)^(j+1):=by have hh:1<(Deg.d:ℝ)^(j+1)*s:=(div_lt_iff₀ hs).1 hj';simpa [mul_comm] using hh
      dsimp [t];rw [pow_succ] at hh
      simpa [mul_assoc] using hh.le
    have hEq:∀ j:ℕ,(D.R i)^[j] (pt (D.η i) (D.y i) (A.τ i) t)=pt (D.η i) (D.y i) (A.τ i) (t/(Deg.d:ℝ)^j):=by
      intro j; induction j with
      | zero=>simp
      | succ j ih=>rw [Function.iterate_succ_apply',ih,hret i _ (by positivity),pow_succ,div_div]
    have hEqS:t/(Deg.d:ℝ)^j=s:=by dsimp [t];field_simp
    obtain ⟨hDist,hDef⟩:=(hInit D A i t ht).2 ht1
    have hh:=hStolz D i _ (pt_lt D A i ht0) hDist hDef j
    rw [hEq j,hEqS,norm_sub_rev] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr (pt_lt D A i hs).le))

end GeneralMultibrot.UnboundedCenterGeometry.Data
