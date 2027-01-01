/- Actual angular expansion and norm geometry of a finite
Blaschke product fixing zero. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
namespace GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
open GeneralMultibrot.ActualBasinBlaschke (m)
set_option maxHeartbeats 2500000

/-- Exact norm-square identity on both sides of the unit circle. -/
theorem moebius_norm_difference (a z:ℂ):
    ‖z-a‖^2-‖1-(starRingEnd ℂ) a*z‖^2=(‖z‖^2-1)*(1-‖a‖^2):=by
  simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem moebius_den_ne {a z:ℂ} (ha:‖a‖<1) (hz:‖z‖≤1):
    1-(starRingEnd ℂ) a*z≠0:=by
  intro he
  have h: (starRingEnd ℂ) a*z=1:=sub_eq_zero.1 he |>.symm
  have hh:=congrArg norm h
  rw [norm_mul,Complex.norm_conj,norm_one] at hh
  have hlt:‖a‖*‖z‖<1:=calc
    _≤‖a‖*1:=mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    _<1:=by simpa using ha
  exact hlt.ne hh

theorem moebius_circle_norm {a z:ℂ} (ha:‖a‖<1) (hz:‖z‖=1):
    ‖m a z‖=1:=by
  have h:=moebius_norm_difference a z
  rw [hz] at h
  have he:‖z-a‖=‖1-(starRingEnd ℂ) a*z‖:=by nlinarith [norm_nonneg (z-a),norm_nonneg (1-(starRingEnd ℂ) a*z)]
  rw [m,norm_div,he,div_self (norm_ne_zero_iff.2 (moebius_den_ne ha hz.le))]

theorem moebius_outside_norm {a z:ℂ} (ha:‖a‖<1) (hz:1<‖z‖)
    (hD:1-(starRingEnd ℂ) a*z≠0):1<‖m a z‖ := by
  have h:=moebius_norm_difference a z
  have hP:0<(‖z‖^2-1)*(1-‖a‖^2):=mul_pos (by nlinarith) (by nlinarith [norm_nonneg a])
  have hLt:‖1-(starRingEnd ℂ) a*z‖<‖z-a‖:=by
    by_contra! hle
    nlinarith [norm_nonneg (z-a),norm_nonneg (1-(starRingEnd ℂ) a*z)]
  rw [m,norm_div,one_lt_div (norm_pos_iff.2 hD)]
  exact hLt

theorem Product.B_circle_norm {k:ℕ} (P:Product k) {z:ℂ} (hz:‖z‖=1):‖P.B z‖=1:=by
  unfold Product.B
  rw [norm_mul,norm_mul,norm_prod,P.norm_eta,hz,one_mul,one_mul]
  exact Finset.prod_eq_one fun j _=>moebius_circle_norm (P.norm_a j) hz

theorem Product.B_inside_strict {k:ℕ} (hk:0<k) (P:Product k)
    {z:ℂ} (hz:‖z‖<1) (hz0:z≠0):‖P.B z‖<‖z‖:=by
  let j₀:Fin k:=⟨0,hk⟩
  have hA (j:Fin k):‖m (P.a j) z‖<1:=
    mem_ball_zero_iff.1 (GeneralMultibrot.ActualBasinBlaschke.m_maps (P.norm_a j) (mem_ball_zero_iff.2 hz))
  have hp:(∏ j,‖m (P.a j) z‖)<1:=by
    have hrest:(∏ j∈Finset.univ.erase j₀,‖m (P.a j) z‖)≤1:=by
      calc _≤∏ j∈Finset.univ.erase j₀,(1:ℝ):=Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>(hA j).le)
           _=1:=by simp
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j₀)]
    calc _≤1*‖m (P.a j₀) z‖:=mul_le_mul_of_nonneg_right hrest (norm_nonneg _)
         _<1:=by simpa using hA j₀
  unfold Product.B
  rw [norm_mul,norm_mul,norm_prod,P.norm_eta,one_mul]
  exact (mul_lt_iff_lt_one_right (norm_pos_iff.2 hz0)).2 hp

theorem Product.B_outside_strict {k:ℕ} (hk:0<k) (P:Product k)
    {z:ℂ} (hz:1<‖z‖)
    (hD:∀ j,1-(starRingEnd ℂ) (P.a j)*z≠0):‖z‖<‖P.B z‖ := by
  let j₀:Fin k:=⟨0,hk⟩
  have hA (j:Fin k):1<‖m (P.a j) z‖:=moebius_outside_norm (P.norm_a j) hz (hD j)
  have hp:1<(∏ j,‖m (P.a j) z‖):=by
    have hrest:1≤(∏ j∈Finset.univ.erase j₀,‖m (P.a j) z‖):=
      by
        calc 1=∏ j∈Finset.univ.erase j₀,(1:ℝ):=by simp
             _≤_:=Finset.prod_le_prod₀ (fun _ _=>zero_le_one) (fun j _=>(hA j).le)
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j₀)]
    calc 1<‖m (P.a j₀) z‖:=hA j₀
         _≤_:=le_mul_of_one_le_left (norm_nonneg _) hrest
  unfold Product.B
  rw [norm_mul,norm_mul,norm_prod,P.norm_eta,one_mul]
  exact (lt_mul_iff_one_lt_right (zero_lt_one.trans hz)).2 hp

/-- Whole-circle factor derivative is the actual Poisson density. -/
theorem moebius_hasDeriv {a z:ℂ} (ha:‖a‖<1) (hz:‖z‖≤1):
    HasDerivAt (m a) ((1-(starRingEnd ℂ) a*a)/(1-(starRingEnd ℂ) a*z)^2) z := by
  unfold m
  have hN:HasDerivAt (fun z:ℂ=>z-a) 1 z:=(hasDerivAt_id z).sub_const a
  have hD:HasDerivAt (fun z:ℂ=>1-(starRingEnd ℂ) a*z) (-(starRingEnd ℂ) a) z:=by
    convert (hasDerivAt_const z (1:ℂ)).sub ((hasDerivAt_id z).const_mul ((starRingEnd ℂ) a)) using 1 <;> simp <;> rfl
  convert hN.div hD (moebius_den_ne ha hz) using 1 <;> ring

theorem moebius_angular_deriv {a z:ℂ} (ha:‖a‖<1) (hz:‖z‖=1):
    z*deriv (m a) z/(m a z)=((1-‖a‖^2)/‖z-a‖^2:ℝ) := by
  have hD:=moebius_den_ne ha hz.le
  have hN:z-a≠0:=by
    intro h
    have e:=congrArg norm (sub_eq_zero.1 h)
    rw [hz] at e
    exact ha.ne e.symm
  have hzN:z≠0:=norm_ne_zero_iff.1 (by rw [hz];exact one_ne_zero)
  have hSq:(starRingEnd ℂ) a*a=(‖a‖^2:ℝ):=by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hConj:z*(starRingEnd ℂ) z=1:=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz];norm_num
  have hEq:(1-(starRingEnd ℂ) a*z)=z*(starRingEnd ℂ) (z-a):=by
    rw [map_sub,mul_sub,hConj,mul_comm z ((starRingEnd ℂ) a)]
  have hEq2:(z-a)*(starRingEnd ℂ) (z-a)=(‖z-a‖^2:ℝ):=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  have hNorm:(‖z-a‖:ℂ)≠0:=by exact_mod_cast (norm_ne_zero_iff.2 hN)
  rw [(moebius_hasDeriv ha hz.le).deriv,hSq,m]
  push_cast
  have hProd:(1-(starRingEnd ℂ) a*z)*(z-a)=z*(‖z-a‖:ℂ)^2:=by
    rw [hEq];push_cast at hEq2;linear_combination z*hEq2
  have he : z*((1-(‖a‖:ℂ)^2)/(1-(starRingEnd ℂ) a*z)^2)/((z-a)/(1-(starRingEnd ℂ) a*z))=
      z*(1-(‖a‖:ℂ)^2)/((1-(starRingEnd ℂ) a*z)*(z-a)):=by field_simp [hD,hN]
  rw [he,hProd]
  field_simp [hzN,hNorm]

end GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
