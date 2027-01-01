/- Exact actual Blaschke multiplier identity and a normalized real
invariant radius for a positive attracting multiplier. -/
module
public import GeneralMultibrot.ActualBasinBlaschke
public import GeneralMultibrot.NearNeutralFixedMark
public import GeneralMultibrot.AttractingBasinImmediate

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualBasinBlaschke GeneralMultibrot.UnboundedReturnModel
namespace GeneralMultibrot.BasinBlaschkeReal
set_option maxHeartbeats 1000000

lemma conj_mul_norm_sq (u:ℂ) : (starRingEnd ℂ) u*u=((‖u‖^2:ℝ):ℂ) := by
  rw [mul_comm,mul_conj,normSq_eq_norm_sq]

/-- Exact complex multiplier identity independently of d. -/
theorem blaschke_multiplier {d:ℕ} {u v χ:ℂ} {B:ℂ→ℂ}
    (hu:‖u‖<1) (hv:‖v‖<1)
    (hBh:DifferentiableOn ℂ B (ball 0 1))
    (hB0:B 0=0)
    (hRel:∀ z∈ball (0:ℂ) 1,m v (B z)=χ*(m u z)^d) :
    (1-((‖v‖^2:ℝ):ℂ))*deriv B 0 =
      χ*(d:ℂ)*(-u)^(d-1)*(1-((‖u‖^2:ℝ):ℂ)) := by
  have hmd (a:ℂ) : HasDerivAt (m a) (1-(starRingEnd ℂ) a*a) 0 := by
    unfold m
    simpa using TauCeti.hasDerivAt_unitDiscMoebiusFormula a 0 (by simp)
  have hBd := (hBh.differentiableAt (ball_mem_nhds (0:ℂ) one_pos)).hasDerivAt
  have hmdv : HasDerivAt (m v) (1-(starRingEnd ℂ) v*v) (B 0) := by rw [hB0];exact hmd v
  have hL := hmdv.comp 0 hBd
  have hR := ((hmd u).pow d).const_mul χ
  have hE : (fun z=>χ*(m u z)^d)=ᶠ[𝓝 (0:ℂ)] (m v ∘ B) :=
    (show ∀ᶠ z:ℂ in 𝓝 0,z∈ball 0 1 from ball_mem_nhds _ one_pos).mono fun z hz=>(hRel z hz).symm
  have he := (hL.congr_of_eventuallyEq hE).unique hR
  rw [m_zero,conj_mul_norm_sq,conj_mul_norm_sq] at he
  simpa [mul_assoc] using he

/-- The radius of the critical mark is forced by the physical
multiplier; this formula retains its exact degree dependence. -/
theorem blaschke_multiplier_norm {d:ℕ} (hd:2≤d) {u v χ:ℂ} {B:ℂ→ℂ}
    (hu:‖u‖<1) (hv:‖v‖<1) (hχ:‖χ‖=1) (hV:-v=χ*(-u)^d)
    (hBh:DifferentiableOn ℂ B (ball 0 1))
    (hB0:B 0=0)
    (hRel:∀ z∈ball (0:ℂ) 1,m v (B z)=χ*(m u z)^d) :
    (1-‖u‖^(2*d))*‖deriv B 0‖ = d*‖u‖^(d-1)*(1-‖u‖^2) := by
  have h := congrArg norm (blaschke_multiplier hu hv hBh hB0 hRel)
  have hvEq : ‖v‖=‖u‖^d := by simpa [norm_mul,norm_pow,hχ] using congrArg norm hV
  have huSq : 0≤1-‖u‖^2 := by nlinarith [norm_nonneg u]
  have hvSq : 0≤1-‖v‖^2 := by nlinarith [norm_nonneg v]
  rw [norm_mul,show (1:ℂ)-↑(‖v‖^2)=((1-‖v‖^2:ℝ):ℂ) by push_cast;rfl,
    norm_real,Real.norm_of_nonneg hvSq] at h
  rw [norm_mul,norm_mul,norm_mul,hχ,one_mul,norm_natCast,norm_pow,norm_neg,
    show (1:ℂ)-↑(‖u‖^2)=((1-‖u‖^2:ℝ):ℂ) by push_cast;rfl,
    norm_real,Real.norm_of_nonneg huSq] at h
  simpa [hvEq,←pow_mul,mul_comm d 2] using h

/-- If the attracting multiplier is positive real, the critical mark and
its critical value are on the same radius of the actual disk. -/
theorem critical_mark_direction {d:ℕ} (hd:2≤d) {u v χ:ℂ} {B:ℂ→ℂ} {t:ℝ}
    (hu:‖u‖<1) (hv:‖v‖<1) (hχ:‖χ‖=1) (hV:-v=χ*(-u)^d)
    (hBh:DifferentiableOn ℂ B (ball 0 1)) (hB0:B 0=0)
    (hRel:∀ z∈ball (0:ℂ) 1,m v (B z)=χ*(m u z)^d)
    (ht:0<t) (hμ:deriv B 0=(t:ℂ)) :
    ∃ η:ℂ,‖η‖=1 ∧ 0<‖u‖ ∧ u=η*(‖u‖:ℂ) ∧ v=η*(‖u‖^d:ℝ) ∧ χ*(-η)^d= -η := by
  have h := blaschke_multiplier hu hv hBh hB0 hRel
  have hN := blaschke_multiplier_norm hd hu hv hχ hV hBh hB0 hRel
  rw [hμ,norm_real,Real.norm_of_nonneg ht.le] at hN
  have hu0 : 0<‖u‖ := by
    by_contra! hbad
    have hz := le_antisymm hbad (norm_nonneg u)
    rw [hz,zero_pow (by omega : 2*d≠0),zero_pow (by omega : d-1≠0)] at hN
    norm_num at hN
    linarith
  have hvEq : ‖v‖=‖u‖^d := by simpa [norm_mul,norm_pow,hχ] using congrArg norm hV
  have huSq : 0<1-‖u‖^2 := by nlinarith [norm_nonneg u]
  have hvSq : 0<1-‖v‖^2 := by nlinarith [norm_nonneg v]
  let η := u/(‖u‖:ℂ)
  have hrC : (‖u‖:ℂ)≠0 := by exact_mod_cast hu0.ne'
  have hη : ‖η‖=1 := by dsimp [η];rw [norm_div,norm_real,Real.norm_of_nonneg hu0.le,div_self hu0.ne']
  have hU : u=η*(‖u‖:ℂ) := by dsimp [η];rw [div_mul_cancel₀ _ hrC]
  have hD2 : ((d:ℂ)*(1-((‖u‖^2:ℝ):ℂ)))≠0 := mul_ne_zero (by exact_mod_cast (by omega:d≠0))
    (by exact_mod_cast huSq.ne')
  have hEq : v=((((1-‖v‖^2)*t)/(d*(1-‖u‖^2)):ℝ):ℂ)*u := by
    have hh := congrArg (fun w:ℂ=>w*(-u)) h
    rw [hμ] at hh
    have hPow : (-u)^d=(-u)^(d-1)*(-u) := by nth_rw 1 [show d=d-1+1 by omega];rw [pow_succ]
    have hh' : (1-((‖v‖^2:ℝ):ℂ))*(t:ℂ)*u =
        (d:ℂ)*(1-((‖u‖^2:ℝ):ℂ))*v := by
      rw [hPow] at hV
      linear_combination -hh + (d:ℂ)*(1-((‖u‖^2:ℝ):ℂ))*hV
    push_cast at hD2 hh' ⊢
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hD2).mpr
    linear_combination -hh'
  have hK : 0<((1-‖v‖^2)*t)/(d*(1-‖u‖^2)) := by positivity
  have hNormEq := congrArg norm hEq
  rw [norm_mul,norm_real,Real.norm_of_nonneg hK.le] at hNormEq
  have hV' : v=η*(‖u‖^d:ℝ) := by
    calc
      v=((((1-‖v‖^2)*t)/(d*(1-‖u‖^2)):ℝ):ℂ)*u := hEq
      _=((((1-‖v‖^2)*t)/(d*(1-‖u‖^2)):ℝ):ℂ)*(η*(‖u‖:ℂ)) :=
        congrArg (fun z:ℂ=>((((1-‖v‖^2)*t)/(d*(1-‖u‖^2)):ℝ):ℂ)*z) hU
      _=η*(((((1-‖v‖^2)*t)/(d*(1-‖u‖^2)))*‖u‖:ℝ):ℂ) := by push_cast;ring
      _=η*(‖u‖^d:ℝ) := by rw [←hNormEq,hvEq]
  have hχη : χ*(-η)^d= -η := by
    apply mul_right_cancel₀ (pow_ne_zero d hrC)
    have he : (-u)^d=(-η)^d*(‖u‖:ℂ)^d := by
      calc
        (-u)^d=(- (η*(‖u‖:ℂ)))^d := congrArg (fun z:ℂ=>(-z)^d) hU
        _=(-η)^d*(‖u‖:ℂ)^d := by rw [←neg_mul,mul_pow]
    rw [he,hV'] at hV
    push_cast at hV
    linear_combination -hV
  exact ⟨η,hη,hu0,hU,hV',hχη⟩

/-- Orthogonal conjugation to the concrete real return formula. This
is an exact identity on the entire invariant radius, not an
asymptotic expansion near its marked endpoint. -/
theorem real_return_conjugacy {d:ℕ} (hd:2≤d)
    {u v χ η:ℂ} {B:ℂ→ℂ} (hu:‖u‖<1) (hv:‖v‖<1)
    (hη:‖η‖=1) (hU:u=η*(‖u‖:ℂ)) (hV:v=η*(‖u‖^d:ℝ))
    (hχ:χ*(-η)^d= -η)
    (hEq:∀ z∈ball (0:ℂ) 1,B z=m (-v) (χ*(m u z)^d)) :
    ∀ x∈Ioo (-1:ℝ) 0, B (η*(x:ℂ))=η*(returnMap d ‖u‖ x:ℂ) := by
  intro x hx
  let r := ‖u‖
  have hη' : (starRingEnd ℂ) η*η=1 := by rw [conj_mul_norm_sq,hη];norm_num
  have hxD : η*(x:ℂ)∈ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_mul,hη,one_mul,norm_real,Real.norm_of_nonpos hx.2.le]
    linarith [hx.1]
  have hIn : m u (η*(x:ℂ))= -η*(mobius r x:ℂ) := by
    unfold m mobius
    rw [show u=η*(r:ℂ) from hU,map_mul,show (starRingEnd ℂ) (r:ℂ)=(r:ℂ) by simp]
    have hden : (starRingEnd ℂ) η*(r:ℂ)*(η*(x:ℂ))=(r:ℂ)*(x:ℂ) := by
      linear_combination ((r:ℂ)*(x:ℂ))*hη'
    rw [hden]
    push_cast
    rw [←mul_div_assoc]
    congr 1
    ring
  have hInPow : χ*(m u (η*(x:ℂ)))^d= -η*((mobius r x)^d:ℝ) := by
    rw [hIn,mul_pow,←mul_assoc,hχ]
    push_cast
    rfl
  rw [hEq _ hxD,hInPow]
  change m (-v) (-η*((mobius r x)^d:ℝ))=η*(mobius (r^d) ((mobius r x)^d):ℂ)
  unfold m mobius
  rw [show v=η*(r^d:ℝ) from hV,map_neg,map_mul,show (starRingEnd ℂ) ((r^d:ℝ):ℂ)=((r^d:ℝ):ℂ) by simp]
  let y := ((r-x)/(1-r*x))^d
  change (-η*(y:ℂ)- -(η*(r^d:ℝ))) /
    (1- -((starRingEnd ℂ) η*(r^d:ℝ)) * (-η*(y:ℂ)))=η*(((r^d-y)/(1-r^d*y):ℝ):ℂ)
  have he : -((starRingEnd ℂ) η*(r^d:ℝ))*(-η*(y:ℂ))=((r^d:ℝ):ℂ)*(y:ℂ) := by
    linear_combination (((r^d:ℝ):ℂ)*(y:ℂ))*hη'
  rw [he]
  push_cast
  rw [←mul_div_assoc]
  congr 1
  ring

end GeneralMultibrot.BasinBlaschkeReal
