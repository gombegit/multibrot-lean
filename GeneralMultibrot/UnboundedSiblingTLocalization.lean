/-
Private GeneralMultibrot research development.
Uniform reciprocal-logarithm localization of the 1/k satellite
attachment and nearby actual parent coordinates.
-/
module
public import GeneralMultibrot.UnboundedSiblingCenterTransfer

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingTLocalization
open UnboundedParameterChart UnboundedSiblingCenterTransfer UnboundedParentChildStrip UnboundedMarkedMultiplierCover
set_option maxHeartbeats 1600000

/-- A true multiplier O(k⁻²) from exp(2πi/k) has reciprocal
logarithm T=k+O(1), with the principal logarithm and the actual
positive rotation branch. The lower bound for |log μ| is proved. -/
theorem reciprocal_log_near_one_over_k {C : ℝ} (hC : 0<C) :
    ∃ K B : ℝ,0<K ∧ 0<B ∧
      ∀ (k : ℕ),K<(k:ℝ)→∀ μ : ℂ,
      ‖μ-Complex.exp (2*(Real.pi:ℂ)*Complex.I/(k:ℂ))‖≤C/(k:ℝ)^2 →
      Complex.log μ≠0 ∧ ‖T (Complex.log μ)-(k:ℂ)‖≤B := by
  let K := 16*Real.pi+8*C+2*C/Real.pi+3
  let B := 2*C/Real.pi
  have hK : 0<K := by dsimp [K];positivity
  have hB : 0<B := by dsimp [B];positivity
  refine ⟨K,B,hK,hB,?_⟩
  intro k hk μ hμ
  have hkR : 0<(k:ℝ) := hK.trans hk
  have hkne : (k:ℂ)≠0 := Nat.cast_ne_zero.2 (by exact_mod_cast hkR.ne')
  have hk1 : 1≤(k:ℝ) := by dsimp [K] at hk; nlinarith [Real.pi_pos,div_pos (show 0<2*C by positivity) Real.pi_pos]
  have hkpi : 16*Real.pi<(k:ℝ) := by dsimp [K] at hk;nlinarith [div_pos (show 0<2*C by positivity) Real.pi_pos]
  have hkC : 8*C<(k:ℝ) := by dsimp [K] at hk;linarith [Real.pi_pos,div_pos (show 0<2*C by positivity) Real.pi_pos]
  have hk2C : 2*C/Real.pi<(k:ℝ) := by dsimp [K] at hk;linarith [Real.pi_pos]
  have hk3 : 3<(k:ℝ) := by dsimp [K] at hk;linarith [Real.pi_pos,div_pos (show 0<2*C by positivity) Real.pi_pos]
  let x := 2*(Real.pi:ℂ)*Complex.I/(k:ℂ)
  let ξ := Complex.exp x
  have hx : x=((2*Real.pi/(k:ℝ):ℝ):ℂ)*Complex.I := by
    dsimp [x]
    push_cast
    ring
  have hxn : ‖x‖=2*Real.pi/(k:ℝ) := by
    rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*Real.pi/(k:ℝ)),norm_I,mul_one]
  have hxim : x.im=2*Real.pi/(k:ℝ) := by rw [hx,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,Complex.I_re];ring
  have hxb : ‖x‖<1/8 := by rw [hxn]; exact (div_lt_iff₀ hkR).2 (by linarith)
  have hξ1 : ‖ξ-1‖<1/4 := (Complex.norm_exp_sub_one_le (hxb.le.trans (by norm_num))).trans_lt (by linarith)
  have hμξ : ‖μ-ξ‖≤C/(k:ℝ)^2 := hμ
  have hμsmall : ‖μ-ξ‖<1/8 := by
    refine hμξ.trans_lt ?_
    apply (div_lt_iff₀ (sq_pos_of_pos hkR)).2
    nlinarith [mul_nonneg hkR.le (sub_nonneg.2 hk1)]
  have hξC : ξ∈closedBall (1:ℂ) (1/2) := mem_closedBall_iff_norm.2 (by linarith)
  have hμC : μ∈closedBall (1:ℂ) (1/2) := by
    have hh := norm_add_le (μ-ξ) (ξ-1)
    rw [sub_add_sub_cancel] at hh
    exact mem_closedBall_iff_norm.2 (by linarith)
  have hslit : ∀ w∈closedBall (1:ℂ) (1/2),w∈Complex.slitPlane := by
    intro w hw
    have hh := Complex.abs_re_le_norm (w-1)
    rw [Complex.sub_re,Complex.one_re] at hh
    exact Or.inl (by linarith [neg_le_abs (w.re-1),mem_closedBall_iff_norm.1 hw])
  have hDiff : ∀ w∈closedBall (1:ℂ) (1/2),DifferentiableAt ℂ Complex.log w :=
    fun w hw=>(Complex.hasDerivAt_log (hslit w hw)).differentiableAt
  have hDer : ∀ w∈closedBall (1:ℂ) (1/2),‖deriv Complex.log w‖≤2 := by
    intro w hw
    rw [(Complex.hasDerivAt_log (hslit w hw)).deriv,norm_inv]
    have h := norm_sub_norm_le (1:ℂ) w
    rw [norm_one,norm_sub_rev] at h
    have hw1 : (1/2:ℝ)≤‖w‖ := by linarith [mem_closedBall_iff_norm.1 hw]
    exact (inv_anti₀ (by norm_num : 0<(1/2:ℝ)) hw1).trans_eq (by norm_num)
  have hx1 : -Real.pi<x.im := by
    rw [hxim]
    linarith [Real.pi_pos,div_pos (by positivity : 0<2*Real.pi) hkR]
  have hx2 : x.im≤Real.pi := by
    rw [hxim]
    apply (div_le_iff₀ hkR).2
    nlinarith [mul_nonneg Real.pi_pos.le (show 0≤(k:ℝ)-2 by linarith)]
  have hlogξ : Complex.log ξ=x := Complex.log_exp hx1 hx2
  have hLog : ‖Complex.log μ-x‖≤2*C/(k:ℝ)^2 := by
    have H := (convex_closedBall (1:ℂ) (1/2)).norm_image_sub_le_of_norm_deriv_le hDiff hDer hξC hμC
    rw [hlogξ] at H
    exact H.trans ((mul_le_mul_of_nonneg_left hμξ (by norm_num)).trans_eq (by ring))
  have hwNorm : Real.pi/(k:ℝ)≤‖Complex.log μ‖ := by
    have hh := norm_sub_norm_le x (Complex.log μ)
    rw [hxn,norm_sub_rev] at hh
    have hBnd : 2*C/(k:ℝ)^2≤Real.pi/(k:ℝ) := by
      have hle := (div_lt_iff₀ Real.pi_pos).1 hk2C
      apply (div_le_iff₀ (sq_pos_of_pos hkR)).2
      rw [show Real.pi/(k:ℝ)*(k:ℝ)^2=Real.pi*(k:ℝ) by field_simp]
      linarith
    rw [show 2*Real.pi/(k:ℝ)=2*(Real.pi/(k:ℝ)) by ring] at hh
    linarith only [hh,hLog.trans hBnd]
  have hwPos : 0<‖Complex.log μ‖ := (by positivity : 0<Real.pi/(k:ℝ)).trans_le hwNorm
  have hwNe : Complex.log μ≠0 := norm_pos_iff.1 hwPos
  refine ⟨hwNe,?_⟩
  have he : T (Complex.log μ)-(k:ℂ)= -(k:ℂ)*(Complex.log μ-x)/Complex.log μ := by
    unfold T x
    field_simp
    ring
  rw [he,norm_div,norm_mul,norm_neg,Complex.norm_natCast]
  calc
    _≤(k:ℝ)*(2*C/(k:ℝ)^2)/‖Complex.log μ‖ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLog hkR.le) hwPos.le
    _≤(k:ℝ)*(2*C/(k:ℝ)^2)/(Real.pi/(k:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hwNorm
    _=B := by dsimp [B];field_simp <;> ring

/-- Parent root-coordinate version: a normalized (d−1)-st root
coordinate within C/k² of the genuine 1/k branch obtains the same
reciprocal TRUE multiplier bound and approaches the marked root
ζ=1 uniformly, not an arbitrary co-root. -/
theorem parent_root_coordinate_near_one_over_k {m : ℕ} (hm : 0<m)
    {C r R : ℝ} (hC : 0<C) (hr : 0<r) (hR : 0<R) :
    ∃ K B : ℝ,0<K ∧ 0<B ∧
      ∀ (k : ℕ),K<(k:ℝ)→∀ u : ℂ,
      ‖u-Complex.exp (2*(Real.pi:ℂ)*Complex.I/((m:ℂ)*(k:ℂ)))‖≤C/(k:ℝ)^2 →
      ‖u-1‖<r ∧ ‖u^m-1‖<R ∧ Complex.log (u^m)≠0 ∧ ‖T (Complex.log (u^m))-(k:ℂ)‖≤B := by
  let D := (m:ℝ)*2^m*C
  have hmR : 0<(m:ℝ) := Nat.cast_pos.2 hm
  have hm1 : 1≤(m:ℝ) := by exact_mod_cast hm
  have hD : 0<D := by dsimp [D];positivity
  obtain ⟨K0,B,hK0,hB,hT⟩ := reciprocal_log_near_one_over_k hD
  let K := K0+1+C+2*Real.pi+(C+4*Real.pi)/r+(D+4*Real.pi)/R
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨K,B,hK,hB,?_⟩
  intro k hk u hu
  have hkR : 0<(k:ℝ) := hK.trans hk
  have hdivr : 0<(C+4*Real.pi)/r := div_pos (by positivity) hr
  have hdivR : 0<(D+4*Real.pi)/R := div_pos (by positivity) hR
  have hk1 : 1≤(k:ℝ) := by dsimp [K] at hk;linarith [Real.pi_pos]
  have hk0 : K0<(k:ℝ) := by dsimp [K] at hk;linarith [Real.pi_pos]
  have hkC : C<(k:ℝ) := by dsimp [K] at hk;linarith [Real.pi_pos]
  have hkπ : 2*Real.pi<(k:ℝ) := by dsimp [K] at hk;linarith
  have hkr : (C+4*Real.pi)/r<(k:ℝ) := by dsimp [K] at hk;linarith [Real.pi_pos]
  have hkRR : (D+4*Real.pi)/R<(k:ℝ) := by dsimp [K] at hk;linarith [Real.pi_pos]
  have hmne : (m:ℂ)≠0 := Nat.cast_ne_zero.2 hm.ne'
  have hkne : (k:ℂ)≠0 := Nat.cast_ne_zero.2 (by exact_mod_cast hkR.ne')
  let x := 2*(Real.pi:ℂ)*Complex.I/((m:ℂ)*(k:ℂ))
  let ζ := Complex.exp x
  let y := 2*(Real.pi:ℂ)*Complex.I/(k:ℂ)
  let ξ := Complex.exp y
  have hx : x=((2*Real.pi/((m:ℝ)*(k:ℝ)):ℝ):ℂ)*Complex.I := by dsimp [x];push_cast;ring
  have hy : y=((2*Real.pi/(k:ℝ):ℝ):ℂ)*Complex.I := by dsimp [y];push_cast;ring
  have hxn : ‖x‖=2*Real.pi/((m:ℝ)*(k:ℝ)) := by
    rw [hx,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*Real.pi/((m:ℝ)*(k:ℝ))),norm_I,mul_one]
  have hyn : ‖y‖=2*Real.pi/(k:ℝ) := by
    rw [hy,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0<2*Real.pi/(k:ℝ)),norm_I,mul_one]
  have hζ : ‖ζ‖=1 := by
    unfold ζ
    rw [Complex.norm_exp,hx,Complex.mul_re,Complex.ofReal_im,Complex.I_re,zero_mul,mul_zero,sub_zero,Real.exp_zero]
  have hmuld : (k:ℝ)≤(m:ℝ)*(k:ℝ) := by nlinarith [mul_nonneg (sub_nonneg.2 hm1) hkR.le]
  have hxn' : ‖x‖≤2*Real.pi/(k:ℝ) := by rw [hxn];exact div_le_div_of_nonneg_left (by positivity) hkR hmuld
  have hxb : ‖x‖≤1 := hxn'.trans ((div_le_iff₀ hkR).2 (by linarith))
  have hyb : ‖y‖≤1 := by rw [hyn];exact (div_le_iff₀ hkR).2 (by linarith)
  have hζnear : ‖ζ-1‖≤4*Real.pi/(k:ℝ) :=
    (Complex.norm_exp_sub_one_le hxb).trans ((mul_le_mul_of_nonneg_left hxn' (by norm_num)).trans_eq (by ring))
  have hξnear : ‖ξ-1‖≤4*Real.pi/(k:ℝ) :=
    (Complex.norm_exp_sub_one_le hyb).trans_eq (by rw [hyn];ring)
  have hζpow : ζ^m=ξ := by dsimp [ζ,ξ,x,y];rw [← Complex.exp_nat_mul];congr 1;field_simp <;> ring
  have hk2 : (k:ℝ)≤(k:ℝ)^2 := by nlinarith
  have huζ : ‖u-ζ‖≤C/(k:ℝ)^2 := hu
  have huN : ‖u‖≤2 := by
    have hh := norm_add_le (u-ζ) ζ
    rw [sub_add_cancel,hζ] at hh
    have hb1 : C/(k:ℝ)≤1 := (div_le_iff₀ hkR).2 (by linarith)
    have hb := huζ.trans ((div_le_div_of_nonneg_left hC.le hkR hk2).trans hb1)
    linarith
  have huPow : ‖u^m-ξ‖≤D/(k:ℝ)^2 := by
    have h := norm_pow_sub_pow_le_two huN (by rw [hζ];norm_num) m
    rw [hζpow] at h
    exact h.trans ((mul_le_mul_of_nonneg_left huζ (by positivity)).trans_eq (by dsimp [D];ring))
  have hU : ‖u-1‖<r := by
    have hT := norm_add_le (u-ζ) (ζ-1)
    rw [sub_add_sub_cancel] at hT
    calc
      _≤‖u-ζ‖+‖ζ-1‖ := hT
      _≤C/(k:ℝ)+4*Real.pi/(k:ℝ) := add_le_add
        (huζ.trans (div_le_div_of_nonneg_left hC.le hkR hk2)) hζnear
      _=(C+4*Real.pi)/(k:ℝ) := by ring
      _<r := (div_lt_iff₀ hkR).2 (by have hh := (div_lt_iff₀ hr).1 hkr; nlinarith only [hh])
  have hU' : ‖u^m-1‖<R := by
    have hT := norm_add_le (u^m-ξ) (ξ-1)
    rw [sub_add_sub_cancel] at hT
    calc
      _≤‖u^m-ξ‖+‖ξ-1‖ := hT
      _≤D/(k:ℝ)+4*Real.pi/(k:ℝ) := add_le_add
        (huPow.trans (div_le_div_of_nonneg_left hD.le hkR hk2)) hξnear
      _=(D+4*Real.pi)/(k:ℝ) := by ring
      _<R := (div_lt_iff₀ hkR).2 (by have hh := (div_lt_iff₀ hR).1 hkRR; nlinarith only [hh])
  exact ⟨hU,hU',(hT k hk0 (u^m) huPow).1,(hT k hk0 (u^m) huPow).2⟩


open UnboundedGlobalCollar in
/-- Uniform actual T-localization of every point in the closure of
the 1/k sibling's hyperbolic component, as viewed from the TRUE
multiplier chart of the marked satellite root. In particular its
actual center lies at T=k+O_d(1). The selected normalized root
branch is part of the marking; no co-root is substituted. -/
theorem actual_sibling_component_T_localization {d : ℕ} (hd : 2≤d)
    (hAnn : UniformAnnularNoncriticality d) :
    ∃ K B R : ℝ,0<K ∧ 0<B ∧ 0<R ∧
      ∀ (p q k : ℕ),2≤q→2≤k→K<(k:ℝ)→
      ∀ (cPar cSibling : ℂ),
      cPar∈attractingPeriodLocus d (p*q)→cSibling∈attractingPeriodLocus d (p*q*k)→
      ∀ (APar : HyperbolicMultiplierChart d (p*q) cPar)
        (ASib : HyperbolicMultiplierChart d (p*q*k) cSibling),
      ∀ (FPar FSib : ℂ→ℂ),
      ContinuousOn FPar (closedBall (0:ℂ) 1)→EqOn FPar APar.ψ (ball 0 1)→
      ContinuousOn FSib (closedBall (0:ℂ) 1)→EqOn FSib ASib.ψ (ball 0 1)→
      ∀ z : ℂ,ExactPeriodicPoint d (FPar 1) z p→
        IsPrimitiveRoot (cycleMultiplier d (FPar 1) z p) q→
      ∀ ζ : ℂ,ζ=Complex.exp (2*(Real.pi:ℂ)*Complex.I/(((d-1:ℕ):ℂ)*(k:ℂ)))→
        ‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→FSib 1=FPar ζ→
      ∃ P : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R) ∧ P 1=FPar 1 ∧
        EqOn (fun w : ℂ=>P (w^(d-1))) APar.ψ
          (ball 1 (min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1))))∩ball 0 1) ∧
        (∀ a∈closure (connectedComponentIn (hyperbolicLocus d) cSibling),
          ∃ μ∈ball (1:ℂ) R,P μ=a ∧ Complex.log μ≠0 ∧ ‖T (Complex.log μ)-(k:ℂ)‖≤B) := by
  have hm : 0<d-1 := by omega
  obtain ⟨ε,K0,C,hε,hK0,hC,hTransfer⟩ := actual_large_satellite_component_parent_transfer hd hAnn
  obtain ⟨R,l,M,t,hR,hl,hM,ht,htR,hRoot⟩ := UnboundedRootUnconditional.actual_uniform_satellite_root_chart hd
  let D := ((d-1:ℕ):ℝ)*2^(d-1)
  have hD : 0<D := by dsimp [D];have h : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 hm;positivity
  let s := min (1/2:ℝ) (R/D)
  have hs : 0<s := lt_min (by norm_num) (div_pos hR hD)
  let v := min s (ε/2)
  have hv : 0<v := lt_min hs (half_pos hε)
  have hvs : v≤s := min_le_left _ _
  have hvε : v≤ε/2 := min_le_right _ _
  obtain ⟨K1,B,hK1,hB,hT⟩ := parent_root_coordinate_near_one_over_k hm hC hv hR
  refine ⟨max K0 K1,B,R,hK0.trans_le (le_max_left _ _),hB,hR,?_⟩
  intro p q k hq hk hkK cPar cSibling hcPar hcSib APar ASib FPar FSib hFPar hEqPar hFSib hEqSib z hz hμ ζ hζeq hζ hξ hAttach
  obtain ⟨Ψ,I,hΨ0,hΨEq,hΨ,hBack⟩ := hTransfer (p*q) k hk ((le_max_left _ _).trans_lt hkK)
    cPar cSibling hcPar hcSib APar ASib FPar FSib hFPar hEqPar hFSib hEqSib ζ hζ hξ hAttach
  obtain ⟨P,hP,hP0,hPEq,hPMarks,hPDer,hPSec,hPInj⟩ := hRoot p q hq (FPar 1) z hz hμ
    cPar hcPar APar FPar hFPar hEqPar rfl
  let G := fun w : ℂ=>P (w^(d-1))
  have hG : AnalyticOnNhd ℂ G (ball (1:ℂ) v) := by
    intro w hw
    have hwN : ‖w-1‖<v := mem_ball_iff_norm.1 hw
    have hv1 : v≤1/2 := hvs.trans (min_le_left _ _)
    have hvR : v≤R/D := hvs.trans (min_le_right _ _)
    have hw2 : ‖w‖≤2 := by have hh := norm_add_le (w-1) (1:ℂ);rw [sub_add_cancel,norm_one] at hh;linarith
    have he := norm_pow_sub_pow_le_two hw2 (by norm_num : ‖(1:ℂ)‖≤2) (d-1)
    rw [one_pow] at he
    have hpow : ‖w^(d-1)-1‖<R := calc
      _≤D*‖w-1‖ := he
      _<D*v := mul_lt_mul_of_pos_left hwN hD
      _≤D*(R/D) := mul_le_mul_of_nonneg_left hvR hD.le
      _=R := by field_simp
    exact (hP _ (mem_ball_iff_norm.2 hpow)).comp (f:=fun u:ℂ=>u^(d-1)) (analyticAt_id.fun_pow (d-1))
  have hΨv : AnalyticOnNhd ℂ Ψ (ball (1:ℂ) v) := by
    intro w hw
    have hh := norm_add_le (w-1) (1:ℂ)
    rw [sub_add_cancel,norm_one] at hh
    exact hΨ w (mem_ball_zero_iff.2 (by linarith [mem_ball_iff_norm.1 hw]))
  have hEqG : EqOn G Ψ (ball (1:ℂ) v) := by
    have hGerm := boundary_cap_germs_eq (ζ:=(1:ℂ)) norm_one (hG 1 (mem_ball_self hv))
      (hΨv 1 (mem_ball_self hv)) hv
      (fun w hw=>(hPEq ⟨ball_subset_ball hvs hw.1,hw.2⟩).trans (hΨEq hw.2).symm)
    exact hG.eqOn_of_preconnected_of_eventuallyEq hΨv (convex_ball _ _).isPreconnected (mem_ball_self hv) hGerm
  refine ⟨P,hP,hP0,hPEq,?_⟩
  intro a ha
  have hBack' := hBack a ha
  have hNear : ‖I a-Complex.exp (2*(Real.pi:ℂ)*Complex.I/(((d-1:ℕ):ℂ)*(k:ℂ)))‖≤C/(k:ℝ)^2 := by rw [← hζeq];exact hBack'.2.2
  have hT' := hT k ((le_max_right _ _).trans_lt hkK) (I a) hNear
  refine ⟨(I a)^(d-1),mem_ball_iff_norm.2 hT'.2.1,?_,hT'.2.2.1,hT'.2.2.2⟩
  exact (hEqG (mem_ball_iff_norm.2 hT'.1)).trans hBack'.2.1

end GeneralMultibrot.UnboundedSiblingTLocalization
