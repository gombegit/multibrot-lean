/- Actual all-sheet outward satellite excursions in the full normalized
conformal chart. This supplies the true geometric field of SatFun. -/
module
public import GeneralMultibrot.UnboundedMovingSuccessorLog
public import GeneralMultibrot.UnboundedMovingSatFunctionAux
public import GeneralMultibrot.UnboundedSiblingChildChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedMovingSuccessorLog GeneralMultibrot.UnboundedMovingSatFunctionAux
open GeneralMultibrot.UnboundedGlobalCollar GeneralMultibrot.UnboundedParentLocalInverse
open GeneralMultibrot.UnboundedParentChildStrip GeneralMultibrot.UnboundedParameterChart
open GeneralMultibrot.UnboundedMarkedMultiplierCover GeneralMultibrot.UnboundedSiblingChildChart
open GeneralMultibrot.UnboundedA2 GeneralMultibrot.UnboundedActualDelayChain
namespace GeneralMultibrot.UnboundedMovingSuccessor
set_option maxHeartbeats 1800000

/-- Every noninactive primitive conformal root has a physical successor
interior point at the required second-order outward displacement. The
true multiplier order q may be smaller than the conformal order r. -/
theorem actual_uniform_successor_excursion {d:ℕ}(hd:2≤d){e D:ℝ}(he:0<e)(hD:0<D):
    ∃ A x₀:ℝ,0≤A∧0<x₀∧
    ∀ n:ℕ,∀ c:ℂ,c∈attractingPeriodLocus d n→
    ∀(H:HyperbolicMultiplierChart d n c)(F Ψ:ℂ→ℂ),
    ContinuousOn F (closedBall (0:ℂ) 1)→EqOn F H.ψ (ball 0 1)→
    AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+e))→EqOn Ψ H.ψ (ball 0 1)→
    (∀w:ℂ,‖w‖≤1+e/2→‖deriv Ψ w‖≤(4*D/e)*‖deriv H.ψ 0‖)→
    (∀ w∈ball (0:ℂ) (1+e),deriv Ψ w=0→w^(d-1)=1∧deriv (deriv Ψ) w≠0)→
    ∀ r:ℕ,∀ ζ:ℂ,2≤r→IsPrimitiveRoot ζ r→ζ^(d-1)≠1→∀ x:ℝ,0<x→x≤x₀→
    ∃ q:ℕ,2≤q∧q∣r∧∃ δ:ℂ,‖δ‖≤A*x^2∧
      ζ*Complex.exp ((x+δ)/r^2)∈ball (0:ℂ) (1+e)∧
      Ψ (ζ*Complex.exp ((x+δ)/r^2))∈attractingPeriodLocus d (n*q):=by
  have hm:0<d-1:=by omega
  let N:=max 1 (4*D/e)
  obtain ⟨δ,l0,hδ,hl0,hInv⟩:=uniform_attachment_local_inverse hm he (le_max_left 1 (4*D/e))
  obtain ⟨R,l,M,t,hR,hl,hM,ht,htR,hRoot⟩:=UnboundedRootUnconditional.actual_uniform_satellite_root_chart hd
  obtain ⟨ρ,C,hρ,hC,hρt,hTransfer⟩:=uniform_parent_log_transfer_exp hm hδ hl hM ht
  let L:ℝ:=((d-1:ℕ):ℝ)*2^(d-1)
  have hL:0<L:=by
    have h:0<((d-1:ℕ):ℝ):=by exact_mod_cast hm
    unfold L;positivity
  let s:=min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  have hs:0<s:=lt_min (by norm_num) (div_pos hR hL)
  let σ:=min s (min (1/2:ℝ) (ρ/L))
  have hσ:0<σ:=lt_min hs (lt_min (by norm_num) (div_pos hρ hL))
  obtain ⟨K,hK,hTaylor⟩:=taylor hσ (show 0≤C*ρ by positivity)
  let A:=K
  let x₀:=min (σ/2) (min (1/4:ℝ) (min (1/(1+A)) (Real.log (1+e)/(2*(1+A)))))
  have hlog:0<Real.log (1+e):=Real.log_pos (by linarith)
  have hA:0≤A:=by unfold A;linarith
  have hx₀:0<x₀:=by unfold x₀;positivity
  refine ⟨A,x₀,hA,hx₀,?_⟩
  intro n c hc H F Ψ hF hEq hΨ hΨEq hΨDer hΨZero r ζ hr hζPrim hζM x hx hx₀le
  have hζ:‖ζ‖=1:=hζPrim.norm'_eq_one (by omega)
  let q:=orderOf (ζ^(d-1))
  have hqPrim:IsPrimitiveRoot (ζ^(d-1)) q:=IsPrimitiveRoot.orderOf _
  have hQr:q∣r:=hqPrim.dvd_of_pow_eq_one r (by rw [←pow_mul,mul_comm, pow_mul,hζPrim.pow_eq_one,one_pow])
  have hq2:2≤q:=by
    have hqne:q≠0:=by intro heq;rw [heq,zero_dvd_iff] at hQr;omega
    by_contra! h;have hq1:q=1:=by omega
    have hh:=hqPrim.pow_eq_one;rw [hq1,pow_one] at hh;exact hζM hh
  have hqr:q≤r:=Nat.le_of_dvd (by omega) hQr
  obtain ⟨z,hz,hmz,_⟩:=boundary_tracked_nonparabolic_point hd hc H hF hEq hζ hζM
  have hPrim':IsPrimitiveRoot (cycleMultiplier d (F ζ) z n) q:=hmz.symm ▸ hqPrim
  obtain ⟨a,ha,hCl⟩:=actual_satellite_component_exists hd hq2 hz hPrim'
  obtain ⟨HC⟩:=hyperbolicComponent_biholomorphic_multiplier_chart hd ha
  rw [connectedComponentIn_eq HC.center_mem] at hCl
  obtain ⟨AChild,FC,hCenter,hFC,hFCeq,hFCinj,hFCRoot,_,_⟩:=actual_child_root_chart hd hq2 HC.center_exact hCl hz hPrim'
  have hChild:=actual_center_mem_locus hd HC.center_exact
  obtain ⟨P,hP,hP1,hPEq,_,hPDer,hPSec,_⟩:=hRoot n q hq2 (F ζ) z hz hPrim' HC.center hChild AChild FC hFC hFCeq hFCRoot
  have hΨζ:ζ∈ball (0:ℂ) (1+e):=mem_ball_zero_iff.2 (by linarith)
  have hΨA:=hΨ ζ hΨζ
  have hΨD0eq:deriv Ψ 0=deriv H.ψ 0:=by
    have heq:Ψ=ᶠ[𝓝 (0:ℂ)] H.ψ:=(isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono hΨEq
    exact heq.deriv_eq
  have hΨD0:deriv Ψ 0≠0:=by rw [hΨD0eq];exact H.ψ_deriv_ne 0 (mem_ball_self one_pos)
  have hDb:∀w∈closedBall (0:ℂ) (1+e/2),‖deriv Ψ w‖≤N*‖deriv Ψ 0‖:=by
    intro w hw;rw [hΨD0eq]
    exact (hΨDer w (mem_closedBall_zero_iff.1 hw)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨_,I,hI,hI0,hIback,hIleft⟩:=hInv Ψ hΨ hΨD0 hDb hΨZero q hq2 ζ hζ hqPrim
  have hΨdn:deriv Ψ ζ≠0:=fun h=>hζM (hΨZero ζ hΨζ h).1
  obtain ⟨hΨ0,hP0,hSat⟩:=actual_satellite_chart_deriv_relation hd hq2 hc hChild H AChild hF hEq hFC hFCeq hζ hqPrim hFCRoot
    hΨA he hs (hΨEq.mono inter_subset_right) (hP 1 (mem_ball_self hR)) hPEq
  let S:=‖deriv AChild.ψ 0‖
  have hS:0<S:=norm_pos_iff.2 (AChild.ψ_deriv_ne 0 (mem_ball_self one_pos))
  have hPt:AnalyticOnNhd ℂ P (ball (1:ℂ) t):=hP.mono (ball_subset_ball (by linarith))
  have hLip:∀μ∈closedBall (1:ℂ) t,‖P μ-P 1‖≤M*S*‖μ-1‖:=fun μ hμ=>(hPSec μ hμ 1 (mem_closedBall_self ht.le)).2
  have hDer:l*S≤‖deriv P 1‖:=(hPDer 1 (by simp;positivity)).1
  obtain ⟨Z,hZ,hZ0,hZd,hZData⟩:=hTransfer q hq2 ζ hζ Ψ P I S hS hΨA hΨdn
    (hP1.trans hΨ0.symm) hPt hLip hDer hSat hI hI0 (fun a ha=>⟨(hIback a ha).1,(hIback a ha).2.2⟩) hIleft
  let U:=fun t:ℂ=>Z ((1+t)^(d-1))
  have hσ1:σ≤1/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hσρ:σ≤ρ/L:=(min_le_right _ _).trans (min_le_right _ _)
  have hMap:∀t∈ball (0:ℂ) σ,(1+t)^(d-1)∈ball (1:ℂ) ρ:=by
    intro t ht
    have htN:=mem_ball_zero_iff.1 ht
    have htw:‖(1:ℂ)+t‖≤2:=by linarith [norm_add_le (1:ℂ) t,htN.trans_le hσ1,(show ‖(1:ℂ)‖=1 from norm_one)]
    have hPow:=norm_pow_sub_pow_le_two htw (by simp:‖(1:ℂ)‖≤2) (d-1)
    rw [one_pow] at hPow
    have hP:‖(1+t)^(d-1)-1‖≤L*‖t‖:=by rw [add_sub_cancel_left] at hPow;exact hPow
    refine mem_ball_iff_norm.2 (hP.trans_lt ?_)
    exact (mul_lt_mul_of_pos_left (htN.trans_le hσρ) hL).trans_eq (by field_simp)
  have hU:DifferentiableOn ℂ U (ball 0 σ):=hZ.differentiableOn.comp (by fun_prop) hMap
  have hUB:∀t∈ball (0:ℂ) σ,‖U t‖≤C*ρ:=fun t ht=>(hZData _ (hMap t ht)).2.2.1.trans
    (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 (hMap t ht)).le hC.le)
  have hU0:U 0=0:=by simp [U,hZ0]
  have hUd:deriv U 0= -((d-1:ℕ):ℂ):=by
    have hg:HasDerivAt (fun t:ℂ=>(1+t)^(d-1)) ((d-1:ℕ):ℂ) 0:=by
      have hP:HasDerivAt (fun x:ℂ=>x^(d-1)) ((d-1:ℕ):ℂ) (1+(0:ℂ)):=by simpa using hasDerivAt_pow (d-1) (1:ℂ)
      exact (hP.comp 0 ((hasDerivAt_id' (0:ℂ)).const_add 1)).congr_deriv (by simp)
    have hZ':HasDerivAt Z (-1:ℂ) ((1+(0:ℂ))^(d-1)):=by
      simpa only [add_zero,one_pow,←hZd] using (hZ 1 (mem_ball_self hρ)).differentiableAt.hasDerivAt
    simpa [U,Function.comp_def] using (hZ'.comp 0 hg).deriv
  obtain ⟨_,_,_,hErr,_⟩:=hTaylor U hU hUB
  let a₀:ℝ:=(q:ℝ)^2/(r:ℝ)^2*x
  have hqR:0<(q:ℝ):=by exact_mod_cast (show 0<q by omega)
  have hrR:0<(r:ℝ):=by exact_mod_cast (show 0<r by omega)
  have hqrR:(q:ℝ)≤r:=by exact_mod_cast hqr
  have hqne:(q:ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
  have hrne:(r:ℂ)≠0:=Nat.cast_ne_zero.2 (by omega)
  have hmne:((d-1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.2 hm.ne'
  have hmR:1≤((d-1:ℕ):ℝ):=by exact_mod_cast hm
  have ha₀:0<a₀:=by unfold a₀;positivity
  have haX:a₀≤x:=by unfold a₀;exact mul_le_of_le_one_left hx.le ((div_le_one (by positivity)).2 (by gcongr))
  have hxσ:x≤σ/2:=hx₀le.trans (min_le_left _ _)
  have hxquarter:x≤1/4:=hx₀le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hxA:x≤1/(1+A):=hx₀le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hxlog:x≤Real.log (1+e)/(2*(1+A)):=hx₀le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let w:ℂ:=1-(a₀:ℂ)
  let μ:=w^(d-1)
  have hAt:((-a₀:ℝ):ℂ)∈ball 0 σ:=by rw [mem_ball_zero_iff,norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos ha₀];linarith
  have hμ:μ∈ball (1:ℂ) ρ:=by simpa [μ,w,sub_eq_add_neg] using hMap _ hAt
  have hChildCap:w∈ball 1 s∩ball 0 1:=by
    constructor
    · rw [mem_ball_iff_norm];change ‖(1:ℂ)-(a₀:ℂ)-1‖<s
      rw [show (1:ℂ)-(a₀:ℂ)-1=-(a₀:ℂ) by ring,norm_neg,norm_real,Real.norm_of_nonneg ha₀.le]
      exact (haX.trans hxσ).trans_lt (by have hh:=min_le_left s (min (1/2:ℝ) (ρ/L));change σ≤s at hh;linarith)
    · rw [mem_ball_zero_iff];change ‖(1:ℂ)-(a₀:ℂ)‖<1
      rw [←ofReal_one,←ofReal_sub,norm_real,Real.norm_of_nonneg (by linarith:0≤1-a₀)];linarith
  have hPμ:P μ∈attractingPeriodLocus d (n*q):=by
    rw [show P μ=AChild.ψ w from hPEq hChildCap]
    obtain ⟨b,hb,hbM⟩:=hChild
    exact attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn ⟨n*q,b,hb.periodic,hbM⟩) ⟨b,hb,hbM⟩ (AChild.ψ_maps hChildCap.2)
  have hErrA:=hErr _ hAt
  rw [hU0,hUd,zero_add,norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos ha₀] at hErrA
  have hErrA':‖Z μ-((d-1:ℕ):ℂ)*(a₀:ℂ)‖≤K*a₀^2:=by simpa [U,μ,w,sub_eq_add_neg] using hErrA
  let Δ:=((r:ℂ)^2/(((d-1:ℕ):ℂ)*(q:ℂ)^2))*Z μ-(x:ℂ)
  have hΔ:Δ=((r:ℂ)^2/(((d-1:ℕ):ℂ)*(q:ℂ)^2))*(Z μ-((d-1:ℕ):ℂ)*(a₀:ℂ)):=by
    unfold Δ a₀;push_cast;field_simp [hqne,hrne,hmne] <;> ring
  have hΔB:‖Δ‖≤A*x^2:=by
    rw [hΔ,norm_mul,norm_div,norm_mul,norm_pow,norm_pow,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_natCast]
    calc _≤(r:ℝ)^2/(((d-1:ℕ):ℝ)*(q:ℝ)^2)*(K*a₀^2):=mul_le_mul_of_nonneg_left hErrA' (by positivity)
         _=K*(((q:ℝ)^2/(r:ℝ)^2)/((d-1:ℕ):ℝ))*x^2:=by unfold a₀;field_simp <;> ring
         _≤A*x^2:=by
           have h1:(q:ℝ)^2/(r:ℝ)^2≤1:=(div_le_one (by positivity)).2 (by gcongr)
           have h2:((q:ℝ)^2/(r:ℝ)^2)/((d-1:ℕ):ℝ)≤1:=(div_le_one (by linarith:0<((d-1:ℕ):ℝ))).2 (h1.trans hmR)
           have h3:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by linarith:0≤K)) (sq_nonneg x)
           simpa [A] using h3
  have hExp: ((x:ℂ)+Δ)/(r:ℂ)^2=Z μ/(((d-1:ℕ):ℂ)*(q:ℂ)^2):=by unfold Δ;field_simp [hqne,hrne,hmne] <;> ring
  have hPoint:ζ*Complex.exp (((x:ℂ)+Δ)/(r:ℂ)^2)=I (P μ):=by
    rw [hExp,(hZData μ hμ).2.2.2.2]
    field_simp [hζPrim.ne_zero (by omega:r≠0)]
  refine ⟨q,hq2,hQr,Δ,hΔB,?_,?_⟩
  · rw [mem_ball_zero_iff,norm_mul,hζ,one_mul,Complex.norm_exp,←Real.lt_log_iff_exp_lt (by linarith)]
    have hR2:1≤(r:ℝ)^2:=by nlinarith [show 1≤(r:ℝ) by exact_mod_cast (show 1≤r by omega)]
    calc _≤‖((x:ℂ)+Δ)/(r:ℂ)^2‖:=re_le_norm _
         _≤x+A*x^2:=by
           rw [norm_div,norm_pow,Complex.norm_natCast]
           refine (div_le_self (norm_nonneg _) hR2).trans ?_
           exact (norm_add_le _ _).trans (by rw [norm_real,Real.norm_of_nonneg hx.le];linarith)
         _≤2*x:=by
           have hh:= (le_div_iff₀ (by linarith:0<1+A)).1 hxA
           nlinarith
         _<Real.log (1+e):=by
           have hh:= (le_div_iff₀ (by positivity:0<2*(1+A))).1 hxlog
           have hAx:0<A*x:=mul_pos (by unfold A;linarith) hx
           nlinarith
  · rw [hPoint,(hZData μ hμ).1];exact hPμ

end GeneralMultibrot.UnboundedMovingSuccessor
