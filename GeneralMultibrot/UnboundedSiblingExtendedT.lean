/- Actual extended sibling collar in the marked parent reciprocal-log coordinate.
Derived from the same physical inverse chart and relative child radius as
the whole-component bound, including a uniform analytic cap beyond it. -/
module
public import GeneralMultibrot.UnboundedSiblingTLocalization
public import GeneralMultibrot.UnboundedSiblingExtendedTransfer
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedSiblingExtendedT
open UnboundedParameterChart UnboundedSiblingTLocalization UnboundedSiblingExtendedTransfer
open UnboundedParentChildStrip UnboundedMarkedMultiplierCover UnboundedGlobalCollar
set_option maxHeartbeats 2100000
theorem actual_sibling_extended_T_localization {d : ℕ} (hd : 2≤d)
    (hAnn : UniformAnnularNoncriticality d) {A εX:ℝ}(hA:0≤A)(hεX:0<εX) :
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
        (∀ a:ℂ,(a∈closure (connectedComponentIn (hyperbolicLocus d) cSibling)∨
          ‖a-FSib 1‖≤A*‖deriv ASib.ψ 0‖)→
          ∃ μ∈ball (1:ℂ) (min R εX),P μ=a ∧ Complex.log μ≠0 ∧ ‖T (Complex.log μ)-(k:ℂ)‖≤B) := by
  have hm : 0<d-1 := by omega
  obtain ⟨ε,K0,C,hε,hK0,hC,hTransfer⟩ := actual_large_satellite_extended_parent_transfer hd hAnn hA
  obtain ⟨R,l,M,t,hR,hl,hM,ht,htR,hRoot⟩ := UnboundedRootUnconditional.actual_uniform_satellite_root_chart hd
  let D := ((d-1:ℕ):ℝ)*2^(d-1)
  have hD : 0<D := by dsimp [D];have h : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 hm;positivity
  let s := min (1/2:ℝ) (R/D)
  have hs : 0<s := lt_min (by norm_num) (div_pos hR hD)
  let v := min s (ε/2)
  have hv : 0<v := lt_min hs (half_pos hε)
  have hvs : v≤s := min_le_left _ _
  have hvε : v≤ε/2 := min_le_right _ _
  obtain ⟨K1,B,hK1,hB,hT⟩ := parent_root_coordinate_near_one_over_k hm hC hv (lt_min hR hεX)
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

end GeneralMultibrot.UnboundedSiblingExtendedT
