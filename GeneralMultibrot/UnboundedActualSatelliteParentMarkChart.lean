/- Uniform actual old parent mark in the genuine child multiplier chart. -/
module
public import GeneralMultibrot.UnboundedActualParentCapMark
public import GeneralMultibrot.UnboundedRootUnconditional
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualSatelliteParentMarkChart
open UnboundedActualParentCapMark UnboundedGlobalCollar UnboundedA2
open UnboundedParameterChart UnboundedParentLocalInverse UnboundedParentChildStrip
open UnboundedRootUnconditional
set_option maxHeartbeats 2000000

theorem actual_uniform_parent_mark_at_satellite {d : ℕ} (hd : 2≤d) :
    ∃ R ρ σ : ℝ,0<R∧0<ρ∧0<σ∧ρ≤R∧
      ∀ p k : ℕ,2≤k→∀ cPar cChild : ℂ,
      cPar∈attractingPeriodLocus d p→cChild∈attractingPeriodLocus d (p*k)→
      ∀ APar : HyperbolicMultiplierChart d p cPar,∀ AChild : HyperbolicMultiplierChart d (p*k) cChild,
      ∀ FPar FChild : ℂ→ℂ,ContinuousOn FPar (closedBall (0:ℂ) 1)→EqOn FPar APar.ψ (ball 0 1)→
      ContinuousOn FChild (closedBall (0:ℂ) 1)→EqOn FChild AChild.ψ (ball 0 1)→
      ∀ ζ z₀ : ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→FChild 1=FPar ζ→
      ExactPeriodicPoint d (FChild 1) z₀ p→cycleMultiplier d (FChild 1) z₀ p=ζ^(d-1)→
      ∃ P B : ℂ→ℂ,AnalyticOnNhd ℂ P (ball 1 R)∧P 1=FChild 1∧
        EqOn (fun w : ℂ=>P (w^(d-1))) AChild.ψ (ball 1 σ∩ball 0 1)∧
        AnalyticOnNhd ℂ B (ball 1 ρ)∧B 1=z₀∧∀ μ∈ball (1:ℂ) ρ,
          ExactPeriodicPoint d (P μ) (B μ) p := by
  have hAnn := actual_uniform_annular_noncriticality hd
  have hm : 0<d-1 := by omega
  obtain ⟨e,D,he,hD,hGlobal⟩ := actual_uniform_global_component_collar_regular
    UnboundedPunctureCharts.actual_cuspUniformization UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd hAnn
  let N := max 1 (4*D/e)
  obtain ⟨δ,l₀,hδ,hl₀,hInv⟩ := uniform_attachment_local_inverse hm he (le_max_left 1 (4*D/e))
  obtain ⟨δcap,hδcap,hCap⟩ := uniform_actual_parent_cap_mark hd he
  obtain ⟨R,l,M,t,hR,hl,hM,ht,htR,hRoot⟩ := actual_uniform_satellite_root_chart hd
  let σ := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  have hσ : 0<σ := by unfold σ;have h : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 hm;positivity
  let A := M/l
  have hA : 0<A := div_pos hM hl
  let ρ := min t (min (δ/(8*A)) (δcap/(4*A)))
  have hρ : 0<ρ := lt_min ht (lt_min (by positivity) (by positivity))
  have hρt : ρ≤t := min_le_left _ _
  have hρR : ρ≤R := hρt.trans (htR.trans (by linarith))
  have hρδ : ρ≤δ/(8*A) := (min_le_right _ _).trans (min_le_left _ _)
  have hρcap : ρ≤δcap/(4*A) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨R,ρ,σ,hR,hρ,hσ,hρR,?_⟩
  intro p k hk cPar cChild hcPar hcChild APar AChild FPar FChild hFPar hEqPar hFChild hEqChild ζ z₀ hζ hξ hAttach hz hμ
  have hk0 : 0<k := by omega
  have hkR : 0<(k:ℝ) := Nat.cast_pos.2 hk0
  have hkR2 : 2≤(k:ℝ) := by exact_mod_cast hk
  have hξ1 : ζ^(d-1)≠1 := by
    intro he
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos (hξ.dvd_of_pow_eq_one 1 (by rw [he,one_pow])))
  have hPrim : IsPrimitiveRoot (cycleMultiplier d (FChild 1) z₀ p) k := hμ.symm ▸ hξ
  obtain ⟨Ψ,hΨ,hΨEq,hΨB,hΨDer,hΨDiam,hΨZero⟩ := hGlobal p cPar hcPar APar
  have hΨζ : ζ∈ball (0:ℂ) (1+e) := mem_ball_zero_iff.2 (hζ.trans_lt (by linarith))
  have hΨA := hΨ ζ hΨζ
  have hΨD0eq : deriv Ψ 0=deriv APar.ψ 0 := by
    have he : Ψ=ᶠ[𝓝 (0:ℂ)] APar.ψ := (isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono hΨEq
    exact he.deriv_eq
  have hΨD0 : deriv Ψ 0≠0 := by rw [hΨD0eq];exact APar.ψ_deriv_ne 0 (mem_ball_self one_pos)
  have hDb : ∀ w∈closedBall (0:ℂ) (1+e/2),‖deriv Ψ w‖≤N*‖deriv Ψ 0‖ := by
    intro w hw
    rw [hΨD0eq]
    exact (hΨDer w (mem_closedBall_zero_iff.1 hw)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨_,I,hI,hI0,hIback,hIleft⟩ := hInv Ψ hΨ hΨD0 hDb hΨZero k hk ζ hζ hξ
  have hΨdn : deriv Ψ ζ≠0 := fun h=>hξ1 (hΨZero ζ hΨζ h).1
  obtain ⟨P,hP,hP0,hPEq,hPMarks,hPDer,hPSec,hPInj⟩ := hRoot p k hk (FChild 1) z₀ hz hPrim
    cChild hcChild AChild FChild hFChild hEqChild rfl
  have hP1A := hP 1 (mem_ball_self hR)
  obtain ⟨hΨ0,hPRoot,hSat⟩ := actual_satellite_chart_deriv_relation hd hk hcPar hcChild APar AChild
    hFPar hEqPar hFChild hEqChild hζ hξ hAttach hΨA he hσ
    (hΨEq.mono inter_subset_right) hP1A hPEq
  have hzPar : ExactPeriodicPoint d (FPar ζ) z₀ p := by rw [←hAttach];exact hz
  have hμPar : cycleMultiplier d (FPar ζ) z₀ p=ζ^(d-1) := by rw [←hAttach];exact hμ
  obtain ⟨Z,hZa,hZ0,hZM⟩ := hCap p k hk cPar hcPar APar FPar Ψ hFPar hEqPar hΨ hΨEq ζ z₀ hζ hξ hzPar hμPar
  let S := ‖deriv AChild.ψ 0‖
  let E := ‖deriv Ψ ζ‖
  have hS : 0<S := norm_pos_iff.2 (AChild.ψ_deriv_ne 0 (mem_ball_self one_pos))
  have hE : 0<E := norm_pos_iff.2 hΨdn
  have hL : l*S≤‖deriv P 1‖ := (hPDer 1 (by simp;positivity)).1
  have hSatN := congrArg norm hSat
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast,norm_mul,norm_neg,hζ,one_mul] at hSatN
  change (k:ℝ)^2*((d-1:ℕ):ℝ)*‖deriv P 1‖=E at hSatN
  have hmR : 1≤((d-1:ℕ):ℝ) := by exact_mod_cast hm
  have hscale : (k:ℝ)^2*(l*S)≤E := by
    calc _ ≤ (k:ℝ)^2*‖deriv P 1‖ := mul_le_mul_of_nonneg_left hL (sq_nonneg _)
      _ ≤ (k:ℝ)^2*(((d-1:ℕ):ℝ)*‖deriv P 1‖) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) hmR) (sq_nonneg _)
      _=E := by rw [←hSatN];ring
  have hratio : M*S≤A*E/(k:ℝ)^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hkR)]
    have hh := mul_le_mul_of_nonneg_left hscale hA.le
    have hAl : A*l=M := by unfold A;field_simp
    calc M*S*(k:ℝ)^2 = A*((k:ℝ)^2*(l*S)) := by rw [show A*((k:ℝ)^2*(l*S))=(A*l)*S*(k:ℝ)^2 by ring,hAl]
      _ ≤ A*E := hh
  have hPI : ∀ μ∈ball (1:ℂ) ρ,P μ∈ball (Ψ ζ) (δ*E/(4*k)) := by
    intro μ hμ
    have hμn := mem_ball_iff_norm.1 hμ
    have hL := (hPSec μ (ball_subset_closedBall (ball_subset_ball hρt hμ)) 1 (mem_closedBall_self ht.le)).2
    rw [hP0,hAttach,←hΨ0] at hL
    have hL' := hL.trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
    have h1 : A*E/(k:ℝ)^2*‖μ-1‖ < A*E/(k:ℝ)^2*(δ/(8*A)) := mul_lt_mul_of_pos_left (hμn.trans_le hρδ) (by positivity)
    have h2 : A*E/(k:ℝ)^2*(δ/(8*A)) < δ*E/(4*k) := by
      field_simp [hA.ne',hkR.ne']
      nlinarith [mul_pos hδ hE]
    exact mem_ball_iff_norm.2 (hL'.trans_lt (h1.trans h2))
  have hCapI : ∀ μ∈ball (1:ℂ) ρ,I (P μ)∈ball ζ (δcap/k) := by
    intro μ hμ
    have hL := (hIback (P μ) (hPI μ hμ)).2.2
    have hμn := mem_ball_iff_norm.1 hμ
    have hLP := (hPSec μ (ball_subset_closedBall (ball_subset_ball hρt hμ)) 1 (mem_closedBall_self ht.le)).2
    rw [hP0,hAttach,←hΨ0] at hLP
    have hh : ‖P μ-Ψ ζ‖≤A*E/(k:ℝ)^2*‖μ-1‖ := hLP.trans (mul_le_mul_of_nonneg_right hratio (norm_nonneg _))
    have hH : 2*‖P μ-Ψ ζ‖/E≤2*(A*E/(k:ℝ)^2*‖μ-1‖)/E := by gcongr
    have hBound : 2*(A*E/(k:ℝ)^2*‖μ-1‖)/E < δcap/(k:ℝ) := by
      have hx := (hμn.trans_le hρcap)
      have hx' : ‖μ-1‖*(4*A)<δcap := (lt_div_iff₀ (show 0<(4:ℝ)*A by positivity)).1 hx
      calc
        2*(A*E/(k:ℝ)^2*‖μ-1‖)/E = (2*A*‖μ-1‖)/(k:ℝ)^2 := by field_simp [hE.ne',hkR.ne'] <;> ring
        _ < (δcap/2)/(k:ℝ)^2 := div_lt_div_of_pos_right (by nlinarith) (sq_pos_of_pos hkR)
        _ ≤ δcap/(k:ℝ) := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hkR) hkR]
          nlinarith [mul_nonneg (mul_nonneg hδcap.le hkR.le) (show 0≤(k:ℝ)-1/2 by linarith)]
    exact mem_ball_iff_norm.2 (hL.trans_lt (hH.trans_lt hBound))
  let B := fun μ=>Z (I (P μ))
  have hBa : AnalyticOnNhd ℂ B (ball 1 ρ) := by
    intro μ hμ
    exact AnalyticAt.comp_of_eq (g:=Z) (hZa _ (hCapI μ hμ))
      (AnalyticAt.comp_of_eq (g:=I) (hI _ (hPI μ hμ)) (hP μ (ball_subset_ball hρR hμ)) rfl) rfl
  have hB0 : B 1=z₀ := by unfold B;rw [hP0,hAttach,←hΨ0,hI0,hZ0]
  refine ⟨P,B,hP,hP0,hPEq,hBa,hB0,?_⟩
  intro μ hμ
  have hh := (hZM _ (hCapI μ hμ)).1
  rw [(hIback _ (hPI μ hμ)).1] at hh
  exact hh

end GeneralMultibrot.UnboundedActualSatelliteParentMarkChart
