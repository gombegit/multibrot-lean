/- True old vertex over the entire actual child closure and a uniform
relative physical collar. The inverse-coordinate and actual marked
parent-cycle lift combine to give the O(k^-2) inverse multiplier. -/
module
public import GeneralMultibrot.UnboundedMovingParentInverse
public import GeneralMultibrot.UnboundedActualParentCapMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedMovingParentInverse GeneralMultibrot.UnboundedActualParentCapMark
open GeneralMultibrot.UnboundedMarkedMultiplierCover GeneralMultibrot.UnboundedA2
namespace GeneralMultibrot.UnboundedMovingOldMark
set_option maxHeartbeats 1200000

theorem actual_uniform_moving_old_mark {d:ℕ}(hd:2≤d){A:ℝ}(hA:0≤A):
    ∃ K C:ℝ,1≤K∧1≤C∧
    ∀ p k:ℕ,2≤k→K<(k:ℝ)→∀ cPar cChild:ℂ,
      cPar∈attractingPeriodLocus d p→cChild∈attractingPeriodLocus d (p*k)→
      ∀(APar:HyperbolicMultiplierChart d p cPar)(AChild:HyperbolicMultiplierChart d (p*k) cChild)
        (FPar FChild:ℂ→ℂ),
      ContinuousOn FPar (closedBall (0:ℂ) 1)→EqOn FPar APar.ψ (ball 0 1)→
      ContinuousOn FChild (closedBall (0:ℂ) 1)→EqOn FChild AChild.ψ (ball 0 1)→
      ∀ζ z₀:ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→FChild 1=FPar ζ→
      ExactPeriodicPoint d (FChild 1) z₀ p→cycleMultiplier d (FChild 1) z₀ p=ζ^(d-1)→
      ∃ B:ℂ→ℂ,B (FChild 1)=z₀∧∀ a:ℂ,
        (a∈closure (connectedComponentIn (hyperbolicLocus d) cChild)∨
          ‖a-FChild 1‖≤A*‖deriv AChild.ψ 0‖)→
        AnalyticAt ℂ B a∧ExactPeriodicPoint d a (B a) p∧
        ‖(cycleMultiplier d a (B a) p)⁻¹-(ζ^(d-1))⁻¹‖≤C/(k:ℝ)^2:=by
  obtain ⟨e,K₀,M,he,hK₀,hM,hTransfer⟩:=actual_marked_extended_parent_inverse hd
    (actual_uniform_annular_noncriticality hd) hA
  obtain ⟨δ,hδ,hCap⟩:=uniform_actual_parent_cap_mark hd he
  let N:ℝ:=((d-1:ℕ):ℝ)*2^(d-1)
  have hN:0<N:=by
    have hh:0<((d-1:ℕ):ℝ):=by exact_mod_cast (show 0<d-1 by omega)
    unfold N;positivity
  let K:=1+K₀+2*M+M/δ+2*N*M
  let C:=1+2*N*M
  have hK:1≤K:=by unfold K;linarith [div_nonneg hM.le hδ.le,mul_nonneg hN.le hM.le]
  have hC:1≤C:=by unfold C;nlinarith [mul_nonneg hN.le hM.le]
  refine ⟨K,C,hK,hC,?_⟩
  intro p k hk hkK cPar cChild hcPar hcChild APar AChild FPar FChild hFPar hEqPar hFChild hEqChild ζ z₀ hζ hPrim hAttach hz hμ
  have hkR:0<(k:ℝ):=Nat.cast_pos.2 (by omega)
  have hkR1:1≤(k:ℝ):=by exact_mod_cast (show 1≤k by omega)
  have hkK₀:K₀<(k:ℝ):=by unfold K at hkK;nlinarith [div_nonneg hM.le hδ.le]
  obtain ⟨Ψ,I,hΨ0,hΨEq,hΨ,hI0,hI⟩:=hTransfer p k hk hkK₀ cPar cChild hcPar hcChild APar AChild
    FPar FChild hFPar hEqPar hFChild hEqChild ζ hζ hPrim hAttach
  obtain ⟨Z,hZ,hZ0,hZM⟩:=hCap p k hk cPar hcPar APar FPar Ψ hFPar hEqPar hΨ hΨEq ζ z₀
    hζ hPrim (hAttach ▸ hz) (hAttach ▸ hμ)
  let B:=Z∘I
  refine ⟨B,by simp [B,hI0,hZ0],?_⟩
  intro a ha
  obtain ⟨hIa,hIback,hNear⟩:=hI a ha
  have hCapDist:‖I a-ζ‖<δ/(k:ℝ):=by
    refine hNear.trans_lt ?_
    rw [div_lt_iff₀ (sq_pos_of_pos hkR)]
    have h:= (div_lt_iff₀ hδ).1 (show M/δ<(k:ℝ) from by unfold K at hkK;nlinarith)
    convert h using 1 <;> field_simp [hkR.ne'] <;> ring
  have hIn: I a∈ball ζ (δ/k):=mem_ball_iff_norm.2 hCapDist
  have hm:=hZM _ hIn
  have hP:ExactPeriodicPoint d a (B a) p:=by simpa only [hIback,B,Function.comp_apply] using hm.1
  have hMult:cycleMultiplier d a (B a) p=(I a)^(d-1):=by simpa only [hIback,B,Function.comp_apply] using hm.2
  have hI2:‖I a‖≤2:=by
    have h:=norm_add_le (I a-ζ) ζ
    rw [sub_add_cancel,hζ] at h
    have hb:M/(k:ℝ)^2≤1:=by
      rw [div_le_one (sq_pos_of_pos hkR)]
      unfold K at hkK
      nlinarith [div_nonneg hM.le hδ.le]
    linarith
  have hPow:=norm_pow_sub_pow_le_two hI2 (hζ.trans_le (by norm_num)) (d-1)
  change ‖(I a)^(d-1)-ζ^(d-1)‖≤N*‖I a-ζ‖ at hPow
  have hDiff:‖(I a)^(d-1)-ζ^(d-1)‖≤N*M/(k:ℝ)^2:=
    hPow.trans (by rw [mul_div_assoc];gcongr)
  have hHalf:N*M/(k:ℝ)^2≤1/2:=by
    rw [div_le_iff₀ (sq_pos_of_pos hkR)]
    unfold K at hkK
    nlinarith [div_nonneg hM.le hδ.le]
  have hNorm:‖ζ^(d-1)‖=1:=by rw [norm_pow,hζ,one_pow]
  have hLow:1/2≤‖(I a)^(d-1)‖:=by
    have h:=norm_add_le (ζ^(d-1)-(I a)^(d-1)) ((I a)^(d-1))
    rw [sub_add_cancel,hNorm,norm_sub_rev] at h
    linarith [hDiff.trans hHalf]
  have hInv:‖((I a)^(d-1))⁻¹‖≤2:=by
    rw [norm_inv,inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hNe:((I a)^(d-1))≠0:=norm_ne_zero_iff.1 (by linarith)
  have hζNe:ζ^(d-1)≠0:=norm_ne_zero_iff.1 (by rw [hNorm];norm_num)
  have hEq:((I a)^(d-1))⁻¹-(ζ^(d-1))⁻¹=
      (ζ^(d-1)-(I a)^(d-1))*(((I a)^(d-1))⁻¹*(ζ^(d-1))⁻¹):=by field_simp [hNe,hζNe] <;> ring
  refine ⟨(hZ _ hIn).comp hIa,hP,?_⟩
  have hζInv:‖(ζ^(d-1))⁻¹‖=1:=by rw [norm_inv,hNorm,inv_one]
  rw [hMult,hEq,norm_mul,norm_mul,hζInv,mul_one,norm_sub_rev]
  calc
    _≤(N*M/(k:ℝ)^2)*2:=mul_le_mul hDiff hInv (norm_nonneg _) (by positivity)
    _≤C/(k:ℝ)^2:=by unfold C;rw [div_mul_eq_mul_div];gcongr;linarith

end GeneralMultibrot.UnboundedMovingOldMark
