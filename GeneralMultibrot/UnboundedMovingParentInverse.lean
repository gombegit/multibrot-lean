/-
Private GeneralMultibrot research development.
Uniform large-denominator attachment child component image in its
actual parent's local normalized chart; retains the exact marked inverse
at the attachment (the earlier verified ExtendedTransfer proof).
-/
module
public import GeneralMultibrot.UnboundedParentChildStrip

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedMovingParentInverse
open UnboundedParameterChart UnboundedParentChildStrip UnboundedParentLocalInverse
open UnboundedGlobalCollar
set_option maxHeartbeats 1400000

/-- Every point of the entire closure of a newly attached hyperbolic
component, in particular its actual center, lies in the parent's
relative inverse disk for large denominator. The inverse coordinate
distance from the attachment is O(k⁻²), uniformly even near co-roots.
Only the common regular collar is consumed as a remaining field. -/
theorem actual_marked_extended_parent_inverse {d : ℕ} (hd : 2≤d)
    (hAnn : UniformAnnularNoncriticality d) {A:ℝ}(hA:0≤A) :
    ∃ ε K C : ℝ,0<ε ∧ 0<K ∧ 0<C ∧
      ∀ p k : ℕ,2≤k→K<(k:ℝ)→∀ cPar cChild : ℂ,
      cPar∈attractingPeriodLocus d p→cChild∈attractingPeriodLocus d (p*k)→
      ∀ (APar : HyperbolicMultiplierChart d p cPar) (AChild : HyperbolicMultiplierChart d (p*k) cChild),
      ∀ (FPar FChild : ℂ→ℂ),
      ContinuousOn FPar (closedBall (0:ℂ) 1)→EqOn FPar APar.ψ (ball 0 1)→
      ContinuousOn FChild (closedBall (0:ℂ) 1)→EqOn FChild AChild.ψ (ball 0 1)→
      ∀ ζ : ℂ,‖ζ‖=1→IsPrimitiveRoot (ζ^(d-1)) k→FChild 1=FPar ζ→
      ∃ Ψ I : ℂ→ℂ, Ψ ζ=FPar ζ ∧ EqOn Ψ APar.ψ (ball 0 1) ∧
      AnalyticOnNhd ℂ Ψ (ball (0:ℂ) (1+ε)) ∧ I (FChild 1)=ζ ∧
      (∀ a:ℂ,(a∈closure (connectedComponentIn (hyperbolicLocus d) cChild)∨
          ‖a-FChild 1‖≤A*‖deriv AChild.ψ 0‖)→
        AnalyticAt ℂ I a ∧ Ψ (I a)=a ∧ ‖I a-ζ‖≤C/(k:ℝ)^2) := by
  have hm : 0<d-1 := by omega
  obtain ⟨ε,D,hε,hD,hGlobal⟩ := actual_uniform_global_component_collar_regular
    UnboundedPunctureCharts.actual_cuspUniformization UnboundedPuncturedHalfplaneArea.actual_GaussBonnet hd hAnn
  let N := max 1 (4*D/ε)
  obtain ⟨δ,l0,hδ,hl0,hInv⟩ := uniform_attachment_local_inverse hm hε (le_max_left 1 (4*D/ε))
  obtain ⟨R,l,M,t,hR,hl,hM,ht,htR,hRoot⟩ := UnboundedRootUnconditional.actual_uniform_satellite_root_chart hd
  let B:=max (2*D) A
  have hB:0<B:=(by positivity:0<2*D).trans_le (le_max_left _ _)
  let K := 4*B/(δ*l)
  let C := 2*B/l
  have hK : 0<K := by dsimp [K];positivity
  have hC : 0<C := by dsimp [C];positivity
  let s := min (1/2:ℝ) (R/(((d-1:ℕ):ℝ)*2^(d-1)))
  have hs : 0<s := by dsimp [s];have h : 0<((d-1:ℕ):ℝ) := Nat.cast_pos.2 hm;positivity
  refine ⟨ε,K,C,hε,hK,hC,?_⟩
  intro p k hk hkK cPar cChild hcPar hcChild APar AChild FPar FChild hFPar hEqPar hFChild hEqChild ζ hζ hξ hAttach
  have hkR : 0<(k:ℝ) := Nat.cast_pos.2 (by omega)
  have hmR : 1≤((d-1:ℕ):ℝ) := by exact_mod_cast hm
  have hξ1 : ζ^(d-1)≠1 := by
    intro he
    have hv := hξ.dvd_of_pow_eq_one 1 (by rw [he,one_pow])
    exact (by omega : ¬ k≤1) (Nat.le_of_dvd one_pos hv)
  obtain ⟨z,hz,hmz,_⟩ := boundary_tracked_nonparabolic_point hd hcPar APar hFPar hEqPar hζ hξ1
  have hμ : IsPrimitiveRoot (cycleMultiplier d (FPar ζ) z p) k := hmz.symm ▸ hξ
  obtain ⟨Ψ,hΨ,hΨEq,hΨB,hΨDer,hΨDiam,hΨZero⟩ := hGlobal p cPar hcPar APar
  have hΨζ : ζ∈ball (0:ℂ) (1+ε) := mem_ball_zero_iff.2 (hζ.trans_lt (by linarith))
  have hΨA := hΨ ζ hΨζ
  have hΨD0eq : deriv Ψ 0=deriv APar.ψ 0 := by
    have he : Ψ=ᶠ[𝓝 (0:ℂ)] APar.ψ := (isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono hΨEq
    exact he.deriv_eq
  have hΨD0 : deriv Ψ 0≠0 := by rw [hΨD0eq];exact APar.ψ_deriv_ne 0 (mem_ball_self one_pos)
  have hDb : ∀ w∈closedBall (0:ℂ) (1+ε/2),‖deriv Ψ w‖≤N*‖deriv Ψ 0‖ := by
    intro w hw
    rw [hΨD0eq]
    exact (hΨDer w (mem_closedBall_zero_iff.1 hw)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨hLow,I,hI,hI0,hIback,hIleft⟩ := hInv Ψ hΨ hΨD0 hDb hΨZero k hk ζ hζ hξ
  have hΨdn : deriv Ψ ζ≠0 := fun h=>hξ1 (hΨZero ζ hΨζ h).1
  obtain ⟨P,hP,hP0,hPEq,hPMarks,hPDer,hPSec,hPInj⟩ := hRoot p k hk (FPar ζ) z hz hμ
    cChild hcChild AChild FChild hFChild hEqChild hAttach
  obtain ⟨hΨ0,hP1,hSat⟩ := actual_satellite_chart_deriv_relation hd hk hcPar hcChild APar AChild
    hFPar hEqPar hFChild hEqChild hζ hξ hAttach hΨA hε hs
    (hΨEq.mono inter_subset_right) (hP 1 (mem_ball_self hR)) hPEq
  let S := ‖deriv AChild.ψ 0‖
  let E := ‖deriv Ψ ζ‖
  have hS : 0<S := norm_pos_iff.2 (AChild.ψ_deriv_ne 0 (mem_ball_self one_pos))
  have hE : 0<E := norm_pos_iff.2 hΨdn
  have hL : l*S≤‖deriv P 1‖ := (hPDer 1 (by simp;positivity)).1
  have hSatN := congrArg norm hSat
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast,norm_mul,norm_neg,hζ,one_mul] at hSatN
  change (k:ℝ)^2*((d-1:ℕ):ℝ)*‖deriv P 1‖=E at hSatN
  have hScale : (k:ℝ)^2*(l*S)≤E := by
    have h := mul_le_mul_of_nonneg_right hmR (norm_nonneg (deriv P 1))
    simp only [one_mul] at h
    exact (mul_le_mul_of_nonneg_left (hL.trans h) (sq_nonneg (k:ℝ))).trans_eq (by rw [← hSatN];ring)
  have hScale' : S≤E/(l*(k:ℝ)^2) := (le_div_iff₀ (by positivity)).2 (by nlinarith only [hScale])
  obtain ⟨ΨChild,hΨChild,hΨChildEq,hΨChildB,hΨChildDer,hΨChildDiam,hΨChildZero⟩ :=
    hGlobal (p*k) cChild hcChild AChild
  let H := connectedComponentIn (hyperbolicLocus d) cChild
  have hBound : H⊆closedBall (AChild.ψ 0) (D*S) := by
    intro a ha
    have hχ : AChild.χ a∈ball (0:ℂ) 1 := AChild.χ_maps ha
    have hwa := hΨChildB (AChild.χ a) (ball_subset_ball (by linarith) hχ)
    rw [hΨChildEq hχ,AChild.right_inverse ha] at hwa
    exact mem_closedBall_iff_norm.2 hwa
  have hClBound := closure_minimal hBound isClosed_closedBall
  have hRootCl : FChild 1∈closure H := by
    let L := 𝓝[ball (0:ℂ) 1] (1:ℂ)
    have hcl : (1:ℂ)∈closure (ball (0:ℂ) 1) := by
      rw [closure_ball _ (by norm_num : (1:ℝ)≠0)]
      exact mem_closedBall_zero_iff.2 (by simp)
    haveI : L.NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hlimit : Tendsto FChild L (𝓝 (FChild 1)) :=
      (hFChild 1 (mem_closedBall_zero_iff.2 (by simp))).tendsto.mono_left
        (nhdsWithin_mono _ ball_subset_closedBall)
    have hself : ∀ᶠ w in L,w∈ball (0:ℂ) 1 := self_mem_nhdsWithin
    exact mem_closure_of_tendsto hlimit (hself.mono (fun w hw=>hEqChild hw ▸ AChild.ψ_maps hw))
  have hrootb := mem_closedBall_iff_norm.1 (hClBound hRootCl)
  rw [hAttach,← hΨ0] at hrootb
  refine ⟨Ψ,I,hΨ0,hΨEq,hΨ,by rw [hAttach,←hΨ0];exact hI0,?_⟩
  intro a ha
  have hDist : ‖a-Ψ ζ‖≤B*S := by
    rcases ha with ha|ha
    · have hAb := mem_closedBall_iff_norm.1 (hClBound ha)
      have hh := norm_sub_le (a-AChild.ψ 0) (Ψ ζ-AChild.ψ 0)
      rw [show a-AChild.ψ 0-(Ψ ζ-AChild.ψ 0)=a-Ψ ζ by ring] at hh
      exact (show ‖a-Ψ ζ‖≤2*D*S by linarith).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS.le)
    · rw [hΨ0,←hAttach]
      exact ha.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hS.le)
  have hBall : a∈ball (Ψ ζ) (δ*E/(4*k)) := by
    apply mem_ball_iff_norm.2
    have hK' : 4*B<(k:ℝ)*(δ*l) := (div_lt_iff₀ (by positivity : 0<δ*l)).1 hkK
    calc
      _≤B*S := hDist
      _≤B*(E/(l*(k:ℝ)^2)) := mul_le_mul_of_nonneg_left hScale' hB.le
      _<δ*E/(4*(k:ℝ)) := by
        apply (lt_div_iff₀ (by positivity : 0<4*(k:ℝ))).2
        rw [show B*(E/(l*(k:ℝ)^2))*(4*k)= (4*B)*(E/(l*(k:ℝ))) by field_simp <;> ring]
        have h := mul_lt_mul_of_pos_right hK' (by positivity : 0<E/(l*(k:ℝ)))
        refine h.trans_eq ?_
        field_simp <;> ring
  have hback := hIback a hBall
  refine ⟨hI a hBall,hback.1,?_⟩
  calc
    _≤2*‖a-Ψ ζ‖/E := hback.2.2
    _≤2*(B*S)/E := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hDist (by norm_num)) hE.le
    _≤2*(B*(E/(l*(k:ℝ)^2)))/E := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hScale' hB.le) (by norm_num)) hE.le
    _=C/(k:ℝ)^2 := by dsimp [C];field_simp <;> ring

end GeneralMultibrot.UnboundedMovingParentInverse
