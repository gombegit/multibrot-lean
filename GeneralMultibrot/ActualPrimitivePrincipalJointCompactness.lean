/- Joint compactness of the exact principal straightening family,
with the same bounded support, coefficient bound, and both forward
and inverse limits. -/
module
public import GeneralMultibrot.ActualPrimitiveMovingJointCompactness
public import GeneralMultibrot.ActualPrimitivePrincipalCompactness
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot
open NoWanderingDomains
open GeneralMultibrot.ActualPrimitivePrincipalCompactness
open GeneralMultibrot.ActualPrimitiveMovingJointCompactness
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.RigidityLocalQC GeneralMultibrot.ActualPrincipalStraightening
open GeneralMultibrot.RigidityNoWandering
namespace GeneralMultibrot.ActualPrimitivePrincipalJointCompactness
set_option maxHeartbeats 2500000
theorem actual_uniform_principal_joint_subseq {R k:ℝ}(hR:0≤R)(hk:0≤k)(hk1:k<1)
    {b:ℕ → BeltramiCoeff}{E:ℕ → ℂ≃ₜℂ}(hE:∀j,IsPrincipalSolution (b j) (E j))
    (hb:∀j,(b j).normInf≤k)(hSupp:∀j z,R<‖z‖ → (b j).μ z=0):
    ∃φ:ℕ → ℕ,∃P:ℂ≃ₜℂ,∃β:BeltramiCoeff,
      StrictMono φ∧IsQCAnalytic P β∧(∀z:ℂ,Joint (fun j=>E (φ j)) P z)∧(∀z:ℂ,Joint (fun j=>(E (φ j)).symm) P.symm z)∧
      DifferentiableOn ℂ P {z:ℂ|R<‖z‖}∧
      Tendsto (fun z:ℂ=>P z-z) (Bornology.cobounded ℂ) (𝓝 0):=by
  obtain ⟨C,hC,hBound⟩:=actual_principal_uniform_far_bound hR hk hk1
  let K:ℝ:=(1+k)/(1-k)
  have hDen:0<1-k:=sub_pos.2 hk1
  have hK:1≤K:=by dsimp [K];apply (le_div_iff₀ hDen).2;linarith
  have hQC(j:ℕ):IsQCGeometric (E j) K:=by
    apply isQCGeometric_of_isQCAnalytic hK _ (hE j).isQCAnalytic
    have he:(K-1)/(K+1)=k:=by dsimp [K];field_simp [hDen.ne'] <;> ring
    rw [he];exact hb j
  have hHol(j:ℕ):DifferentiableOn ℂ (E j) {z:ℂ|R<‖z‖}:=
    qc_holomorphic_of_zero_coeff (hE j).isQCAnalytic (isOpen_lt continuous_const continuous_norm)
      (Filter.Eventually.of_forall fun z hz=>hSupp j z hz)
  let p:ℝ:=R+C+2
  have hp:0<p:=by dsimp [p];linarith
  let x:ℂ:=(p:ℂ)
  let y:ℂ:= -x
  have hnX:‖x‖=p:=by simp [x,abs_of_pos hp]
  have hnY:‖y‖=p:=by simp [y,hnX]
  have hFarX:R<‖x‖:=by rw [hnX];dsimp [p];linarith
  have hFarY:R<‖y‖:=by rw [hnY];exact hFarX.trans_eq hnX
  have hXne:x≠y:=by intro h;have he:=congrArg Complex.re h;simp [x,y] at he;linarith
  have hErrX(j:ℕ):‖E j x-x‖≤1:=(hBound (hE j) (hb j) (hSupp j) x hFarX).trans (by
    rw [hnX,div_le_one₀ (by dsimp [p];linarith)];dsimp [p];linarith)
  have hErrY(j:ℕ):‖E j y-y‖≤1:=(hBound (hE j) (hb j) (hSupp j) y hFarY).trans (by
    rw [hnY,div_le_one₀ (by dsimp [p];linarith)];dsimp [p];linarith)
  have hX(j:ℕ):‖E j x‖≤p+1:=by
    calc _=‖E j x-x+x‖:=by rw [sub_add_cancel]
         _≤_:= (norm_add_le _ _).trans (by rw [hnX];linarith [hErrX j])
  have hY(j:ℕ):‖E j y‖≤p+1:=by
    calc _=‖E j y-y+y‖:=by rw [sub_add_cancel]
         _≤_:= (norm_add_le _ _).trans (by rw [hnY];linarith [hErrY j])
  have hSep(j:ℕ):1≤‖E j y-E j x‖:=by
    have he:‖y-x‖≤‖E j y-E j x‖+‖E j y-y‖+‖E j x-x‖:=by
      calc _=‖E j y-E j x-(E j y-y)+(E j x-x)‖:=by congr 1;ring
           _≤‖E j y-E j x-(E j y-y)‖+‖E j x-x‖:=norm_add_le _ _
           _≤_:=by linarith [norm_sub_le (E j y-E j x) (E j y-y)]
    have he2:‖y-x‖=2*p:=by
      rw [show y-x=(-2:ℂ)*x by dsimp [y];ring,norm_mul,hnX]
      norm_num
    rw [he2] at he;dsimp [p] at *;linarith [hErrX j,hErrY j]
  obtain ⟨φ,P,β,hφ,hP,hPJ,hPI⟩:=actual_qc_moving_joint_subseq hQC hXne (show 0<(1:ℝ) by norm_num)
    hX hY hSep
  have hPL:∀z:ℂ,Tendsto (fun j=>E (φ j) z) atTop (𝓝 (P z)):=fun z=>(hPJ z).pt
  have hPhol:DifferentiableOn ℂ P {z:ℂ|R<‖z‖}:=
    (actual_joint_local_on P.continuous.continuousOn (fun z _=>hPJ z)).differentiableOn
      (Filter.Eventually.of_forall fun j=>hHol (φ j)) (isOpen_lt continuous_const continuous_norm)
  have hLimit(z:ℂ)(hz:R<‖z‖):‖P z-z‖≤C/(‖z‖-R):=
    le_of_tendsto_of_tendsto ((hPL z).sub_const z).norm tendsto_const_nhds (Filter.Eventually.of_forall fun j=>hBound (hE (φ j)) (hb (φ j)) (hSupp (φ j)) z hz)
  have hNor:Tendsto (fun z:ℂ=>‖z‖-R) (Bornology.cobounded ℂ) atTop:=by
    refine tendsto_atTop.2 fun s=>?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (s+R)] with z hz
    linarith
  have hZero:Tendsto (fun z:ℂ=>C/(‖z‖-R)) (Bornology.cobounded ℂ) (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hNor).const_mul C
  have hE' : Tendsto (fun z:ℂ=>P z-z) (Bornology.cobounded ℂ) (𝓝 0):=
    squeeze_zero_norm' ((tendsto_norm_cobounded_atTop.eventually_gt_atTop R).mono hLimit) hZero
  exact ⟨φ,P,β,hφ,hP,hPJ,hPI,hPhol,hE'⟩

end GeneralMultibrot.ActualPrimitivePrincipalJointCompactness
