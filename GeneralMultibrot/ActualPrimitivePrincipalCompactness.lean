/- Genuine compactness of uniformly bounded-support principal
straightener families, with uniform infinity normalization
derived from the actual L² Beltrami resolvent and Cauchy kernel.
No presumed common fixed finite normalization or shrinking
Beltrami support. -/
module
public import GeneralMultibrot.ActualMRMTCompactHolomorphicCollar
public import GeneralMultibrot.ActualPrimitiveMovingAnchorQCCompactness
public import GeneralMultibrot.RigidityNoWandering
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory Bornology
open scoped Real ENNReal
open NoWanderingDomains
open GeneralMultibrot.ActualMRMTL2Operators GeneralMultibrot.ActualMRMTHolomorphicCollar
open GeneralMultibrot.ActualMRMTCompactHolomorphicCollar
open GeneralMultibrot.ActualPrimitiveMovingAnchorQCCompactness GeneralMultibrot.RigidityNoWandering
namespace GeneralMultibrot.ActualPrimitivePrincipalCompactness
set_option maxHeartbeats 3000000

/-- The Hilbert-space Beltrami resolvent has a uniform operator
bound for an entire fixed support and uniform coefficient norm. -/
theorem actual_resolvent_field_bound {K:Set ℂ}(hK:IsCompact K)
    {μ:Linf}{k:ℝ}(hk:0≤k)(hk1:k<1)(hμ:‖μ‖≤k):
    ‖solveField K hK μ‖≤k*‖indicator2 K hK‖/(1-k):=by
  let u:=solveField K hK μ
  have he:u=Bμ μ u+mult2 μ (indicator2 K hK):=solveField_equation K hK (hμ.trans_lt hk1)
  have hA:‖Bμ μ u‖≤k*‖u‖:=((Bμ μ).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right ((Bμ_bound μ).trans hμ) (norm_nonneg _))
  have hB:‖mult2 μ (indicator2 K hK)‖≤k*‖indicator2 K hK‖:=
    ((mult2 μ).le_opNorm _).trans (mul_le_mul_of_nonneg_right ((mult2_bound μ).trans hμ) (norm_nonneg _))
  have hh:‖u‖≤k*‖u‖+k*‖indicator2 K hK‖:=by nth_rw 1 [he];exact (norm_add_le _ _).trans (add_le_add hA hB)
  apply (le_div_iff₀ (sub_pos.2 hk1)).2
  linarith

/-- Actual uniform O(1/|z|) far-displacement estimate for principal
MRMT maps of coefficients inside one fixed disk, bounded away
from unit Beltrami norm. -/
theorem actual_principal_uniform_far_bound {R k:ℝ}(hR:0≤R)(hk:0≤k)(hk1:k<1):
    ∃C≥0,∀{b:BeltramiCoeff}{E:ℂ→ℂ},IsPrincipalSolution b E→b.normInf≤k→
      (∀z:ℂ,R<‖z‖→b.μ z=0)→∀z:ℂ,R<‖z‖→
      ‖E z-z‖≤C/(‖z‖-R):=by
  let K:=closedBall (0:ℂ) R
  have hK:IsCompact K:=isCompact_closedBall _ _
  let I:=‖indicator2 K hK‖
  have hDen:0<1-k:=sub_pos.2 hk1
  let C:=‖-(1/(π:ℂ))‖*‖cauchyPair‖*(k*I/(1-k))*I
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro b E hE hb hSupp z hz
  have hzK:z∉K:=fun h=>not_lt_of_ge (mem_closedBall_zero_iff.1 h) hz
  have hS:∀w∉K,b.μ w=0:=fun w hw=>hSupp w (lt_of_not_ge (fun h=>hw (mem_closedBall_zero_iff.2 h)))
  have hμ:‖coeffInf b‖≤k:=(coeffInf_norm b).trans_le hb
  have hU:=actual_resolvent_field_bound hK hk hk1 hμ
  let u:=solveField K hK (coeffInf b)
  let r:=‖z‖-R
  have hr:0<r:=sub_pos.2 hz
  have hSep:∀w∈K,r≤‖w-z‖:=by
    intro w hw
    have he:=norm_sub_le (w-z) w
    rw [show w-z-w= -z by ring,norm_neg] at he
    dsimp [r];linarith [mem_closedBall_zero_iff.1 hw]
  have hKernel:=kernel2_bound hK hzK hr hSep
  have hPair:‖cauchyPair u (kernel2 hK hzK)‖≤‖cauchyPair‖*(k*I/(1-k))*(r⁻¹*I):=by
    have hA:‖cauchyPair u‖≤‖cauchyPair‖*‖u‖:=cauchyPair.le_opNorm u
    refine ((cauchyPair u).le_opNorm _).trans (mul_le_mul
      (hA.trans (mul_le_mul_of_nonneg_left hU (norm_nonneg cauchyPair))) hKernel (norm_nonneg _) (by positivity))
  rw [actual_principal_collar_formula hE hK hS hzK,add_sub_cancel_left]
  change ‖-(1/(π:ℂ))*cauchyPair u (kernel2 hK hzK)‖≤_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hPair (norm_nonneg _)).trans_eq (by dsimp [C,r];ring)

 /-- One fixed bounded support and uniform Beltrami norm imply
an actual principal-normalized QC limit along a subsequence.
Conformality on the fixed far open region is retained. -/
theorem actual_uniform_principal_subseq {R k:ℝ}(hR:0≤R)(hk:0≤k)(hk1:k<1)
    {b:ℕ→BeltramiCoeff}{E:ℕ→ℂ→ℂ}(hE:∀j,IsPrincipalSolution (b j) (E j))
    (hb:∀j,(b j).normInf≤k)(hSupp:∀j z,R<‖z‖→(b j).μ z=0):
    ∃φ:ℕ→ℕ,∃P:ℂ≃ₜℂ,∃β:BeltramiCoeff,
      StrictMono φ∧IsQCAnalytic P β∧(∀z:ℂ,Tendsto (fun j=>E (φ j) z) atTop (𝓝 (P z)))∧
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
  obtain ⟨φ,P,β,hφ,hP,hPhol,hPL⟩:=actual_qc_moving_anchor_subseq hQC hXne (show 0<(1:ℝ) by norm_num)
    hX hY hSep (isOpen_lt continuous_const continuous_norm) hHol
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
  exact ⟨φ,P,β,hφ,hP,hPL,hPhol,hE'⟩

end GeneralMultibrot.ActualPrimitivePrincipalCompactness
