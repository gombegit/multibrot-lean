/- Upgrade the actual principal MRMT's holomorphic family on each
exterior point to a true Banach-holomorphic family in the uniform
norm on an entire separated compact collar. This is what permits
fixed-domain Cauchy contour recovery rather than merely pointwise
holomorphic dependence. -/
module
public import GeneralMultibrot.ActualMRMTHolomorphicCollar
public import Mathlib.Topology.ContinuousMap.Compact
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ENNReal NNReal Real
open NoWanderingDomains GeneralMultibrot.ActualMRMTL2Operators
open GeneralMultibrot.ActualMRMTHolomorphicCollar
namespace GeneralMultibrot.ActualMRMTCompactHolomorphicCollar
set_option maxHeartbeats 3500000

def kernel2 {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K):L2:=
  (collarKernel_memLp hK hz).toLp (collarKernel K z)

lemma kernel2_ae {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K):
    (kernel2 hK hz:ℂ→ℂ)=ᵐ[volume]collarKernel K z:=MemLp.coeFn_toLp _

theorem kernel2_bound {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K)
    {r:ℝ}(hr:0<r)(hSep:∀ζ∈K,r≤‖ζ-z‖):
    ‖kernel2 hK hz‖≤r⁻¹*‖indicator2 K hK‖:=by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [kernel2_ae hK hz,indicator2_ae K hK] with ζ h1 h2
  rw [h1,h2]
  by_cases hζ:ζ∈K
  · simp only [collarKernel,indicator_of_mem hζ,norm_inv,norm_one,mul_one]
    exact (inv_le_inv₀ (hr.trans_le (hSep ζ hζ)) hr).2 (hSep ζ hζ)
  · simp [collarKernel,hζ]

theorem kernel2_difference_bound {K:Set ℂ}(hK:IsCompact K){z w:ℂ}
    (hz:z∉K)(hw:w∉K){r:ℝ}(hr:0<r)
    (hSz:∀ζ∈K,r≤‖ζ-z‖)(hSw:∀ζ∈K,r≤‖ζ-w‖):
    ‖kernel2 hK hz-kernel2 hK hw‖≤(‖z-w‖/r^2)*‖indicator2 K hK‖:=by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [kernel2_ae hK hz,kernel2_ae hK hw,indicator2_ae K hK,
    Lp.coeFn_sub (kernel2 hK hz) (kernel2 hK hw)] with ζ h1 h2 h3 h4
  simp only [Pi.sub_apply] at h4
  rw [h4,h1,h2,h3]
  by_cases hζ:ζ∈K
  · simp only [collarKernel,indicator_of_mem hζ,norm_one,mul_one]
    have hdz:ζ-z≠0:=norm_pos_iff.1 (hr.trans_le (hSz ζ hζ))
    have hdw:ζ-w≠0:=norm_pos_iff.1 (hr.trans_le (hSw ζ hζ))
    have he:(ζ-z)⁻¹-(ζ-w)⁻¹=(z-w)/((ζ-z)*(ζ-w)):=by field_simp [hdz,hdw];ring
    rw [he,norm_div,norm_mul]
    apply div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hr)
    simpa [pow_two] using mul_le_mul (hSz ζ hζ) (hSw ζ hζ) hr.le (norm_nonneg _)
  · simp [collarKernel,hζ]

/-- Lipschitz kernel on a genuinely separated compact physical collar. -/
theorem continuous_kernel2 {K T:Set ℂ}(hK:IsCompact K)
    (hOut:∀z∈T,z∉K){r:ℝ}(hr:0<r)(hSep:∀z∈T,∀ζ∈K,r≤‖ζ-z‖):
    Continuous (fun z:T=>kernel2 hK (hOut z z.2)):=by
  let M:ℝ≥0:=⟨‖indicator2 K hK‖/r^2,by positivity⟩
  apply LipschitzWith.continuous (K:=M)
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change dist (kernel2 hK (hOut z z.2)) (kernel2 hK (hOut w w.2))≤(M:ℝ)*dist (z:ℂ) (w:ℂ)
  rw [dist_eq_norm,dist_eq_norm]
  exact (kernel2_difference_bound hK (hOut z z.2) (hOut w w.2) hr (hSep z z.2) (hSep w w.2)).trans_eq (by change (‖(z:ℂ)-w‖/r^2)*‖indicator2 K hK‖=(‖indicator2 K hK‖/r^2)*‖(z:ℂ)-w‖;ring)

def cauchyPair : L2→L[ℂ]L2→L[ℂ]ℂ:=(ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2

/-- Exact bounded linear Cauchy operator into the actual continuous
function Banach space on a compact collar, for a common compact
Beltrami support separated from it. -/
def compactCollarEval {K T:Set ℂ}(hK:IsCompact K)(hT:IsCompact T)
    (hOut:∀z∈T,z∉K){r:ℝ}(hr:0<r)(hSep:∀z∈T,∀ζ∈K,r≤‖ζ-z‖):
    letI:CompactSpace T:=isCompact_iff_compactSpace.mp hT
    L2→L[ℂ]C(T,ℂ):=by
  letI:CompactSpace T:=isCompact_iff_compactSpace.mp hT
  let H(h:L2):C(T,ℂ):=⟨fun z=>-(1/(π:ℂ))*cauchyPair h (kernel2 hK (hOut z z.2)),
    continuous_const.mul ((cauchyPair h).continuous.comp (continuous_kernel2 hK hOut hr hSep))⟩
  let Λ:L2→ₗ[ℂ]C(T,ℂ):=
    { toFun:=H
      map_add':=by intro x y;ext z;simp [H,map_add,mul_add,add_comm]
      map_smul':=by intro a x;ext z;simp [H,smul_eq_mul,mul_left_comm] }
  let M:ℝ:=‖-(1/(π:ℂ))‖*‖cauchyPair‖*(r⁻¹*‖indicator2 K hK‖)
  refine Λ.mkContinuous M (fun h=>?_ )
  change ‖H h‖≤M*‖h‖
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro z
  change ‖-(1/(π:ℂ))*cauchyPair h (kernel2 hK (hOut z z.2))‖≤M*‖h‖
  have h1: ‖cauchyPair h (kernel2 hK (hOut z z.2))‖≤‖cauchyPair h‖*‖kernel2 hK (hOut z z.2)‖:=
    (cauchyPair h).le_opNorm _
  have h2:‖cauchyPair h‖≤‖cauchyPair‖*‖h‖:=cauchyPair.le_opNorm h
  have h3:=kernel2_bound hK (hOut z z.2) hr (hSep z z.2)
  have hh:=h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans_eq (by dsimp [M];ring)

/-- The bounded Banach evaluation is literally the previously
checked physical Cauchy evaluation at every collar point. -/
theorem compactCollarEval_apply {K T:Set ℂ}(hK:IsCompact K)(hT:IsCompact T)
    (hOut:∀z∈T,z∉K){r:ℝ}(hr:0<r)(hSep:∀z∈T,∀ζ∈K,r≤‖ζ-z‖)
    (h:L2)(z:T):
    letI:CompactSpace T:=isCompact_iff_compactSpace.mp hT
    compactCollarEval hK hT hOut hr hSep h z=collarEval hK (hOut z z.2) h:=by
  rfl

/-- Genuine uniform-norm holomorphic dependence on an entire compact
collar for the actual principal MRMT maps; coefficient family may
be holomorphic on an arbitrary Banach parameter domain. -/
theorem actual_principal_family_holomorphic_compact_collar {E:Type*}
    [NormedAddCommGroup E][NormedSpace ℂ E]{V:Set E}
    (b:E→BeltramiCoeff)(F:E→ℂ→ℂ)
    (hF:∀t∈V,IsPrincipalSolution (b t) (F t))
    (hb:DifferentiableOn ℂ (fun t=>coeffInf (b t)) V)
    {K T:Set ℂ}(hK:IsCompact K)(hT:IsCompact T)(hSupp:∀t∈V,∀z∉K,(b t).μ z=0)
    (hOut:∀z∈T,z∉K){r:ℝ}(hr:0<r)(hSep:∀z∈T,∀ζ∈K,r≤‖ζ-z‖):
    letI:CompactSpace T:=isCompact_iff_compactSpace.mp hT
    ∃G:E→C(T,ℂ),DifferentiableOn ℂ G V∧∀t∈V,∀z:T,G t z=F t z:=by
  letI:CompactSpace T:=isCompact_iff_compactSpace.mp hT
  let J:C(T,ℂ):=⟨Subtype.val,continuous_subtype_val⟩
  let G(t:E):C(T,ℂ):=J+compactCollarEval hK hT hOut hr hSep (solveField K hK (coeffInf (b t)))
  have hField:=solveField_differentiableOn hb (fun t _=>(coeffInf_norm (b t)).trans_lt (b t).normInf_lt_one) K hK
  have hG:DifferentiableOn ℂ G V:=(differentiableOn_const J).add
    ((compactCollarEval hK hT hOut hr hSep).differentiable.comp_differentiableOn hField)
  refine ⟨G,hG,fun t ht z=>?_⟩
  change (z:ℂ)+compactCollarEval hK hT hOut hr hSep (solveField K hK (coeffInf (b t))) z=F t z
  rw [compactCollarEval_apply,actual_principal_collar_formula (hF t ht) hK (hSupp t ht) (hOut z z.2)]

end GeneralMultibrot.ActualMRMTCompactHolomorphicCollar
