/- Genuine principal MRMT holomorphic dependence for non-scalar
L∞-holomorphic coefficient families, evaluated on any open collar
avoiding the common compact support. The Beurling L² equation is
resolved by a Banach-algebra inverse; the collar evaluation is an
actual bounded Hölder pairing with the regular Cauchy kernel. -/
module
public import GeneralMultibrot.ActualMRMTL2Operators
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Bornology
open scoped ENNReal NNReal Real
open NoWanderingDomains
open GeneralMultibrot.ActualMRMTL2Operators
namespace GeneralMultibrot.ActualMRMTHolomorphicCollar
set_option maxHeartbeats 4000000

lemma principal_field_memL2 {u:ℂ→ℂ}{p:ℝ≥0∞}{R:ℝ}(hp:2<p)
    (hu:MemLp u p volume)(hR:∀z:ℂ,R<‖z‖→u z=0):MemLp u 2 volume:=by
  let S:=closedBall (0:ℂ) (max R 0)
  letI:IsFiniteMeasure (volume.restrict S):=⟨by
    rw [Measure.restrict_apply_univ];exact (isCompact_closedBall _ _).measure_lt_top⟩
  have hf:u=S.indicator u:=by
    funext z
    by_cases hz:z∈S
    · simp [hz]
    · rw [indicator_of_notMem hz]
      exact hR z ((le_max_left R 0).trans_lt (lt_of_not_ge (fun h=>hz (mem_closedBall_zero_iff.2 h))))
  have hU:MemLp (S.indicator u) 2 volume:=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2 ((hu.restrict _).mono_exponent hp.le)
  rw [hf];exact hU

/-- The actual principal solution's field is the unique explicit
L² resolvent solution, for the literal compact coefficient support. -/
theorem principal_field_eq_solve {b:BeltramiCoeff}{f:ℂ→ℂ}
    (hf:IsPrincipalSolution b f){K:Set ℂ}(hK:IsCompact K)(hSupp:∀z∉K,b.μ z=0):
    ∃u:ℂ→ℂ, MemLp u 2 volume∧
      (solveField K hK (coeffInf b):ℂ→ℂ)=ᵐ[volume]u∧
      (∀ᵐ z∂volume,z∉K→u z=0)∧
      ∀z:ℂ,f z=z+cauchyTransform u z:=by
  obtain ⟨p,u,R,hp,hptop,hu,hR,hEq,he⟩:=hf
  have hu2:=principal_field_memL2 hp hu hR
  let H:L2:=hu2.toLp u
  let μ:=coeffInf b
  have hHae:(H:ℂ→ℂ)=ᵐ[volume]u:=MemLp.coeFn_toLp hu2
  have hZ:∀ᵐ z∂volume,z∉K→u z=0:=hEq.mono (fun z hz hzk=>by
    change u z=b.μ z*beurling u z+b.μ z at hz
    rw [hz,hSupp z hzk,zero_mul,zero_add])
  have hHfix:H=Bμ μ H+mult2 μ (indicator2 K hK):=by
    apply Lp.ext
    have hBeq:=beurling_congr_ae (Lp.memLp H) hu2 hHae
    filter_upwards [hHae,hEq,coeffInf_ae b,hBeq,
      Bμ_ae μ H,mult2_ae μ (indicator2 K hK),indicator2_ae K hK,
      Lp.coeFn_add (Bμ μ H) (mult2 μ (indicator2 K hK))] with z h1 h2 h3 h4 h5 h6 h7 h8
    simp only [Pi.add_apply] at h8
    change μ z=b.μ z at h3
    rw [h1,h8,h5,h6,h7,h3,h4,h2]
    by_cases hzk:z∈K
    · simp [hzk]
    · simp [hzk,hSupp z hzk]
  have hμ:‖μ‖<1:=(coeffInf_norm b).trans_lt b.normInf_lt_one
  have hUnit:IsUnit (1-Bμ μ):=isUnit_one_sub_of_norm_lt_one ((Bμ_bound _).trans_lt hμ)
  have hHres:(1-Bμ μ) H=mult2 μ (indicator2 K hK):=by
    change H-Bμ μ H=mult2 μ (indicator2 K hK)
    exact sub_eq_iff_eq_add.2 (by simpa [add_comm] using hHfix)
  have hInv:=congrArg (fun A:Op2=>A H) (Ring.inverse_mul_cancel (1-Bμ μ) hUnit)
  change Ring.inverse (1-Bμ μ) ((1-Bμ μ) H)=H at hInv
  rw [hHres] at hInv
  have hSol:solveField K hK μ=H:=hInv
  have hSolAe:(solveField K hK μ:ℂ→ℂ)=ᵐ[volume]u:=by rw [hSol];exact hHae
  exact ⟨u,hu2,hSolAe,hZ,he⟩

def collarKernel (K:Set ℂ)(z:ℂ):ℂ→ℂ:=K.indicator (fun ζ=>(ζ-z)⁻¹)

lemma collarKernel_memLp {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K):
    MemLp (collarKernel K z) 2 volume:=by
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.1 hK.isClosed.isOpen_compl z hz
  unfold collarKernel
  rw [memLp_indicator_iff_restrict hK.isClosed.measurableSet.nullMeasurableSet]
  letI:IsFiniteMeasure (volume.restrict K):=⟨by
    rw [Measure.restrict_apply_univ];exact hK.measure_lt_top⟩
  refine MemLp.of_bound (((measurable_id.sub_const z).inv).aestronglyMeasurable) r⁻¹ ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with ζ hζ
  have hDist:r≤‖ζ-z‖:=le_of_not_gt (fun he=>hBall (by rwa [mem_ball,dist_eq_norm]) hζ)
  rw [norm_inv]
  exact (inv_le_inv₀ (hr.trans_le hDist) hr).2 hDist

def collarEval {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K):L2→L[ℂ]ℂ:=
  (-(1/(π:ℂ))) • ((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2).flip
    ((collarKernel_memLp hK hz).toLp (collarKernel K z))

theorem collarEval_eq_cauchy {K:Set ℂ}(hK:IsCompact K){z:ℂ}(hz:z∉K)
    {h:L2}{u:ℂ→ℂ}(hu:(h:ℂ→ℂ)=ᵐ[volume]u)
    (hSupp:∀ᵐ w∂volume,w∉K→u w=0):
    collarEval hK hz h=cauchyTransform u z:=by
  let k: L2:=(collarKernel_memLp hK hz).toLp (collarKernel K z)
  change (-(1/(π:ℂ)))*((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 2 2 h k)=_
  rw [(ContinuousLinearMap.mul ℂ ℂ).lpPairing_eq_integral]
  unfold cauchyTransform
  congr 1
  apply integral_congr_ae
  filter_upwards [hu,MemLp.coeFn_toLp (collarKernel_memLp hK hz),hSupp] with w h1 h2 h3
  change h w*k w=u w/(w-z)
  rw [h1,h2]
  by_cases hw:w∈K
  · simp [collarKernel,hw,div_eq_mul_inv]
  · simp [collarKernel,hw,h3 hw]

/-- The principal map at a physical point outside the coefficient
support is the bounded Cauchy pairing of the explicit L² resolvent.
This is an unconditional identity for the actual MRMT principal map. -/
theorem actual_principal_collar_formula {b:BeltramiCoeff}{f:ℂ→ℂ}
    (hf:IsPrincipalSolution b f){K:Set ℂ}(hK:IsCompact K)(hSupp:∀z∉K,b.μ z=0)
    {z:ℂ}(hz:z∉K):f z=z+collarEval hK hz (solveField K hK (coeffInf b)):=by
  obtain ⟨u,_,hAe,hZ,hf'⟩:=principal_field_eq_solve hf hK hSupp
  rw [collarEval_eq_cauchy hK hz hAe hZ,hf']

/-- Non-scalar complex holomorphic dependence on a Banach parameter
domain, for EVERY physical point outside the common compact support. -/
theorem actual_principal_family_holomorphic_collar {E:Type*}
    [NormedAddCommGroup E][NormedSpace ℂ E]{V:Set E}
    (b:E→BeltramiCoeff)(F:E→ℂ→ℂ)
    (hF:∀t∈V,IsPrincipalSolution (b t) (F t))
    (hb:DifferentiableOn ℂ (fun t=>coeffInf (b t)) V)
    {K:Set ℂ}(hK:IsCompact K)(hSupp:∀t∈V,∀z∉K,(b t).μ z=0):
    ∀z∉K,DifferentiableOn ℂ (fun t=>F t z) V:=by
  intro z hz
  have hField:=solveField_differentiableOn hb
    (fun t _=>(coeffInf_norm (b t)).trans_lt (b t).normInf_lt_one) K hK
  have hEval:DifferentiableOn ℂ (fun t=>z+collarEval hK hz (solveField K hK (coeffInf (b t)))) V:=
    (differentiableOn_const z).add ((collarEval hK hz).differentiable.comp_differentiableOn hField)
  exact hEval.congr (fun t ht=>(actual_principal_collar_formula (hF t ht) hK (hSupp t ht) hz))

end GeneralMultibrot.ActualMRMTHolomorphicCollar
