/- Full connecting-curve modulus controls the genuine analytic radial
leaf lengths through a compact physical subarc. The subarc is explicitly
extended by constants to a globally continuous AC curve, avoiding any
hidden smooth/full-family or endpoint regularity premise. -/
module
public import GeneralMultibrot.ActualSmoothSubsegmentLength
public import NoWanderingDomains.QC.Regularity.RingModulusTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualSmoothSubsegmentLength
open NoWanderingDomains
namespace GeneralMultibrot.ActualGRFullModulusSubarc
set_option maxHeartbeats 1600000

/-- Every genuine compact reverse C¹ subarc crossing the two ring
boundaries is an admissible absolutely continuous connecting curve;
its full modulus integral is bounded by the entire open leaf metric
length. -/
theorem actual_full_modulus_analytic_reverse_crossing {g:ℝ→ℂ}
    (gC:ContDiffOn ℝ 1 g (Ioo (0:ℝ) 1))
    {p q:ℝ}(hp:0<p)(hpq:p<q)(hq:q<1)
    {E F U:Set ℂ}(hInner:g q∈E)(hOuter:g p∈F)
    (hMap:MapsTo g (Ioo p q) U)
    {ρ:ℂ→ℝ≥0∞}(hρ:IsAdmissibleDensity ρ (connectingCurveFamily E F U)):
    1≤length (smoothCurve g (gC.continuousOn)) ρ:=by
  let τ:ℝ→ℝ:=fun t=>q+t*(p-q)
  let η:ℝ→ℂ:=g∘τ
  have hτMap:MapsTo τ (Icc (0:ℝ) 1) (Ioo 0 1):=by
    intro t ht
    change 0<q+t*(p-q)∧q+t*(p-q)<1
    have hl:p≤q+t*(p-q):=by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hpq.le)]
    have hu:q+t*(p-q)≤q:=by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hpq.le)]
    exact ⟨hp.trans_le hl,hu.trans_lt hq⟩
  have hτd:ContDiff ℝ 1 τ:=by unfold τ;fun_prop
  have hηC:ContDiffOn ℝ 1 η (Icc (0:ℝ) 1):=gC.comp hτd.contDiffOn hτMap
  let γ:ℝ→ℂ:=fun t=>η ((projIcc (0:ℝ) 1 zero_le_one t).val)
  have hγ:Continuous γ:=(continuousOn_iff_continuous_restrict.1 hηC.continuousOn).comp continuous_projIcc
  have hEq:EqOn γ η (Icc (0:ℝ) 1):=by
    intro t ht
    change η ((projIcc (0:ℝ) 1 zero_le_one t).val)=η t
    rw [projIcc_of_mem zero_le_one ht]
  have hAC:AbsolutelyContinuousOnInterval γ 0 1:=by
    have hA:AbsolutelyContinuousOnInterval η 0 1:=(by
      rw [uIcc_of_le zero_le_one]
      exact hηC : ContDiffOn ℝ 1 η (uIcc (0:ℝ) 1)).absolutelyContinuousOnInterval
    apply hA.congr
    simpa only [uIcc_of_le zero_le_one] using hEq.symm
  have hγ0:γ 0=g q:=by rw [hEq (by simp)];simp [η,τ]
  have hγ1:γ 1=g p:=by rw [hEq (by simp)];simp [η,τ]
  have hγmap:∀t∈Ioo (0:ℝ) 1,γ t∈U:=by
    intro t ht
    rw [hEq ⟨ht.1.le,ht.2.le⟩]
    exact hMap ⟨by dsimp [τ];nlinarith [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr hpq)],
      by dsimp [τ];nlinarith [mul_pos ht.1 (sub_pos.mpr hpq)]⟩
  have hγΓ:γ∈connectingCurveFamily E F U:=⟨hγ,hAC,hγ0.symm ▸ hInner,hγ1.symm ▸ hOuter,hγmap⟩
  have hgd:DifferentiableOn ℝ g (Ioo (0:ℝ) 1):=gC.differentiableOn (by norm_num)
  obtain ⟨sd,hLen⟩:=actual_smooth_reverse_subsegment_overflows hgd hp.le hpq hq.le hρ.1
  have sdη:DifferentiableOn ℝ η (Ioo (0:ℝ) 1):=sd
  have hLine:arcLengthLineIntegral ρ γ=length (smoothCurve η sdη.continuousOn) ρ:=by
    rw [actual_smooth_length_integral sdη hρ.1]
    unfold arcLengthLineIntegral
    rw [←setLIntegral_congr (Ioo_ae_eq_Icc (a:=(0:ℝ)) (b:=1))]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have hEv:γ=ᶠ[𝓝 t] η:=by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hEq ⟨hs.1.le,hs.2.le⟩
    have hDer:deriv γ t=deriv η t:=hEv.deriv_eq
    change ρ (γ t)*(‖deriv γ t‖₊:ℝ≥0∞)=‖deriv η t‖ₑ*ρ (η t)
    rw [hEq ⟨ht.1.le,ht.2.le⟩,hDer,enorm_eq_nnnorm,mul_comm]
  exact ((hρ.2 γ hγΓ).trans_eq hLine).trans hLen

/-- Consequently any family of genuine actual C¹ leaves each
containing one compact connecting subarc has physical width no
larger than the full connecting-curve modulus. -/
theorem actual_analytic_leaf_width_le_full_modulus
    (Γ:Set (Curve (Ioo (0:ℝ) 1) ℂ)) {E F U:Set ℂ}
    (hLeaves:∀γ∈Γ,∃(g:ℝ→ℂ)(hC:ContDiffOn ℝ 1 g (Ioo (0:ℝ) 1)),
      γ=smoothCurve g hC.continuousOn ∧
      ∃ p q:ℝ,0<p∧p<q∧q<1∧g q∈E∧g p∈F∧MapsTo g (Ioo p q) U):
    width volume Γ≤curveModulus (connectingCurveFamily E F U):=by
  unfold curveModulus
  refine le_iInf (fun ρ=>le_iInf (fun hρ=>?_))
  apply width_le_area
  change IsAdmissibleDensity ρ (connectingCurveFamily E F U) at hρ
  refine ⟨hρ.1,?_⟩
  intro γ hγ
  obtain ⟨g,hC,rfl,p,q,hp,hpq,hq,hI,hO,hMap⟩:=hLeaves γ hγ
  exact actual_full_modulus_analytic_reverse_crossing hC hp hpq hq hI hO hMap hρ
end GeneralMultibrot.ActualGRFullModulusSubarc
