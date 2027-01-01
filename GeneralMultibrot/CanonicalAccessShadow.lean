/-
Private general-degree Multibrot.
Actual radial-direction shadow bound for holomorphic circle images,
with no boundary smoothness. The physical circle may meet a continuum
in arbitrary closed subsets. Noninjective one-dimensional area gives
the measure of the entire real angular shadow, not just one arc.
-/
module
public import GeneralMultibrot.CanonicalFanSectorLocalization
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.LengthArea
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Crosscut.Basic

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum

def shadow (L : ℂ→L[ℝ] ℝ) (z : ℂ) : ℝ := L z/‖z‖

lemma shadow_deriv_bound (L : ℂ→L[ℝ] ℝ) (hL : ‖L‖≤1)
    {g : ℝ→ℂ} {v : ℂ} {t : ℝ} (hg : HasDerivAt g v t) (hn : 1<‖g t‖) :
    ∃ a : ℝ, HasDerivAt (fun x=>shadow L (g x)) a t ∧ |a|≤2*‖v‖ := by
  let N : ℂ→ℝ := fun z=>‖z‖
  have hN : DifferentiableAt ℝ N (g t) := DifferentiableAt.norm ℝ differentiableAt_id (norm_pos_iff.mp (one_pos.trans hn))
  let dn := fderiv ℝ N (g t) v
  have hdn : HasDerivAt (fun x=>‖g x‖) dn t := hN.hasFDerivAt.comp_hasDerivAt t hg
  have hdN : |dn|≤‖v‖ := by
    change ‖dn‖≤‖v‖
    calc ‖dn‖ ≤ ‖fderiv ℝ N (g t)‖*‖v‖ := (fderiv ℝ N (g t)).le_opNorm v
      _ ≤ ‖v‖ := by
        have h := norm_fderiv_le_of_lipschitz ℝ (f:=N) (x₀:=g t) lipschitzWith_one_norm
        simpa only [NNReal.coe_one,one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg v)
  have hLv : |L v|≤‖v‖ := (L.le_opNorm v).trans (by nlinarith [norm_nonneg v])
  have hLg : |L (g t)|≤‖g t‖ := (L.le_opNorm (g t)).trans (by nlinarith [norm_nonneg (g t)])
  let a := ((L v)*‖g t‖-L (g t)*dn)/‖g t‖^2
  have ha : HasDerivAt (fun x=>shadow L (g x)) a t :=
    (L.hasFDerivAt.comp_hasDerivAt t hg).div hdn (ne_of_gt (one_pos.trans hn))
  refine ⟨a,ha,?_⟩
  dsimp [a]
  rw [abs_div,abs_of_nonneg (sq_nonneg ‖g t‖)]
  apply (div_le_iff₀ (sq_pos_of_pos (one_pos.trans hn))).mpr
  calc |L v * ‖g t‖ - L (g t) * dn| ≤ |L v * ‖g t‖|+|L (g t)*dn| := abs_sub _ _
    _ ≤ ‖v‖*‖g t‖+‖g t‖*‖v‖ := by
      rw [abs_mul,abs_mul,abs_of_nonneg (norm_nonneg (g t))]
      exact add_le_add (mul_le_mul_of_nonneg_right hLv (norm_nonneg _))
        (mul_le_mul hLg hdN (abs_nonneg _) (norm_nonneg _))
    _ ≤ 2*‖v‖*‖g t‖^2 := by
      have h := mul_le_mul_of_nonneg_left hn.le (norm_nonneg v)
      have hh := mul_le_mul_of_nonneg_right h (norm_nonneg (g t))
      nlinarith

/-- Genuine real angular shadow of an arbitrary open part of a physical
circle. Its entire measure is controlled by total conformal length. -/
theorem circle_shadow_measure {θ : ℂ→ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hθ : DifferentiableOn ℂ θ O) (hθN : ∀ z∈O,1<‖θ z‖)
    (L : ℂ→L[ℝ] ℝ) (hL : ‖L‖≤1) (p : ℂ) {r : ℝ} (hr : 0<r) :
    volume ((shadow L ∘ θ) '' (O∩sphere p r)) ≤
      2*TauCeti.circleImageLength θ O p r := by
  let T := Ioc (-π) π
  let S := T∩(circleMap p r)⁻¹' O
  let g : ℝ→ℝ := fun t=>shadow L (θ (circleMap p r t))
  have hT : circleMap p r '' T=sphere p r := by
    change circleMap p r '' Ioc (-π) π=sphere p r
    have he : Ioc (-π) π = Ioc (-π) ((-π)+2*π) := by congr 1; ring
    rw [he,(periodic_circleMap p r).image_Ioc Real.two_pi_pos,range_circleMap,abs_of_pos hr]
  have hS : MeasurableSet S := measurableSet_Ioc.inter (hO.measurableSet.preimage (continuous_circleMap _ _).measurable)
  have hIm : g '' S=(shadow L ∘ θ) '' (O∩sphere p r) := by
    ext z; constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨circleMap p r t,⟨ht.2,hT ▸ (show circleMap p r t∈circleMap p r '' T from ⟨t,ht.1,rfl⟩)⟩,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      have hw' : w∈circleMap p r '' T := hT.symm ▸ hw.2
      obtain ⟨t,ht,rfl⟩ := hw'
      exact ⟨t,⟨ht,hw.1⟩,rfl⟩
  have hDer : ∀ t∈S,HasDerivAt g (deriv g t) t ∧
      |deriv g t|≤2*r*‖deriv θ (circleMap p r t)‖ := by
    intro t ht
    have hh := (hθ.differentiableAt (hO.mem_nhds ht.2)).hasDerivAt.scomp t (hasDerivAt_circleMap p r t)
    obtain ⟨a,ha,haB⟩ := shadow_deriv_bound L hL hh (hθN _ ht.2)
    have ha' : HasDerivAt g a t := ha
    have hd := ha'.deriv
    refine ⟨hd ▸ ha',?_⟩
    rw [hd]
    refine haB.trans ?_
    simp [smul_eq_mul,norm_mul,norm_circleMap_zero,abs_of_pos hr,mul_assoc]
  rw [←hIm]
  have hdF : ∀ t∈S,HasFDerivWithinAt g (ContinuousLinearMap.toSpanSingleton ℝ (deriv g t)) S t :=
    fun t ht=>(hDer t ht).1.hasFDerivAt.hasFDerivWithinAt
  refine (addHaar_image_le_lintegral_abs_det_fderiv volume hS hdF).trans ?_
  rw [←lintegral_indicator hS]
  have hbound : ∫⁻ t : ℝ, S.indicator
      (fun t => ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ (deriv g t)).det|) t
      ≤ 2*TauCeti.circleImageLength θ O p r := by
    rw [TauCeti.circleImageLength_def,TauCeti.circleLIntegral_eq_lintegral_Ioc _ p r (-π)]
    have heπ : -π+2*π=π := by ring
    rw [heπ,←mul_assoc,←lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    rw [←lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun t=>?_
    by_cases ht : t∈S
    · rw [indicator_of_mem ht,indicator_of_mem ht.1,indicator_of_mem (show circleMap p r t∈O from ht.2)]
      have htB := hDer t ht
      rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),←ofReal_norm,
        ←ENNReal.ofReal_mul (by positivity : 0≤2*r)]
      exact ENNReal.ofReal_le_ofReal (by simpa [ContinuousLinearMap.det] using htB.2)
    · rw [indicator_of_notMem ht]; exact zero_le
  exact hbound

end GeneralMultibrot.CanonicalFullContinuum
