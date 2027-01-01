/- Restored genuine periodic-strip metric proof. The present source
reconstructs the horizontal-length and fundamental-image arguments
using checked base lemmas; fresh kernel validation pending. -/
module
public import GeneralMultibrot.FoliatedRectangleFlow
public import GeneralMultibrot.CanonicalIdealRectangle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import GeneralMultibrot.ActualPrimitivePseudoRealMetric
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal BigOperators
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePseudoRealMetric
open GeneralMultibrot.FoliatedRectangleFlow (sq_lintegral_mul_le)
namespace GeneralMultibrot.ActualPrimitiveSmoothStripQR
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

/-- Literal Euclidean fundamental band. This is definitionally the
usual fundamentalBand, but the metric proof needs no separate
physical annular-cover machinery. -/
def fundamentalBandQR (a b:ℝ):Set ℂ:=Ico (0:ℝ) 1 ×ℂ Ioo a b

theorem fundamentalBandQR_meas (a b:ℝ):MeasurableSet (fundamentalBandQR a b):=
  (measurableSet_Ico.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)

theorem fundamentalBandQR_volume (a b:ℝ):volume (fundamentalBandQR a b)=ENNReal.ofReal (b-a):=by
  have h1:fundamentalBandQR a b=Complex.measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ Ioo a b):=by ext z;rfl
  rw [h1,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ioo).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ioo]
  norm_num

/-- Exact Fubini integration on the physical fundamental rectangle,
also for arbitrary nonnegative measurable weights. -/
theorem fundamentalBandQR_fubini (a b:ℝ){h:ℂ→ℝ≥0∞}(hh:Measurable h):
    (∫⁻ y in Ioo a b,∫⁻ x in Ico (0:ℝ) 1,h ((x:ℂ)+(y:ℂ)*I))=
      ∫⁻ z in fundamentalBandQR a b,h z:=by
  have e:Measurable (fun z:ℝ × ℝ=>h ((z.1:ℂ)+(z.2:ℂ)*I)):=hh.comp (by fun_prop)
  have h1:fundamentalBandQR a b=Complex.measurableEquivRealProd ⁻¹' (Ico 0 1 ×ˢ Ioo a b):=by ext z;rfl
  have h2:=Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage
    (measurableSet_Ico.prod measurableSet_Ioo) (s:=Ico 0 1 ×ˢ Ioo a b) e
  rw [←h1] at h2
  have h3:∀z:ℂ,h ((Complex.measurableEquivRealProd z).1+
      (Complex.measurableEquivRealProd z).2*I)=h z:=fun z=>congrArg h (Complex.re_add_im z)
  simp only [h3] at h2
  rw [h2,Measure.volume_eq_prod,←Measure.prod_restrict,lintegral_prod_symm _ e.aemeasurable]

theorem actual_fundamental_band_sub (h:ℝ):fundamentalBandQR 0 h⊆S h:=fun _ hz=>hz.2

theorem actual_strip_deck_int {h:ℝ}{T:ℂ→ℂ}
    (hDeck:∀z∈S h,T (z+1)=T z+1){z:ℂ}(hz:z∈S h)(n:ℤ):
    z+n∈S h∧T (z+n)=T z+n:=by
  have hS(k:ℤ):z+k∈S h:=by simpa[S] using hz
  refine ⟨hS n,?_⟩
  induction n using Int.induction_on with
  | zero=>simp
  | succ n ih=>
    push_cast at ih ⊢
    have hN:z+(n:ℂ)∈S h:=by simpa using hS (n:ℤ)
    rw[←add_assoc z (n:ℂ) 1]
    calc
      T (z+(n:ℂ)+1)=T (z+(n:ℂ))+1:=hDeck _ hN
      _=T z+(n:ℂ)+1:=by rw[ih]
      _=T z+((n:ℂ)+1):=by ring
  | pred n ih=>
    have H:=hDeck (z+(-(n:ℤ)-1:ℤ)) (hS (-(n:ℤ)-1))
    push_cast at ih H ⊢
    have he:z+(-(n:ℂ)-1)+1=z+(-(n:ℂ)):=by ring
    rw[he,ih] at H
    linear_combination -H

theorem actual_period_area_QR {κ : Type*} [Fintype κ] {h : ℝ} {E : κ → Set ℂ} (hE : ∀ i, MeasurableSet (E i)) (hS : ∀ i, E i ⊆ S h)
    (hd : ∀ i j, ∀ z ∈ E i, ∀ n : ℤ, z + n ∈ E j → i = j ∧ n = 0) : ∑ i, volume (E i) ≤ ENNReal.ofReal h := by
  let A : κ × ℤ → Set ℂ := fun u => {z | z + u.2 ∈ E u.1} ∩ {z | z.re ∈ Ico 0 1}
  have hR : MeasurableSet {z : ℂ | z.re ∈ Ico 0 1} := measurableSet_Ico.preimage measurable_re
  have hA : ∀ u, MeasurableSet (A u) := fun u => ((hE u.1).preimage (measurable_id.add_const _)).inter hR
  have hAd : Pairwise (Disjoint on A) := by
    rintro ⟨i, n⟩ ⟨j, m⟩ hne
    refine disjoint_left.2 fun z h1 h2 => hne ?_
    obtain ⟨h3, h4⟩ := hd i j _ h1.1 (m - n) (by push_cast; rw [show z + n + (m - n) = z + (m : ℂ) by ring]; exact h2.1)
    simp only [Prod.mk.injEq]; exact ⟨h3, by omega⟩
  have hAv : ∀ i, volume (E i) = ∑' n : ℤ, volume (A (i, n)) := fun i => by
    have h1 : E i = ⋃ n : ℤ, E i ∩ {z | z.re ∈ Ico (n : ℝ) (n + 1)} := by
      ext z; simp only [mem_iUnion, mem_inter_iff, exists_and_left, mem_ofPred_eq, iff_self_and]
      exact fun _ => ⟨⌊z.re⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
    conv_lhs => rw [h1]
    rw [measure_iUnion]
    · refine tsum_congr fun n => ?_
      rw [← measure_preimage_add_right volume (n : ℂ)]
      congr 1; ext z; simp [A, add_comm (n : ℝ) 1]
    · intro n m hnm
      refine disjoint_left.2 fun z h1 h2 => hnm ?_
      have h1 := h1.2; have h2 := h2.2
      simp only [mem_ofPred_eq, mem_Ico] at h1 h2
      have k1 : (n : ℝ) < m + 1 := by linarith
      have k2 : (m : ℝ) < n + 1 := by linarith
      have k3 : n < m + 1 := by exact_mod_cast k1
      have k4 : m < n + 1 := by exact_mod_cast k2
      omega
    · exact fun n => (hE i).inter (measurableSet_Ico.preimage measurable_re)
  calc ∑ i, volume (E i) = ∑' u : κ × ℤ, volume (A u) := by
        rw [tsum_prod', tsum_fintype]; exact Finset.sum_congr rfl fun i _ => hAv i
    _ = volume (⋃ u, A u) := (measure_iUnion hAd hA).symm
    _ ≤ volume (Ico (0:ℝ) 1 ×ℂ Ioo 0 h) := measure_mono (iUnion_subset fun u z hz => ⟨hz.2, by simpa [S] using hS _ hz.1⟩)
    _ = _ := by simpa [fundamentalBandQR,sub_zero] using fundamentalBandQR_volume 0 h


/-- An actual one-period injective image contributes no more than the
area of a fundamental band of its target, by disjoint integer translates. -/
theorem actual_fundamental_image_area {h k:ℝ}{T:ℂ→ℂ}
    (hT:ContinuousOn T (S h))(hI:InjOn T (S h))(hMap:MapsTo T (S h) (S k))
    (hDeck:∀z∈S h,T (z+1)=T z+1):
    volume (T ''fundamentalBandQR 0 h)≤ENNReal.ofReal k:=by
  let B:=fundamentalBandQR 0 h
  have hBS:B⊆S h:=actual_fundamental_band_sub h
  let E:Unit→Set ℂ:=fun _=>T ''B
  have hEm:∀i,MeasurableSet (E i):=fun _=>(fundamentalBandQR_meas 0 h).image_of_continuousOn_injOn (hT.mono hBS) (hI.mono hBS)
  have hES:∀i,E i⊆S k:=fun _=>image_subset_iff.2 (hMap.mono_left hBS)
  have hDis:∀i j,∀z∈E i,∀n:ℤ,z+n∈E j→i=j∧n=0:=by
    rintro i j z ⟨u,hu,rfl⟩ n ⟨v,hv,he⟩
    have hn:=actual_strip_deck_int hDeck (hBS hu) n
    have hEq:v=u+n:=hI (hBS hv) hn.1 (he.trans hn.2.symm)
    have hr:v.re=u.re+(n:ℝ):=by simpa using congrArg Complex.re hEq
    have h1:(-1:ℝ)<n:=by linarith[hu.1.1,hu.1.2,hv.1.1,hv.1.2]
    have h2:(n:ℝ)<1:=by linarith[hu.1.1,hu.1.2,hv.1.1,hv.1.2]
    have h3:(-1:ℤ)<n:=by exact_mod_cast h1
    have h4:n<1:=by exact_mod_cast h2
    exact ⟨Subsingleton.elim _ _,by omega⟩
  have H:=actual_period_area_QR (E:=E) hEm hES hDis
  simpa[E,B] using H

/-- The Euclidean length of each actual horizontal image line is at
least one. No assumption on extremal metrics is used. -/
theorem actual_periodic_line_norm {h:ℝ}{T:ℂ→ℂ}
    (hT:ContDiffOn ℝ 1 T (S h))
    (hDeck:∀z∈S h,T (z+1)=T z+1){y:ℝ}(hy:y∈Ioo 0 h):
    (1:ℝ≥0∞)≤∫⁻x in Ico (0:ℝ) 1,‖fderiv ℝ T ((x:ℂ)+(y:ℂ)*I)‖ₑ:=by
  let w:ℝ→ℂ:=fun x=>(x:ℂ)+(y:ℂ)*I
  let γ:=T∘w
  let γ':ℝ→ℂ:=fun x=>fderiv ℝ T (w x) 1
  have hw(x:ℝ):w x∈S h:=by simpa[w,S,add_im,mul_im] using hy
  have hwD(x:ℝ):HasDerivAt w (1:ℂ) x:=by
    simpa[w] using ((hasDerivAt_id' x).ofReal_comp.add_const ((y:ℂ)*I))
  have hγD(x:ℝ):HasDerivAt γ (γ' x) x:=
    ((hT.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_S h).mem_nhds (hw x))).hasFDerivAt.comp_hasDerivAt x (hwD x)
  have hγc:ContinuousOn γ (Icc (0:ℝ) 1):=hT.continuousOn.comp (by fun_prop) (fun x _=>hw x)
  have hγ'c:ContinuousOn γ' (Icc (0:ℝ) 1):=by
    exact ((hT.continuousOn_fderiv_of_isOpen (isOpen_S h) (by norm_num)).comp
      (by fun_prop) (fun x _=>hw x)).clm_apply continuousOn_const
  have hInt:IntervalIntegrable (fun x=>‖γ' x‖) volume 0 1:=hγ'c.norm.intervalIntegrable_of_Icc zero_le_one
  have hLen:=norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one hγc
    (fun x _=>(hγD x).differentiableAt.differentiableWithinAt)
    (Eventually.of_forall fun x _=>by rw[(hγD x).deriv]) hInt
  have hW:w 1=w 0+1:=by dsimp[w];push_cast;ring
  have hEq:γ 1=γ 0+1:=by change T (w 1)=T (w 0)+1;rw[hW,hDeck _ (hw 0)]
  rw[hEq,add_sub_cancel_left,norm_one] at hLen
  have hE:ENNReal.ofReal (∫x in (0:ℝ)..1,‖γ' x‖)=∫⁻x in Ico (0:ℝ) 1,‖γ' x‖ₑ:=by
    rw[intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal hInt.1 (Eventually.of_forall fun x=>norm_nonneg _),
      setLIntegral_congr (Ico_ae_eq_Ioc (a:=(0:ℝ)) (b:=1) (μ:=volume)).symm]
    simp only[ofReal_norm]
  calc
    (1:ℝ≥0∞)≤ENNReal.ofReal (∫x in (0:ℝ)..1,‖γ' x‖):=by simpa using ENNReal.ofReal_le_ofReal hLen
    _=∫⁻x in Ico (0:ℝ) 1,‖γ' x‖ₑ:=hE
    _≤∫⁻x in Ico (0:ℝ) 1,‖fderiv ℝ T (w x)‖ₑ:=by
      apply setLIntegral_mono' measurableSet_Ico
      intro x hx
      rw[←ofReal_norm,←ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      simpa[γ',norm_one] using (fderiv ℝ T (w x)).le_opNorm (1:ℂ)

theorem actual_smooth_QR_strip_height {h k κ:ℝ}(hh:0<h)(hk:0<k)(hκ:0≤κ)
    {T:ℂ→ℂ}(hT:ContDiffOn ℝ 1 T (S h))(hI:InjOn T (S h))(hMap:MapsTo T (S h) (S k))
    (hDeck:∀z∈S h,T (z+1)=T z+1)(hQR:∀z∈S h,QR κ (fderiv ℝ T z)):
    h≤κ*k:=by
  let B:=fundamentalBandQR 0 h
  let G:=fun z:ℂ=>‖fderiv ℝ T z‖ₑ
  have hG:Measurable G:=(measurable_fderiv ℝ T).enorm
  have hBm:MeasurableSet B:=fundamentalBandQR_meas 0 h
  have hBS:B⊆S h:=actual_fundamental_band_sub h
  have hL:ENNReal.ofReal h≤∫⁻z in B,G z:=by
    rw[←fundamentalBandQR_fubini 0 h hG]
    have h:=setLIntegral_mono' (μ:=volume) measurableSet_Ioo
      (fun y hy=>actual_periodic_line_norm hT hDeck hy)
    rw[setLIntegral_const,one_mul,Real.volume_Ioo,sub_zero] at h
    exact h
  have hJac:∫⁻z in B,realJacobianDensity T z=volume (T '' B):=by
    have hD:∀z∈B,HasFDerivWithinAt T (fderiv ℝ T z) B z:=fun z hz=>
      ((hT.differentiableOn (by norm_num)).differentiableAt
      ((isOpen_S h).mem_nhds (hBS hz))).hasFDerivAt.hasFDerivWithinAt
    simpa only[realJacobianDensity,lintegral_const,Measure.restrict_apply_univ,one_mul,mul_one] using
      (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hBm hD (hI.mono hBS) (fun _=> (1:ℝ≥0∞))).symm
  have hArea:∫⁻z in B,(G z)^2≤ENNReal.ofReal κ*ENNReal.ofReal k:=by
    calc
      _≤∫⁻z in B,ENNReal.ofReal κ*realJacobianDensity T z:=lintegral_mono_ae
        ((ae_restrict_iff' hBm).2 (Eventually.of_forall fun z hz=>actual_qr_norm_sq_le_jacobian hκ (hQR z (hBS hz))))
      _=ENNReal.ofReal κ*volume (T '' B):=by rw[lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hJac]
      _≤_:=by gcongr;exact actual_fundamental_image_area hT.continuousOn hI hMap hDeck
  have hCS:=sq_lintegral_mul_le (volume.restrict B) (measurable_const (a:=(1:ℝ≥0∞))) hG
  simp only[one_mul,one_pow,lintegral_const,Measure.restrict_apply_univ] at hCS
  have hBV:volume B=ENNReal.ofReal h:=by rw[show B=fundamentalBandQR 0 h from rfl,fundamentalBandQR_volume,sub_zero]
  rw[hBV] at hCS
  have hE:(ENNReal.ofReal h)^2≤ENNReal.ofReal h*(ENNReal.ofReal κ*ENNReal.ofReal k):=
    (pow_le_pow_left' hL 2).trans (hCS.trans (by gcongr))
  rw[←ENNReal.ofReal_pow hh.le,←ENNReal.ofReal_mul hκ,←ENNReal.ofReal_mul hh.le] at hE
  have hre: h^2≤h*(κ*k):=(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hE
  nlinarith

end GeneralMultibrot.ActualPrimitiveSmoothStripQR
