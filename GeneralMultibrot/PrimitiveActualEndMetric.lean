/-
SPDX-License-Identifier: Apache-2.0
Genuine periodic annular end metric: a strip of height one and
horizontal period a is projected through the normalized exponential.
The physical metric is actually constructed from a periodic support,
with exact Jacobian energy and actual pullback length, giving the
nontrivial end estimate of PrimitiveWalkLossA without an assumed
annular metric table. Physical annular conformal transfer is handled
by existing conformal-metric transfer modules.
-/
module
public import GeneralMultibrot.CanonicalPeripheralMetric
public import GeneralMultibrot.PrimitiveQuantitative

@[expose] public section
open Set Topology Filter Function MeasureTheory Complex Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.AnnularCollarCover
open scoped ENNReal Real Classical
namespace GeneralMultibrot.PrimitiveActualEndMetric
noncomputable section
set_option maxHeartbeats 3000000

/-- Real physical strip period a; the vertical strip height is one. -/
def expA (a : ℝ) (z : ℂ) : ℂ := annularExp (z/(a:ℂ))
def stripFund (a : ℝ) : Set ℂ := Ioo 0 1 ×ℂ Ico 0 a

def coeff (a : ℝ) : ℂ := (2*(Real.pi:ℂ))/(a:ℂ)

lemma expA_deriv (a : ℝ) (z : ℂ) : HasDerivAt (expA a) (coeff a*expA a z) z := by
  have h := (annularExp_deriv (z/(a:ℂ))).comp z ((hasDerivAt_id z).div_const (a:ℂ))
  convert h using 1
  · rfl
  · simp [coeff,expA,div_eq_mul_inv]
    ring

lemma coeff_ne_zero {a : ℝ} (ha : 0<a) : coeff a≠0 := by
  have hπ : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  exact div_ne_zero (mul_ne_zero (by norm_num) hπ) (by exact_mod_cast ha.ne')

lemma expA_ne_zero (a : ℝ) (z : ℂ) : expA a z≠0 := exp_ne_zero _

/-- Equality in the physical annular projection is exactly an actual
integer turn of the horizontal period. -/
lemma expA_eq_deck {a : ℝ} (ha : 0<a) {z w : ℂ} (h : expA a z=expA a w) :
    ∃ n : ℤ,w=z+(a:ℂ)*(n:ℂ)*I := by
  obtain ⟨n,hn⟩ := annularExp_eq_imp_deck h
  have ha0 : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  refine ⟨n,?_⟩
  calc
    w=(w/(a:ℂ))*(a:ℂ) := (div_mul_cancel₀ _ ha0).symm
    _=((z/(a:ℂ))+(n:ℂ)*I)*(a:ℂ) := by rw [hn]
    _=z+(a:ℂ)*(n:ℂ)*I := by rw [add_mul,div_mul_cancel₀ _ ha0];ring

lemma expA_inj_fund {a : ℝ} (ha : 0<a) : InjOn (expA a) (stripFund a) := by
  intro z hz w hw he
  obtain ⟨n,hn⟩ := expA_eq_deck ha he
  have hh : w.im=z.im+a*(n:ℝ) := by simpa using congrArg im hn
  have hzI : z.im∈Ico 0 a := hz.2
  have hwI : w.im∈Ico 0 a := hw.2
  have hn1 : -1<(n:ℝ) := by
    by_contra h
    have h' := mul_le_mul_of_nonneg_left (not_lt.1 h) ha.le
    linarith [hzI.2,hwI.1]
  have hn2 : (n:ℝ)<1 := by
    by_contra h
    have h' := mul_le_mul_of_nonneg_left (not_lt.1 h) ha.le
    linarith [hzI.1,hwI.2]
  have hn1' : (-1:ℤ)<n := by exact_mod_cast hn1
  have hn2' : n<1 := by exact_mod_cast hn2
  have hn0 : n=0 := by omega
  simpa [hn0] using hn.symm

/-- Every actual point in the height-one strip has its physical
equivalent in the half-open fundamental rectangle. -/
lemma expA_fund_rep {a : ℝ} (ha : 0<a) {z : ℂ} (hz : z.re∈Ioo 0 1) :
    ∃ n : ℤ, z+(a:ℂ)*(n:ℂ)*I∈stripFund a ∧
       expA a (z+(a:ℂ)*(n:ℂ)*I)=expA a z := by
  let n := -⌊z.im/a⌋
  have h₁ := Int.floor_le (z.im/a)
  have h₂ := Int.lt_floor_add_one (z.im/a)
  have h₁' := mul_le_mul_of_nonneg_right h₁ ha.le
  have h₂' := mul_lt_mul_of_pos_right h₂ ha
  have hza : z.im/a*a=z.im := div_mul_cancel₀ _ ha.ne'
  rw [hza] at h₁' h₂'
  have hf : z+(a:ℂ)*(n:ℂ)*I∈stripFund a := by
    constructor
    · simpa [stripFund] using hz
    · change (z+(a:ℂ)*(n:ℂ)*I).im∈Ico 0 a
      simp [n]
      constructor <;> nlinarith
  refine ⟨n,hf,?_⟩
  have ha0 : (a:ℂ)≠0 := by exact_mod_cast ha.ne'
  have hdiv : (z+(a:ℂ)*(n:ℂ)*I)/(a:ℂ)=z/(a:ℂ)+(n:ℂ)*I := by
    rw [add_div];congr 1;field_simp
  rw [expA,hdiv]
  exact peripheral_period_int (z:=z/(a:ℂ)) (h:=1/a) (by
    change (z/(a:ℂ)).re∈Ioo 0 (1/a)
    rw [Complex.div_ofReal_re]
    exact ⟨div_pos hz.1 ha,(div_lt_iff₀ ha).2 (by rw [one_div_mul_cancel ha.ne']; exact hz.2)⟩)
    (fun z _=>annularExp_period z) n

/-- Actual support of the metric in the physical annular quotient.
Using the half-open fundamental rectangle includes the radial seam
without any spurious energy or multiplicity. -/
def physicalSupport (a : ℝ) (H : Set ℝ) : Set ℂ :=
  expA a '' (stripFund a∩Complex.im ⁻¹' H)

def density (a : ℝ) (H : Set ℝ) : ℂ→ℝ≥0∞ :=
  (physicalSupport a H).indicator (fun w=>‖coeff a*w‖ₑ⁻¹)

lemma fund_meas (a : ℝ) : MeasurableSet (stripFund a) :=
  (measurableSet_Ioo.preimage continuous_re.measurable).inter
    (measurableSet_Ico.preimage continuous_im.measurable)

lemma physicalSupport_meas {a : ℝ} (ha : 0<a) {H : Set ℝ} (hH : MeasurableSet H) :
    MeasurableSet (physicalSupport a H) :=
  ((fund_meas a).inter (hH.preimage continuous_im.measurable)).image_of_continuousOn_injOn
    (fun z _=>(expA_deriv a z).continuousAt.continuousWithinAt)
    ((expA_inj_fund ha).mono inter_subset_left)

theorem density_meas {a : ℝ} (ha : 0<a) {H : Set ℝ} (hH : MeasurableSet H) :
    Measurable (density a H) :=
  ((continuous_const.mul continuous_id).measurable.enorm.inv).indicator (physicalSupport_meas ha hH)

/-- Exact physical energy = actual area of the support in a single
fundamental strip. This is an actual analytic pushdown, not a scalar
assumption on the abstract end metric. -/
theorem density_energy {a : ℝ} (ha : 0<a) {H : Set ℝ} (hH : MeasurableSet H) :
    (∫⁻ w,(density a H w)^2) = volume (Ico 0 a∩H) := by
  let D := stripFund a∩Complex.im ⁻¹' H
  have hD : MeasurableSet D := (fund_meas a).inter (hH.preimage continuous_im.measurable)
  have hSupp := physicalSupport_meas ha hH
  have he : (fun w=>(density a H w)^2)=(physicalSupport a H).indicator (fun w=> (‖coeff a*w‖ₑ⁻¹)^2) := by
    funext w
    by_cases hw : w∈physicalSupport a H <;> simp [density,hw]
  rw [he,lintegral_indicator hSupp]
  change (∫⁻ w in (expA a '' D),(‖coeff a*w‖ₑ⁻¹)^2)=_
  have hd : ∀ z∈D,HasFDerivWithinAt (expA a)
      ((ContinuousLinearMap.toSpanSingleton ℂ (coeff a*expA a z)).restrictScalars ℝ) D z :=
    fun z _=>((expA_deriv a z).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD hd
    ((expA_inj_fund ha).mono inter_subset_left)]
  have hEq : ∀ z∈D,
      ENNReal.ofReal |((ContinuousLinearMap.toSpanSingleton ℂ (coeff a*expA a z)).restrictScalars ℝ).det| *
        (‖coeff a*expA a z‖ₑ⁻¹)^2=1 := by
    intro z hz
    rw [det_smulRight,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]
    have hn : ‖coeff a*expA a z‖ₑ≠0 := by
      exact eNorm_ne_zero.2 (mul_ne_zero (coeff_ne_zero ha) (expA_ne_zero a z))
    rw [←mul_pow,ENNReal.mul_inv_cancel hn eNorm_ne_top,one_pow]
  rw [setLIntegral_congr_fun hD hEq,lintegral_const,one_mul]
  have hD' : D=Complex.measurableEquivRealProd ⁻¹' (Ioo (0:ℝ) 1 ×ˢ (Ico 0 a∩H)) := by
    ext z
    change ((z.re∈Ioo 0 1∧z.im∈Ico 0 a)∧z.im∈H)↔(z.re∈Ioo 0 1∧z.im∈Ico 0 a∧z.im∈H)
    tauto
  rw [Measure.restrict_apply_univ,hD',
    Complex.volume_preserving_equiv_real_prod.measure_preimage (measurableSet_Ioo.prod (measurableSet_Ico.inter hH)).nullMeasurableSet,
    Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one,one_mul]

/-- Physical support of the pushed metric is exactly its periodic
strip support, regardless of the number of turns of the actual lift. -/
theorem density_support_iff {a : ℝ} (ha : 0<a) {H : Set ℝ}
    (hPer : ∀ x : ℝ,∀ n : ℤ,x+a*(n:ℝ)∈H↔x∈H) {z : ℂ} (hz : z.re∈Ioo 0 1) :
    expA a z∈physicalSupport a H ↔ z.im∈H := by
  constructor
  · rintro ⟨w,⟨hw,hH⟩,he⟩
    obtain ⟨n,hn⟩ := expA_eq_deck ha he.symm
    have him : w.im=z.im+a*(n:ℝ) := by simpa using congrArg im hn
    exact (hPer z.im n).1 (him ▸ hH)
  · intro h
    obtain ⟨n,hn,he⟩ := expA_fund_rep ha hz
    refine ⟨z+(a:ℂ)*(n:ℂ)*I,⟨hn,?_⟩,he⟩
    change (z+(a:ℂ)*(n:ℂ)*I).im∈H
    simpa using (hPer z.im n).2 h

/-- Exact pullback metric on a genuine velocity at any physical
height in the strip. -/
theorem density_pull_velocity {a : ℝ} (ha : 0<a) {H : Set ℝ}
    (hPer : ∀ x : ℝ,∀ n : ℤ,x+a*(n:ℝ)∈H↔x∈H)
    {z : ℂ} (hz : z.re∈Ioo 0 1) (v : ℂ) :
    density a H (expA a z)*‖(coeff a*expA a z)*v‖ₑ =
      if z.im∈H then ‖v‖ₑ else 0 := by
  have h := density_support_iff ha hPer hz
  unfold density
  by_cases hm : z.im∈H
  · rw [indicator_of_mem (h.2 hm),if_pos hm,eNorm_mul (coeff a*expA a z) v,←mul_assoc,
      ENNReal.inv_mul_cancel (by exact eNorm_ne_zero.2 (mul_ne_zero (coeff_ne_zero ha) (expA_ne_zero a z))) eNorm_ne_top,one_mul]
  · have hnot : expA a z∉physicalSupport a H := fun h'=>hm (h.1 h')
    simp [hnot,hm]

/-- Actual pushed metric area bound for the canonical remaining end
arcs, by the existing strip complement interval estimate. -/
theorem density_end_area {a b : ℝ} (ha : 0<a) {r : ℕ} (lo hi : Fin r→ℝ)
    (hl : ∀ j,lo j≤hi j) (hb : ∀ j,0≤lo j) (hA : ∀ j,hi j≤a)
    (hd : Pairwise fun i j=>Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j) (hi j)))
    (C : Set ℝ) (hC : C.Nonempty) (hCJ : ∀ j,Disjoint C (Ioo (lo j) (hi j))) :
    (∫⁻ w,(density a {x | Metric.infDist x C≤1} w)^2)≤
      ENNReal.ofReal (a-∑ j,(hi j-lo j)+2*r) := by
  have hm : MeasurableSet {x : ℝ | Metric.infDist x C≤1} :=
    (Metric.continuous_infDist_pt C).measurable measurableSet_Iic
  rw [density_energy ha hm]
  simpa only [zero_add] using end_area (a:=a) (b:=0) lo hi hl hb (by simpa using hA) hd C hC hCJ ha.le

/-- Every actual smooth lift traversing the height-one strip, with
endpoint approaching the remaining periodic end arcs, has length at
least one in the pushed metric. The speed here is the actual chain
rule speed of expA composed with the lifted path. -/
theorem density_end_length {a : ℝ} (ha : 0<a) {C : Set ℝ}
    (hPer : ∀ x : ℝ,∀ n : ℤ,Metric.infDist (x+a*(n:ℝ)) C≤1↔Metric.infDist x C≤1)
    {x y x' y' : ℝ→ℝ}
    (hx : ∀ t∈Ioo (0:ℝ) 1,HasDerivAt x (x' t) t)
    (hy : ∀ t∈Ioo (0:ℝ) 1,HasDerivAt y (y' t) t)
    (hxc : ContinuousOn x' (Ioo 0 1)) (hyc : ContinuousOn y' (Ioo 0 1))
    (hStrip : ∀ t∈Ioo (0:ℝ) 1,y t∈Ioo 0 1)
    (h0 : Tendsto y (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto y (𝓝[<] 1) (𝓝 1))
    (h2 : Tendsto (fun t=>Metric.infDist (x t) C) (𝓝[<] 1) (𝓝 0)) :
    1≤∫⁻ t in Ioo (0:ℝ) 1,
      density a {s | Metric.infDist s C≤1} (expA a ((y t:ℂ)+x t*I)) *
        ‖(coeff a*expA a ((y t:ℂ)+x t*I))*((y' t:ℂ)+x' t*I)‖ₑ := by
  let H := {s : ℝ | Metric.infDist s C≤1}
  have hm : MeasurableSet (Ioo (0:ℝ) 1 ∩ {t | Metric.infDist (x t) C≤1}) := by
    have hcont : ContinuousOn x (Ioo (0:ℝ) 1) := fun t ht=>(hx t ht).continuousAt.continuousWithinAt
    let D := Ioo (0:ℝ) 1
    let f := fun t=>Metric.infDist (x t) C
    have hc : ContinuousOn f D := (Metric.continuous_infDist_pt C).comp_continuousOn hcont
    have hp : Measurable (D.piecewise f (fun _=>0)) := hc.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo
    convert (measurableSet_Ioo.inter (hp measurableSet_Iic)) using 1
    ext t
    constructor
    · rintro ⟨ht,hh⟩;exact ⟨ht,by simpa [D,piecewise_eq_of_mem D f _ ht] using hh⟩
    · rintro ⟨ht,hh⟩;exact ⟨ht,by simpa [D,piecewise_eq_of_mem D f _ ht] using hh⟩
  have hpoint : ∀ t∈Ioo (0:ℝ) 1 ∩ {t | Metric.infDist (x t) C≤1},
      density a H (expA a ((y t:ℂ)+x t*I)) *
          ‖(coeff a*expA a ((y t:ℂ)+x t*I))*((y' t:ℂ)+x' t*I)‖ₑ =
        ENNReal.ofReal (Real.sqrt (x' t^2+y' t^2)) := by
    intro t ht
    have hz : ((y t:ℂ)+x t*I).re∈Ioo 0 1 := by simpa using hStrip t ht.1
    have hmem : ((y t:ℂ)+x t*I).im∈H := by simpa [H] using ht.2
    rw [density_pull_velocity ha hPer hz,if_pos hmem,←ofReal_norm]
    congr 1
    rw [Complex.norm_def]
    simp [Complex.normSq_apply,pow_two,add_comm]
  calc
    1≤∫⁻ t in Ioo (0:ℝ) 1 ∩ {t | Metric.infDist (x t) C≤1},
        ENNReal.ofReal (Real.sqrt (x' t^2+y' t^2)) := end_length hx hy hxc hyc h0 h1 h2
    _ = ∫⁻ t in Ioo (0:ℝ) 1 ∩ {t | Metric.infDist (x t) C≤1},
      density a H (expA a ((y t:ℂ)+x t*I)) *
        ‖(coeff a*expA a ((y t:ℂ)+x t*I))*((y' t:ℂ)+x' t*I)‖ₑ :=
      (setLIntegral_congr_fun hm hpoint).symm
    _ ≤ _ := lintegral_mono_set inter_subset_left


end
end GeneralMultibrot.PrimitiveActualEndMetric
