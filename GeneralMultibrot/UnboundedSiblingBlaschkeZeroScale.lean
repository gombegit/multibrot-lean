/- The actual nonzero zeros have linear displacement and quadratic
radial deficit at the degenerate unicritical Blaschke return. -/
module
public import GeneralMultibrot.UnboundedSiblingBlaschkeModel
public import GeneralMultibrot.UnboundedSiblingBlaschkeClusters
public import GeneralMultibrot.UnboundedActualSiblingRotation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped BigOperators
namespace GeneralMultibrot.UnboundedSiblingBlaschkeModel
open GeneralMultibrot.UnboundedSiblingRootProduct
open GeneralMultibrot.UnboundedSiblingBlaschkePolynomials
open GeneralMultibrot.ActualBasinBlaschke (m)
open GeneralMultibrot.UnboundedActualSiblingRotation
open GeneralMultibrot.ActualDynamicalRayOrder
set_option maxHeartbeats 2400000

theorem rootZero_defect {t:ℝ} (ht:0<t) (ht1:t<1) {w:ℂ} (hw:‖w‖=1):
    1-‖rootZero t w‖^2=(1-t^2)^2/‖1-(t:ℂ)^2*w‖^2 := by
  have he:rootZero t w= -m (t:ℂ) ((t:ℂ)*w):=by
    unfold rootZero m
    rw [show (starRingEnd ℂ) (t:ℂ)=(t:ℂ) by simp,←neg_div]
    congr 1 <;> ring
  have h:=moebius_norm_difference (t:ℂ) ((t:ℂ)*w)
  rw [norm_mul,hw,mul_one,norm_real,Real.norm_of_nonneg ht.le,
    show (starRingEnd ℂ) (t:ℂ) * ((t:ℂ)*w)=(t:ℂ)^2*w by simp;ring] at h
  have hD:‖1-(t:ℂ)^2*w‖≠0:=norm_ne_zero_iff.2 (by
    have hh:=moebius_den_ne (a:=((t^2:ℝ):ℂ)) (z:=w)
      (by rw [norm_real,Real.norm_of_nonneg (sq_nonneg _)];nlinarith) hw.le
    simpa using hh)
  rw [he,norm_neg,m,norm_div,show (starRingEnd ℂ) (t:ℂ)*((t:ℂ)*w)=(t:ℂ)^2*w by simp;ring,div_pow]
  rw [show ((t:ℂ)*w-(t:ℂ))=(t:ℂ)*(w-1) by ring] at h
  field_simp [hD]
  nlinarith [h]

theorem rootZero_distance {t:ℝ} (ht:0<t) (ht1:t<1) {w:ℂ} (hw:‖w‖=1):
    ‖rootZero t w-1‖=(1-t)*‖1+(t:ℂ)*w‖/‖1-(t:ℂ)^2*w‖ := by
  have hD:1-(t:ℂ)^2*w≠0:=by
    have hh:=moebius_den_ne (a:=((t^2:ℝ):ℂ)) (z:=w)
      (by rw [norm_real,Real.norm_of_nonneg (sq_nonneg _)];nlinarith) hw.le
    simpa using hh
  have he:rootZero t w-1=-(1-(t:ℂ))*(1+(t:ℂ)*w)/(1-(t:ℂ)^2*w):=by
    unfold rootZero
    apply (eq_div_iff hD).2
    rw [sub_mul,div_mul_cancel₀ _ hD,one_mul]
    ring
  rw [he,norm_div,norm_mul,norm_neg,←Complex.ofReal_one,←Complex.ofReal_sub,norm_real,Real.norm_of_nonneg (by linarith)]

/-- Degree-only constants for all true zeros; no orbit period enters.
The inequalities are required only as the explicit radius tends to 1. -/
theorem actual_root_zero_scale (d:ℕ) (hd:2≤d):
    ∃ C ρ:ℝ,0<C ∧ 0<ρ ∧
      ∀ t:ℝ,0<t→t<1→1-t<ρ→∀ w:ℂ,w^d=1→w≠1→
      ‖rootZero t w-1‖≤C*(1-t) ∧
      (1:ℝ)/4*(1-t)^2≤1-‖rootZero t w‖^2 ∧
      1-‖rootZero t w‖^2≤C*(1-t)^2 := by
  obtain ⟨g,hg,hGap⟩:=actual_root_rotation_gap d hd
  let C:=max (4/g) (16/g^2)+1
  have hC:0<C:=by dsimp [C];positivity
  refine ⟨C,g/4,hC,by positivity,?_⟩
  intro t ht ht1 htGap w hw hw1
  have hwN:‖w‖=1:=Complex.norm_eq_one_of_pow_eq_one hw (by omega)
  have hGapw:g≤‖w-1‖:=hGap w hw hw1
  have hDenL:g/2≤‖1-(t:ℂ)^2*w‖:=by
    have h1:‖1-w‖≤‖1-(t:ℂ)^2*w‖+‖((t:ℂ)^2-1)*w‖:=by
      calc _=‖(1-(t:ℂ)^2*w)+((t:ℂ)^2-1)*w‖:=by congr 1;ring
           _≤_:=norm_add_le _ _
    rw [norm_mul,hwN,mul_one,←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,norm_real,Real.norm_of_nonpos (by nlinarith)] at h1
    have h2:‖1-w‖=‖w-1‖:=norm_sub_rev _ _
    simp only [Complex.ofReal_one,Complex.ofReal_pow] at h1
    rw [h2] at h1
    nlinarith
  have hDen:0<‖1-(t:ℂ)^2*w‖:=lt_of_lt_of_le (by positivity) hDenL
  have hDenU:‖1-(t:ℂ)^2*w‖≤2:=by
    calc _≤‖(1:ℂ)‖+‖(t:ℂ)^2*w‖:=norm_sub_le _ _
         _=1+t^2:=by rw [norm_one,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg ht.le,hwN,mul_one]
         _≤2:=by nlinarith
  have hNum:‖1+(t:ℂ)*w‖≤2:=by
    calc _≤‖(1:ℂ)‖+‖(t:ℂ)*w‖:=norm_add_le _ _
         _=1+t:=by rw [norm_one,norm_mul,norm_real,Real.norm_of_nonneg ht.le,hwN,mul_one]
         _≤2:=by linarith
  have hC1:4/g≤C:=by dsimp [C];linarith [le_max_left (4/g) (16/g^2)]
  have hC2:16/g^2≤C:=by dsimp [C];linarith [le_max_right (4/g) (16/g^2)]
  have hδ:0<1-t:=sub_pos.2 ht1
  refine ⟨?_,?_,?_⟩
  · rw [rootZero_distance ht ht1 hwN]
    calc _≤((1-t)*2)/‖1-(t:ℂ)^2*w‖:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNum hδ.le) hDen.le
         _≤((1-t)*2)/(g/2):=div_le_div_of_nonneg_left (by positivity) (by positivity) hDenL
         _=(4/g)*(1-t):=by field_simp;ring
         _≤_:=mul_le_mul_of_nonneg_right hC1 hδ.le
  · rw [rootZero_defect ht ht1 hwN]
    have h1:(1-t)^2≤(1-t^2)^2:=by nlinarith [mul_nonneg ht.le (sub_nonneg.2 ht1.le)]
    have h2:‖1-(t:ℂ)^2*w‖^2≤4:=by nlinarith
    calc _=(1-t)^2/4:=by ring
         _≤(1-t^2)^2/4:=div_le_div_of_nonneg_right h1 (by norm_num)
         _≤_:=div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hDen) h2
  · rw [rootZero_defect ht ht1 hwN]
    have h1:(1-t^2)^2≤4*(1-t)^2:=by nlinarith [mul_nonneg ht.le (sub_nonneg.2 ht1.le)]
    have h2:(g/2)^2≤‖1-(t:ℂ)^2*w‖^2:=by nlinarith
    calc _≤4*(1-t)^2/‖1-(t:ℂ)^2*w‖^2:=div_le_div_of_nonneg_right h1 (sq_nonneg _)
         _≤4*(1-t)^2/(g/2)^2:=div_le_div_of_nonneg_left (by positivity) (by positivity) h2
         _=(16/g^2)*(1-t)^2:=by field_simp;ring
         _≤_:=mul_le_mul_of_nonneg_right hC2 (sq_nonneg _)

end GeneralMultibrot.UnboundedSiblingBlaschkeModel
