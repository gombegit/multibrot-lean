/- Actual Stage F length conversion. A physical locally Lipschitz
curve lifted to a true universal disk cover has upper-half-plane
variation controlled by its hyperbolic line integral. All constants
are universal, independent of punctures and of the degree. -/
module
public import GeneralMultibrot.ActualMotionBasinRetraction
public import GeneralMultibrot.UnboundedActualHalfplaneMaps
public import GeneralMultibrot.TauCeti.MeasureTheory.Function.MetricDerivative.Variation
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal NNReal unitInterval UpperHalfPlane ComplexConjugate
open GeneralMultibrot.ActualMotionQuasisymmetry
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedActualPairPath GeneralMultibrot.UnboundedActualHalfplaneMaps
open GeneralMultibrot.UnboundedFiniteOrbitArea GeneralMultibrot.UnboundedShortenDiskAdapter
open GeneralMultibrot.UnboundedShorten
namespace GeneralMultibrot.SatelliteActualHyperbolicVariation
set_option maxHeartbeats 3500000
variable [DynamicsDegree]

def gap (a b:ℂ):ℝ:=‖1-conj a*b‖-‖a-b‖

lemma gap_diag {a:ℂ} (ha:‖a‖<1):gap a a=1-‖a‖^2:=by
  have hA:0≤1-‖a‖^2:=by nlinarith [norm_nonneg a]
  unfold gap
  rw [sub_self,norm_zero,sub_zero,Complex.conj_mul',←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg hA]

lemma dd_le_gap {a b:ℂ} (ha:‖a‖<1) (hb:‖b‖<1):
    dd a b≤2*‖a-b‖/gap a b:=by
  have hD:0<‖1-conj a*b‖:=norm_pos_iff.2 (Pick.den_ne ha hb)
  have hpd:=pd_lt_one ha hb
  have hgp:0<gap a b:=by
    unfold gap
    rw [pd,div_lt_one hD] at hpd;linarith
  have e:=Real.log_le_sub_one_of_pos (show 0<(1+pd a b)/(1-pd a b) from div_pos (by linarith [pd_nonneg a b]) (by linarith))
  unfold dd
  refine e.trans (le_of_eq ?_)
  set N:=‖a-b‖
  set D:=‖1-conj a*b‖
  have hgap:0<D-N:=hgp
  change (1+N/D)/(1-N/D)-1=2*N/(D-N)
  rw [show 1-N/D=(D-N)/D by field_simp,
    show 1+N/D=(D+N)/D by field_simp]
  field_simp [hD.ne',hgap.ne']
  <;> ring

lemma local_hp_Lips {a:ℂ} (ha:‖a‖<1):
    ∃ S∈𝓝 a,∀ x∈S,∀ y∈S,dist (toHp x) (toHp y)≤(4/(1-‖a‖^2))*‖x-y‖:=by
  have hg:0<1-‖a‖^2:=by nlinarith [norm_nonneg a]
  have hC:Continuous (fun z:ℂ × ℂ=>gap z.1 z.2):=by unfold gap;fun_prop
  have hN:∀ᶠ z:ℂ × ℂ in 𝓝 (a,a), (1-‖a‖^2)/2<gap z.1 z.2:=hC.continuousAt.eventually
    (Ioi_mem_nhds (by change (1-‖a‖^2)/2<gap a a;rw [gap_diag ha];linarith))
  rw [nhds_prod_eq] at hN
  obtain ⟨U,hU,V,hV,hUV⟩:=Filter.mem_prod_iff.mp hN
  refine ⟨U∩V∩ball (0:ℂ) 1,inter_mem (inter_mem hU hV) (isOpen_ball.mem_nhds (mem_ball1.2 ha)),?_⟩
  intro x hx y hy
  have hx':‖x‖<1:=mem_ball1.1 hx.2
  have hy':‖y‖<1:=mem_ball1.1 hy.2
  have hp:=hUV (show (x,y)∈U×ˢV from ⟨hx.1.1,hy.1.2⟩)
  change (1-‖a‖^2)/2<gap x y at hp
  rw [dd_toHp hx' hy']
  refine (dd_le_gap hx' hy').trans ?_
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by linarith) hg]
  nlinarith [mul_nonneg (norm_nonneg (x-y)) (show 0≤2*gap x y-(1-‖a‖^2) by linarith)]

lemma hp_dist_locallyLip {F:ℝ→ℂ} (hF:LocallyLipschitz F) (hm:∀t,‖F t‖<1) (w:ℍ):
    LocallyLipschitz (fun t=>dist w (toHp (F t))):=by
  intro t
  obtain ⟨S,hS,hB⟩:=local_hp_Lips (hm t)
  obtain ⟨K,V,hV,hK⟩:=hF t
  let C:ℝ:=4/(1-‖F t‖^2)
  have hC:0≤C:=by
    dsimp [C]
    have : 0<1-‖F t‖^2:=by nlinarith [norm_nonneg (F t),hm t]
    positivity
  refine ⟨C.toNNReal*K,V∩F⁻¹' S,inter_mem hV (hF.continuous.continuousAt.preimage_mem_nhds hS),?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,NNReal.coe_mul,Real.coe_toNNReal _ hC]
  calc |dist w (toHp (F x))-dist w (toHp (F y))|≤dist (toHp (F x)) (toHp (F y)):=by rw [dist_comm w (toHp (F x)),dist_comm w (toHp (F y))];exact abs_dist_sub_le _ _ _
    _≤C*‖F x-F y‖:=hB _ hx.2 _ hy.2
    _≤C*(K*dist x y):=by
      gcongr
      simpa [dist_eq_norm] using hK.dist_le_mul x hx.1 y hy.1
    _=C*K*dist x y:=by ring

lemma hp_dist_deriv_bound {F:ℝ→ℂ} (hF:Continuous F) (hm:∀t,‖F t‖<1) (w:ℍ)
    {t:ℝ} (hf:DifferentiableAt ℝ F t)
    (hg:DifferentiableAt ℝ (fun t=>dist w (toHp (F t))) t):
    ‖deriv (fun t=>dist w (toHp (F t))) t‖≤(4/(1-‖F t‖^2))*‖deriv F t‖:=by
  obtain ⟨S,hS,hB⟩:=local_hp_Lips (hm t)
  refine norm_deriv_le_of hf hg ?_
  filter_upwards [hF.continuousAt.preimage_mem_nhds hS] with x hx
  rw [Real.norm_eq_abs]
  rw [dist_comm w (toHp (F x)),dist_comm w (toHp (F t))]
  exact (abs_dist_sub_le _ _ _).trans (hB _ hx _ (mem_of_mem_nhds hS))

lemma hyperbolic_variation_bound {F:ℝ→ℂ} (hF:LocallyLipschitz F) (hm:∀t,‖F t‖<1):
    eVariationOn (fun t=>toHp (F t)) (Icc (0:ℝ) 1)≤
      ∫⁻ t in Icc (0:ℝ) 1,ENNReal.ofReal ((4/(1-‖F t‖^2))*‖deriv F t‖):=by
  refine le_trans (eVariationOn.le_lintegral_of_edist_le_lintegral (μ:=volume) ?_) (lintegral_mono_set Ioc_subset_Icc_self)
  intro a ha b hb
  wlog hab:a≤b generalizing a b
  · rw [edist_comm,uIoc_comm];exact this b hb a ha (by exact le_of_not_ge hab)
  rw [uIoc_of_le hab,edist_dist]
  let v:=fun t=>dist (toHp (F a)) (toHp (F t))
  have hV:=hp_dist_locallyLip hF hm (toHp (F a))
  have e:=ftc hV (a:=a) (b:=b) hab
    (g:=fun t=>ENNReal.ofReal ((4/(1-‖F t‖^2))*‖deriv F t‖)) (by
      filter_upwards [ae_diff hF] with t ht _ hg
      apply ENNReal.ofReal_le_ofReal
      exact (Real.le_norm_self _).trans (hp_dist_deriv_bound hF.continuous hm _ ht hg))
  rw [setLIntegral_congr Ioc_ae_eq_Icc]
  change ENNReal.ofReal (dist (toHp (F a)) (toHp (F b)))≤_
  simpa [v] using e

end GeneralMultibrot.SatelliteActualHyperbolicVariation
