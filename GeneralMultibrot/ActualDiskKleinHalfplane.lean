/- Actual hyperbolic geodesic segments are affine chords after
the Klein change of disk coordinates. Use an unnormalized affine
functional, so no inferred convexity of the Poincaré Euclidean
picture is needed. -/
module
public import GeneralMultibrot.ActualGeodesicInverseLipschitz
public import GeneralMultibrot.CanonicalStripAutomorphism
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 2000000

def kleinFunctional (c:ℝ)(β z:ℂ):ℝ:=c*(1+Complex.normSq z)+(β*z).re

def mobFunctionalNumerator (c:ℝ)(β a z:ℂ):ℝ:=
  c*(Complex.normSq (1+conj a*z)+Complex.normSq (z+a))+
    (β*(z+a)*conj (1+conj a*z)).re

theorem actual_mob_functional_numerator (c:ℝ)(β a z:ℂ)(ha:‖a‖<1)(hz:‖z‖<1):
    kleinFunctional c β (mob a z)*Complex.normSq (1+conj a*z)=
    mobFunctionalNumerator c β a z:=by
  have hD:Complex.normSq (1+conj a*z)≠0:=by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (mob_den ha hz))
  let w:=1+conj a*z
  let u:=z+a
  have hDw:Complex.normSq w≠0:=hD
  change (c*(1+Complex.normSq (u/w))+(β*(u/w)).re)*Complex.normSq w=
    c*(Complex.normSq w+Complex.normSq u)+(β*u*conj w).re
  rw [Complex.normSq_div]
  simp only [Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.conj_re,Complex.conj_im]
  field_simp [hDw] <;> ring

theorem actual_mob_weighted_functional (c:ℝ)(β a v:ℂ)(t:ℝ):
    mobFunctionalNumerator c β a ((t:ℂ)*v)=
      ((1-t)*(1-t*Complex.normSq v))*kleinFunctional c β a+
        t*mobFunctionalNumerator c β a v:=by
  simp only [mobFunctionalNumerator,kleinFunctional,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem actual_klein_halfplane_geodesic {c:ℝ}{β a b:ℂ}(ha:‖a‖<1)(hb:‖b‖<1)
    (hA:0≤kleinFunctional c β a)(hB:0≤kleinFunctional c β b):
    ∀t∈Icc (0:ℝ) 1,0≤kleinFunctional c β (mob a ((t:ℂ)*mob (-a) b)):=by
  intro t ht
  let v:=mob (-a) b
  have hv:‖v‖<1:=UnboundedDiskMetric.mob_neg_lt ha hb
  have hvE:mob a v=b:=mob_neg_mob ha hb
  have htV:‖(t:ℂ)*v‖<1:=by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  have hV:Complex.normSq v≤1:=by
    rw [Complex.normSq_eq_norm_sq];nlinarith[norm_nonneg v,hv]
  have hV0:0≤Complex.normSq v:=Complex.normSq_nonneg _
  have hα:0≤(1-t)*(1-t*Complex.normSq v):=by
    apply mul_nonneg (sub_nonneg.2 ht.2)
    apply sub_nonneg.2
    exact (mul_le_of_le_one_left hV0 ht.2).trans hV
  have hN:0≤mobFunctionalNumerator c β a v:=by
    rw [←actual_mob_functional_numerator c β a v ha hv,hvE]
    exact mul_nonneg hB (Complex.normSq_nonneg _)
  have hW:=actual_mob_weighted_functional c β a v t
  have hNon:0≤mobFunctionalNumerator c β a ((t:ℂ)*v):=by
    rw [hW];exact add_nonneg (mul_nonneg hα hA) (mul_nonneg ht.1 hN)
  rw [←actual_mob_functional_numerator c β a ((t:ℂ)*v) ha htV] at hNon
  have hDen:0<Complex.normSq (1+conj a*((t:ℂ)*v)):=by
    rw [Complex.normSq_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.2 (mob_den ha htV))
  exact nonneg_of_mul_nonneg_left hNon hDen

theorem actual_mob_halfplane_functional {a ω z:ℂ}(ha:‖a‖<1)(hω:‖ω‖=1)(hz:‖z‖<1):
    (mob a (ω*z)).re*Complex.normSq (1+conj a*(ω*z))=
    kleinFunctional a.re ((1+(conj a)^2)*ω) z:=by
  have hv:‖ω*z‖<1:=by rw [norm_mul,hω,one_mul];exact hz
  have H:=actual_mob_functional_numerator 0 1 a (ω*z) ha hv
  simp only [kleinFunctional,mobFunctionalNumerator,zero_mul,zero_add,one_mul] at H
  rw [H]
  have hωs:Complex.normSq ω=1:=by rw [Complex.normSq_eq_norm_sq,hω];norm_num
  have hωs':ω.re^2+ω.im^2=1:=by simpa [Complex.normSq_apply,pow_two] using hωs
  simp only [kleinFunctional,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,
    Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,pow_two]
  linear_combination (a.re*(z.re^2+z.im^2))*hωs'

end GeneralMultibrot.ActualCircleEnergySeparation
