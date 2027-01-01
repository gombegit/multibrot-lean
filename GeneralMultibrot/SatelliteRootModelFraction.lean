/- Exact symmetric partial fractions for the general-degree parabolic root model.
This is purely rational algebra and cannot by itself supply the physical basin conjugacy. -/
module
public import GeneralMultibrot.SatelliteRootModelPoles
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Polynomial
open scoped Real
namespace GeneralMultibrot.SatelliteTwoCoords

lemma modelDen_ne_off_real {d:ℕ}(hd:0<d){z:ℂ}(hz:z.im≠0) :
    (modelDen d).eval z≠0 := fun h=>hz (modelDen_root_real hd h)

lemma rootHalfPlaneModel_odd (d:ℕ)(z:ℂ) : rootHalfPlaneModel d (-z) = -rootHalfPlaneModel d z := by
  unfold rootHalfPlaneModel
  rw [show -z+I=-(z-I) by ring,show -z-I=-(z+I) by ring]
  rw [neg_pow (z-I) d,neg_pow (z+I) d]
  set a := (z+I)^d
  set b := (z-I)^d
  set q := (-1:ℂ)^d
  have hq:q≠0:=pow_ne_zero _ (by norm_num)
  change (d:ℂ)*I*(q*b+q*a)/(q*b-q*a)= -((d:ℂ)*I*(a+b)/(a-b))
  have he₁ : q*b+q*a=q*(a+b) := by ring
  have he₂ : q*b-q*a=q*(-(a-b)) := by ring
  rw [he₁,he₂]
  by_cases h:a-b=0
  · simp [h]
  · field_simp [hq,h]

private lemma model_div_term {d:ℕ}(hd:0<d){z:ℂ}(hz:z.im≠0) :
    rootHalfPlaneModel d z=(d:ℂ)*z - (z^2+1)*((modelDen d).derivative.eval z/(modelDen d).eval z) := by
  have hden := modelDen_ne_off_real hd hz
  have h := modelDen_derivative_identity hd z
  rw [rootHalfPlaneModel,←modelNum_eval,←modelDen_eval]
  field_simp [hden]
  linear_combination h

lemma rootHalfPlaneModel_partial {d:ℕ}(hd:0<d){z:ℂ}(hz:z.im≠0) :
    rootHalfPlaneModel d z = z-(modelDen d).roots.sum-
      ((modelDen d).roots.map fun b=>(b^2+1)/(z-b)).sum := by
  classical
  have hden := modelDen_ne_off_real hd hz
  rw [model_div_term hd hz,(IsAlgClosed.splits (modelDen d)).eval_derivative_div_eval_of_ne_zero hden]
  have horig : (z^2+1)*((modelDen d).roots.map fun b=>1/(z-b)).sum =
      ((modelDen d).roots.map fun b=>z+b+(b^2+1)/(z-b)).sum := by
    rw [←Multiset.sum_map_mul_left]
    congr 1
    apply Multiset.map_congr rfl
    intro b hb
    have hbr := modelDen_roots_real hd hb
    have hbz : z-b≠0 := by
      intro he
      have e := congrArg Complex.im (sub_eq_zero.1 he)
      exact hz (e.trans hbr)
    field_simp [hbz]
    ring
  rw [horig,Multiset.sum_map_add,Multiset.sum_map_add]
  simp only [Multiset.map_id']
  rw [Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul]
  rw [modelDen_roots_card hd]
  have hdadd : (d:ℂ)=((d-1:ℕ):ℂ)+1 := by exact_mod_cast (show d=d-1+1 by omega)
  rw [hdadd]
  ring

lemma rootHalfPlaneModel_symmetric {d:ℕ}(hd:0<d){z:ℂ}(hz:z.im≠0) :
    rootHalfPlaneModel d z =
      z*(1-((modelDen d).roots.map fun b=>(b^2+1)/(z^2-b^2)).sum) := by
  classical
  have hm := rootHalfPlaneModel_partial hd (z := -z) (by simpa using hz)
  have hp := rootHalfPlaneModel_partial hd hz
  rw [rootHalfPlaneModel_odd] at hm
  have hs : ((modelDen d).roots.map fun b=>(b^2+1)/(z-b)).sum-
      ((modelDen d).roots.map fun b=>(b^2+1)/(-z-b)).sum =
      2*z*((modelDen d).roots.map fun b=>(b^2+1)/(z^2-b^2)).sum := by
    rw [←Multiset.sum_map_sub,←Multiset.sum_map_mul_left]
    congr 1
    apply Multiset.map_congr rfl
    intro b hb
    have hbr := modelDen_roots_real hd hb
    have h₁:z-b≠0:=by
      intro he
      exact hz ((congrArg Complex.im (sub_eq_zero.1 he)).trans hbr)
    have h₂:z+b≠0:=by
      intro he
      have h := congrArg Complex.im he
      simp [hbr] at h
      exact hz h
    have h₃:-z-b≠0:=by
      intro he
      apply h₂
      linear_combination -he
    have h₄:z^2-b^2≠0:=by
      rw [show z^2-b^2=(z-b)*(z+b) by ring]
      exact mul_ne_zero h₁ h₂
    field_simp [h₁,h₂,h₃,h₄]
    ring
  linear_combination (hp-hm-hs)/2
end GeneralMultibrot.SatelliteTwoCoords
