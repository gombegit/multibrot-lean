/- Odd rational square-coordinate identity, and elementary denominator estimates.
This prepares a genuine summable divided difference bound for the general degree root model. -/
module
public import GeneralMultibrot.SatelliteRootModelDynamics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Polynomial
open scoped Real UpperHalfPlane
namespace GeneralMultibrot.SatelliteTwoCoords

noncomputable def poleMass (d:ℕ) : ℂ :=
  ((modelDen d).roots.map fun b=>b^2+1).sum
noncomputable def poleKernel (d:ℕ)(q:ℂ) : ℂ :=
  ((modelDen d).roots.map fun b=>(b^2+1)/(q-b^2)).sum
noncomputable def poleMoment (d:ℕ)(q:ℂ) : ℂ :=
  ((modelDen d).roots.map fun b=>(b^2+1)*b^2/(q-b^2)).sum
noncomputable def squareRemainder (d:ℕ)(q:ℂ) : ℂ :=
  -2*poleMoment d q+poleKernel d q*(poleMass d+poleMoment d q)

lemma square_ne_pole {d:ℕ}(hd:0<d){z b:ℂ}(hz:z.im≠0)
    (hb:b∈(modelDen d).roots) : z^2-b^2≠0 := by
  have hbr:=modelDen_roots_real hd hb
  have h1:z-b≠0:=by
    intro he
    exact hz ((congrArg Complex.im (sub_eq_zero.1 he)).trans hbr)
  have h2:z+b≠0:=by
    intro he
    have e:=congrArg Complex.im he
    simp [hbr] at e
    exact hz e
  rw [show z^2-b^2=(z-b)*(z+b) by ring]
  exact mul_ne_zero h1 h2

lemma poleKernel_multiply {d:ℕ}{q:ℂ}(h : ∀ b∈(modelDen d).roots,q-b^2≠0) :
    q*poleKernel d q=poleMass d+poleMoment d q := by
  unfold poleKernel poleMass poleMoment
  rw [←Multiset.sum_map_mul_left,←Multiset.sum_map_add]
  congr 1
  apply Multiset.map_congr rfl
  intro b hb
  field_simp [h b hb]
  ring

lemma rootHalfPlaneModel_square {d:ℕ}(hd:0<d){z:ℂ}(hz:z.im≠0) :
    rootHalfPlaneModel d z ^ 2=z^2-2*poleMass d+squareRemainder d (z^2) := by
  have hk := poleKernel_multiply (d:=d) (q:=z^2) (fun b hb=>square_ne_pole hd hz hb)
  rw [rootHalfPlaneModel_symmetric hd hz]
  change (z*(1-poleKernel d (z^2)))^2=_
  unfold squareRemainder
  calc
    _ = z^2-2*(z^2*poleKernel d (z^2))+poleKernel d (z^2)*(z^2*poleKernel d (z^2)) := by ring
    _ = _ := by rw [hk];ring

private lemma denominator_bound {q b:ℂ} {B:ℝ} (hB:0≤B)(hb:‖b‖≤B)(hq:2*B+1≤‖q‖) :
    ‖q‖/2≤‖q-b‖ := by
  have h:=norm_sub_norm_le q b
  linarith

lemma rational_kernel_point_bound {q b a:ℂ}{A B:ℝ}(hB:0≤B)(ha:‖a‖≤A)(hb:‖b‖≤B)
    (hq:2*B+1≤‖q‖) : ‖a/(q-b)‖≤2*A/‖q‖ := by
  have hq0:0<‖q‖:=by linarith
  have hden:=denominator_bound hB hb hq
  rw [norm_div]
  calc
    _ ≤ A/(‖q‖/2) := div_le_div₀ ((norm_nonneg _).trans ha) ha (by positivity) hden
    _ = _ := by ring

lemma rational_kernel_difference_bound {q p b a:ℂ}{A B:ℝ}(hB:0≤B)(ha:‖a‖≤A)(hb:‖b‖≤B)
    (hq:2*B+1≤‖q‖)(hp:2*B+1≤‖p‖) :
    ‖a/(q-b)-a/(p-b)‖≤4*A*‖q-p‖/(‖q‖*‖p‖) := by
  have hq0:0<‖q‖:=by linarith
  have hp0:0<‖p‖:=by linarith
  have hq' := denominator_bound hB hb hq
  have hp' := denominator_bound hB hb hp
  have hqne:q-b≠0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity:0<‖q‖/2) hq')
  have hpne:p-b≠0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity:0<‖p‖/2) hp')
  have he : a/(q-b)-a/(p-b)=a*(p-q)/((q-b)*(p-b)) := by field_simp [hqne,hpne];ring
  rw [he,norm_div,norm_mul,norm_mul,norm_sub_rev]
  calc
    _ ≤ (A*‖q-p‖)/((‖q‖/2)*(‖p‖/2)) :=
      div_le_div₀ (mul_nonneg ((norm_nonneg _).trans ha) (norm_nonneg _)) (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
        (by positivity) (mul_le_mul hq' hp' (by positivity) (norm_nonneg _))
    _ = _ := by ring

end GeneralMultibrot.SatelliteTwoCoords
