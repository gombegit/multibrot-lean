/- Actual algebraic degree-d root-map dynamics in the upper half-plane:
real poles, monotonic imaginary parts, axis growth and Schwarz-Pick.
Physical basin conjugacy is a separate geometric theorem. -/
module
public import GeneralMultibrot.SatelliteRootModelFraction
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Polynomial
open scoped Real UpperHalfPlane
namespace GeneralMultibrot.SatelliteTwoCoords

private lemma sum_im_map (s:Multiset ℂ) (F:ℂ→ℂ) :
    ((s.map F).sum).im=(s.map (fun b=>(F b).im)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => simp [Multiset.map_cons,Multiset.sum_cons,Complex.add_im,ih]

private lemma sum_ofReal_map (s:Multiset ℂ) (F:ℂ→ℝ) :
    (s.map (fun b=>(F b:ℂ))).sum=(((s.map F).sum:ℝ):ℂ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => simp [Multiset.map_cons,Multiset.sum_cons,ih]

private lemma sum_nonpos_m (s:Multiset ℝ)(h:∀x∈s,x≤0) : s.sum≤0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.sum_cons]
    exact add_nonpos (h b (Multiset.mem_cons_self _ _)) (ih fun x hx=>h x (Multiset.mem_cons_of_mem hx))

private lemma root_real_coe {d:ℕ}(hd:0<d){b:ℂ}(hb:b∈(modelDen d).roots) :
    b=(b.re:ℂ) := by
  apply Complex.ext <;> simp [modelDen_roots_real hd hb]

lemma rootHalfPlaneModel_im_ge {d:ℕ}(hd:0<d){z:ℂ}(hz:z∈Hp) :
    z.im≤(rootHalfPlaneModel d z).im := by
  have hzi : 0<z.im := hz
  rw [rootHalfPlaneModel_partial hd (ne_of_gt hzi),Complex.sub_im,Complex.sub_im]
  have hsum : ((modelDen d).roots.sum).im=0 := by
    have hh := sum_im_map (modelDen d).roots id
    simp only [Multiset.map_id',id_eq] at hh
    rw [hh]
    have hm : ((modelDen d).roots.map Complex.im)=((modelDen d).roots.map (fun _=>0)) := by
      apply Multiset.map_congr rfl
      exact fun b hb=>modelDen_roots_real hd hb
    rw [hm,Multiset.map_const',Multiset.sum_replicate,nsmul_zero]
  have hterm : (((modelDen d).roots.map fun b=>(b^2+1)/(z-b)).sum).im≤0 := by
    rw [sum_im_map]
    apply sum_nonpos_m
    intro x hx
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.1 hx
    rw [root_real_coe hd hb]
    have hbz:z-(b.re:ℂ)≠0:=by
      intro he
      have eq:=congrArg Complex.im he
      simp at eq
      exact hzi.ne' eq
    -- the numerator of this real numerator division is negative
    have hnum : ((b.re:ℂ)^2+1)=((b.re^2+1:ℝ):ℂ) := by push_cast;ring
    rw [hnum]
    simp only [Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,Complex.sub_im,sub_zero,zero_mul,zero_sub]
    rw [zero_div,zero_sub]
    exact neg_nonpos.2 (div_nonneg (mul_nonneg (by positivity : 0≤b.re^2+1) hzi.le) (Complex.normSq_nonneg _))
  linarith

lemma rootHalfPlaneModel_maps {d:ℕ}(hd:0<d) : MapsTo (rootHalfPlaneModel d) Hp Hp := by
  intro z hz
  exact (show 0<z.im from hz).trans_le (rootHalfPlaneModel_im_ge hd hz)

lemma rootHalfPlaneModel_diff {d:ℕ}(hd:0<d) : DifferentiableOn ℂ (rootHalfPlaneModel d) Hp := by
  intro z hz
  have hne : (z+I)^d-(z-I)^d≠0 := by
    rw [←modelDen_eval]
    exact modelDen_ne_on_Hp hd hz
  unfold rootHalfPlaneModel
  fun_prop (disch := assumption)

noncomputable def axisSum (d:ℕ)(y:ℝ) : ℝ :=
  ((modelDen d).roots.map fun b=>(b.re^2+1)/(y^2+b.re^2)).sum
noncomputable def axisStep (d:ℕ)(y:ℝ) : ℝ := y*(1+axisSum d y)

lemma axisSum_nonneg (d:ℕ)(y:ℝ) : 0≤axisSum d y := by
  unfold axisSum
  apply Multiset.sum_nonneg
  intro t ht
  obtain ⟨b,hb,rfl⟩:=Multiset.mem_map.1 ht
  positivity

lemma rootHalfPlaneModel_axis {d:ℕ}(hd:0<d){y:ℝ}(hy:0<y) :
    rootHalfPlaneModel d ((y:ℂ)*I)=(axisStep d y:ℂ)*I := by
  have hzi:((y:ℂ)*I).im≠0:=by simpa using hy.ne'
  rw [rootHalfPlaneModel_symmetric hd hzi]
  have he : ((modelDen d).roots.map
      fun b=>(b^2+1)/(((y:ℂ)*I)^2-b^2)).sum= -(axisSum d y:ℂ) := by
    have hm : (modelDen d).roots.map
        (fun b=>(b^2+1)/(((y:ℂ)*I)^2-b^2)) =
        (modelDen d).roots.map (fun b=>((-( (b.re^2+1)/(y^2+b.re^2)):ℝ):ℂ)) := by
      apply Multiset.map_congr rfl
      intro b hb
      rw [root_real_coe hd hb]
      have hdy : y^2+b.re^2≠0 := by positivity
      have hI : ((y:ℂ)*I)^2=-(y:ℂ)^2 := by rw [mul_pow,I_sq];ring
      rw [hI]
      simp only [Complex.ofReal_re]
      have e : -(y:ℂ)^2-(b.re:ℂ)^2= -((y^2+b.re^2:ℝ):ℂ) := by push_cast;ring
      rw [e,div_neg]
      push_cast
      ring
    rw [hm,sum_ofReal_map]
    simp [axisSum,Multiset.sum_map_neg]
  rw [he,axisStep]
  push_cast
  ring

private lemma card_le_sum_of_one_le (s:Multiset ℂ)(F:ℂ→ℝ)
    (h:∀ b∈s,1≤F b) : (s.card:ℝ)≤(s.map F).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih =>
    have hb:=h b (Multiset.mem_cons_self _ _)
    have hs:=ih (fun a ha=>h a (Multiset.mem_cons_of_mem ha))
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons,Nat.cast_add,Nat.cast_one]
    linarith

lemma axisSum_mul_sq_ge {d:ℕ}(hd:0<d){y:ℝ}(hy:1≤y) :
    ((d-1:ℕ):ℝ)≤y^2*axisSum d y := by
  rw [axisSum,←Multiset.sum_map_mul_left]
  rw [←modelDen_roots_card hd]
  apply card_le_sum_of_one_le
  intro b hb
  have hden : 0<y^2+b.re^2:=by positivity
  rw [←mul_div_assoc,le_div_iff₀ hden,one_mul]
  have hh:=mul_nonneg (show 0≤y^2-1 by nlinarith) (sq_nonneg b.re)
  nlinarith

lemma axisStep_squares {d:ℕ}(hd:2≤d){y:ℝ}(hy:1≤y) :
    y≤axisStep d y ∧ y^2+2≤(axisStep d y)^2 := by
  have hS:=axisSum_nonneg d y
  have hA:=axisSum_mul_sq_ge (by omega : 0<d) hy
  have hd1 : (1:ℝ)≤(d-1:ℕ) := by exact_mod_cast (show 1≤d-1 by omega)
  unfold axisStep
  constructor
  · nlinarith [mul_nonneg (show 0≤y by linarith) hS]
  · have hh:=mul_nonneg (sq_nonneg y) (sq_nonneg (axisSum d y))
    nlinarith

end GeneralMultibrot.SatelliteTwoCoords
