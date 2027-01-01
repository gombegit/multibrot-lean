/- Asymptotics of the actual algebraic degree-d return model at infinity.
The constants depend only on the fixed degree. -/
module
public import GeneralMultibrot.SatelliteRootModelDynamics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Polynomial Function
open scoped Real ComplexConjugate
namespace GeneralMultibrot.SatelliteTwoCoords
set_option maxHeartbeats 1000000

private lemma sum_im_roots (s:Multiset ℂ)(f:ℂ→ℂ) :
    ((s.map f).sum).im=(s.map (fun b=>(f b).im)).sum := by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons b s ih=>simp [Multiset.map_cons,Multiset.sum_cons,Complex.add_im,ih]

lemma rootHalfPlaneModel_im_formula {d:ℕ}(hd:0<d){z:ℂ}(hz:z∈Hp) :
    (rootHalfPlaneModel d z).im=z.im*(1+
      ((modelDen d).roots.map fun b=>(b.re^2+1)/‖z-b‖^2).sum) := by
  have hi:0<z.im:=hz
  rw [rootHalfPlaneModel_partial hd hi.ne',sub_im,sub_im]
  have hRS:((modelDen d).roots.sum).im=0:=by
    have hh:=sum_im_roots (modelDen d).roots id
    simp only [Multiset.map_id',id_eq] at hh
    rw [hh]
    have he:(modelDen d).roots.map im=(modelDen d).roots.map (fun _=>0):=
      Multiset.map_congr rfl (fun b hb=>modelDen_roots_real hd hb)
    rw [he,Multiset.map_const',Multiset.sum_replicate,nsmul_zero]
  rw [hRS,sub_zero,sum_im_roots]
  have hEq : ((modelDen d).roots.map fun b => ((b^2+1)/(z-b)).im) =
      ((modelDen d).roots.map fun b => -(z.im * ((b.re^2+1)/‖z-b‖^2))) := by
    apply Multiset.map_congr rfl
    intro b hb
    have hbr:=modelDen_roots_real hd hb
    have hb':b=(b.re:ℂ):=by apply Complex.ext <;> simp [hbr]
    rw [hb']
    have hnum:((b.re:ℂ)^2+1)=((b.re^2+1:ℝ):ℂ):=by push_cast;ring
    rw [hnum]
    simp only [Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,Complex.sub_im,sub_zero,zero_mul,zero_sub]
    rw [normSq_eq_norm_sq]
    ring
  rw [hEq,Multiset.sum_map_neg,Multiset.sum_map_mul_left,mul_add,mul_one]
  ring

noncomputable def modelPoleMass (d:ℕ):ℝ :=
    ((modelDen d).roots.map fun b=>b.re^2+1).sum
noncomputable def modelPoleRadius (d:ℕ):ℝ :=
    1+((modelDen d).roots.map norm).sum

lemma modelPoleMass_nonneg (d:ℕ):0≤modelPoleMass d :=
  Multiset.sum_nonneg (by intro x hx;obtain ⟨b,hb,rfl⟩:=Multiset.mem_map.1 hx;positivity)
lemma modelPoleRadius_pos (d:ℕ):0<modelPoleRadius d := by
  have h:0≤((modelDen d).roots.map norm).sum:=Multiset.sum_nonneg (by
    intro x hx;obtain ⟨b,hb,rfl⟩:=Multiset.mem_map.1 hx;exact norm_nonneg _)
  unfold modelPoleRadius;linarith
lemma modelPole_le_radius {d:ℕ}{b:ℂ}(hb:b∈(modelDen d).roots) :
    ‖b‖≤modelPoleRadius d := by
  have hm:‖b‖∈((modelDen d).roots.map norm):=Multiset.mem_map.2 ⟨b,hb,rfl⟩
  have h:=Multiset.single_le_sum (s := ((modelDen d).roots.map norm)) (fun (x:ℝ) hx=>by obtain ⟨a,ha,rfl⟩:=Multiset.mem_map.1 hx;exact norm_nonneg a) ‖b‖ hm
  unfold modelPoleRadius;linarith

lemma rootHalfPlaneModel_far_bounds {d:ℕ}(hd:0<d){z:ℂ}(hz:z∈Hp)
    (hfar:2*modelPoleRadius d≤‖z‖) :
    ‖rootHalfPlaneModel d z-z‖≤2*modelPoleMass d/‖z‖ ∧
    (rootHalfPlaneModel d z).im≤z.im*(1+4*modelPoleMass d/‖z‖^2) := by
  have hzi:0<z.im:=hz
  have hR:=modelPoleRadius_pos d
  have hzn:0<‖z‖:=by linarith
  have hhalf (b:ℂ)(hb:b∈(modelDen d).roots):‖b‖≤‖z‖/2:=by
    linarith [modelPole_le_radius hb]
  have hden (b:ℂ)(hb:b∈(modelDen d).roots):‖z-b‖≥‖z‖/2:=by
    linarith [norm_le_norm_sub_add z b,hhalf b hb]
  have hden2 (b:ℂ)(hb:b∈(modelDen d).roots):‖z^2-b^2‖≥‖z‖^2/2:=by
    have h:=norm_le_norm_sub_add (z^2) (b^2)
    rw [norm_pow,norm_pow] at h
    have hh:=pow_le_pow_left₀ (norm_nonneg b) (hhalf b hb) 2
    nlinarith
  constructor
  · rw [rootHalfPlaneModel_symmetric hd hzi.ne',show z*(1-((modelDen d).roots.map fun b=>(b^2+1)/(z^2-b^2)).sum)-z=
        -(z*((modelDen d).roots.map fun b=>(b^2+1)/(z^2-b^2)).sum) by ring,norm_neg,norm_mul]
    have hsum:‖((modelDen d).roots.map fun b=>(b^2+1)/(z^2-b^2)).sum‖≤
        2*modelPoleMass d/‖z‖^2:=by
      refine (norm_multiset_sum_le _).trans ?_
      rw [Multiset.map_map]
      have he:2*modelPoleMass d/‖z‖^2=
          ((modelDen d).roots.map fun b=>2*(b.re^2+1)/‖z‖^2).sum:=by
        unfold modelPoleMass
        rw [←Multiset.sum_map_mul_left,←Multiset.sum_map_div]
      rw [he]
      apply Multiset.sum_map_le_sum_map
      intro b hb
      simp only [Function.comp_apply,norm_div]
      have hb':b=(b.re:ℂ):=by apply Complex.ext <;> simp [modelDen_roots_real hd hb]
      have hnum:‖b^2+1‖=b.re^2+1:=by rw [hb'];push_cast;rw [←ofReal_one,←ofReal_pow,←ofReal_add,norm_real,Real.norm_of_nonneg (by positivity)];simp
      rw [hnum]
      calc (b.re^2+1)/‖z^2-b^2‖≤(b.re^2+1)/(‖z‖^2/2):=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (hden2 b hb)
        _ = _:=by ring
    refine (mul_le_mul_of_nonneg_left hsum hzn.le).trans_eq ?_
    field_simp [hzn.ne']
  · rw [rootHalfPlaneModel_im_formula hd hz]
    refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) hzi.le
    have he:4*modelPoleMass d/‖z‖^2=
          ((modelDen d).roots.map fun b=>4*(b.re^2+1)/‖z‖^2).sum:=by
      unfold modelPoleMass
      rw [←Multiset.sum_map_mul_left,←Multiset.sum_map_div]
    rw [he]
    apply Multiset.sum_map_le_sum_map
    intro b hb
    have hh: (‖z‖/2)^2≤‖z-b‖^2:=pow_le_pow_left₀ (by positivity) (hden b hb) 2
    calc (b.re^2+1)/‖z-b‖^2≤(b.re^2+1)/(‖z‖/2)^2:=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hh
      _ = _:=by ring
end GeneralMultibrot.SatelliteTwoCoords
