/- Transfer of the genuine critical disk orbit to the selected prime-end
half-plane coordinate. -/
module
public import GeneralMultibrot.SatelliteParabolicAffineCoordinate
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.ActualBasinBlaschke
namespace GeneralMultibrot.SatelliteParabolicDiskModel
set_option maxHeartbeats 1200000

lemma unit_conj_mul {u:ℂ}(hu:‖u‖=1):conj u*u=1:=by
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  simp

lemma rotate_mob {u:ℂ}(hu:‖u‖=1)(a z:ℂ):
    m (conj u*a) (conj u*z)=conj u*m a z:=by
  have hu':conj u*u=1:=unit_conj_mul hu
  have hden:1-conj (conj u*a)*(conj u*z)=1-conj a*z:=by
    simp only [map_mul,conj_conj]
    rw [show u*conj a*(conj u*z)=(conj u*u)*(conj a*z) by ring,hu',one_mul]
  unfold m
  rw [hden,←mul_sub,mul_div_assoc]

lemma rotated_blaschke {d:ℕ}{u v η z:ℂ}(hu:‖u‖=1):
    conj u*m (-v) (η*(u*z)^d)=m (-(conj u*v)) ((conj u*η*u^d)*z^d) := by
  rw [←rotate_mob hu]
  rw [mul_neg,mul_pow]
  congr 1
  ring

lemma hp_pseudodistance {a b:ℂ}(ha:a∈Hp)(hb:b∈Hp):
    ‖m (chi a) (chi b)‖=‖b-a‖/‖b-conj a‖:=by
  have haD:=add_I_ne ha
  have hbD:=add_I_ne hb
  have haC:conj a-I≠0:=by
    intro he
    apply haD
    have hh:=congrArg (starRingEnd ℂ) he
    simpa using hh
  have hbc:b-conj a≠0:=by
    intro he
    have hi:=congrArg im he
    simp at hi
    have hai:0<a.im:=ha
    have hbi:0<b.im:=hb
    linarith
  have hmD:1-conj (chi a)*chi b≠0:=by
    intro he
    have he':conj (chi a)*chi b=1:=by linear_combination -he
    have ht:=congrArg norm he'
    rw [norm_mul,norm_conj,norm_one] at ht
    have h1:=mem_ball_zero_iff.1 (chi_mem ha)
    have h2:=mem_ball_zero_iff.1 (chi_mem hb)
    nlinarith [mul_le_of_le_one_right (norm_nonneg (chi a)) h2.le]
  have hEq:m (chi a) (chi b)= -((b-a)/(b-conj a))*((conj a-I)/(a+I)):=by
    unfold m
    rw [div_eq_iff hmD]
    unfold chi
    simp only [map_div₀,map_sub,map_add,conj_I,sub_neg_eq_add,←sub_eq_add_neg]
    field_simp [haD,hbD,haC,hbc]
    ring
  rw [hEq,norm_mul,norm_neg,norm_div,norm_div]
  have hc:‖conj a-I‖=‖a+I‖:=by
    rw [←norm_conj (a+I)]
    simp [sub_eq_add_neg]
  rw [hc,div_self (norm_pos_iff.2 haD).ne',mul_one]

theorem cay_orbit_inf {w:ℕ→ℂ}(hW:∀ j,w j∈ball (0:ℂ) 1)
    (hlim:Tendsto w atTop (𝓝 1)):
    Tendsto (fun j=>‖cay (w j)‖) atTop atTop := by
  have hN:Tendsto (fun j=>‖I*(1+w j)‖) atTop (𝓝 2):=by
    have hh:=(((tendsto_const_nhds (x:=(1:ℂ))).add hlim).const_mul I).norm
    have he:‖I*(1+1:ℂ)‖=2:=by norm_num [norm_mul]
    rwa [he] at hh
  have hD:Tendsto (fun j=>‖1-w j‖) atTop (𝓝 0):=by
    simpa using ((tendsto_const_nhds (x:=(1:ℂ))).sub hlim).norm
  refine tendsto_atTop.2 fun M=>?_
  let Q:=max M 1
  have hQ:0<Q:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq:0<1/Q:=by positivity
  filter_upwards [hN.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)<2)),
    hD.eventually (Iio_mem_nhds hq)] with j hNj hDj
  have hd:0<‖1-w j‖:=norm_pos_iff.2 (one_sub_ne (hW j))
  rw [cay,norm_div]
  apply (le_max_left M 1).trans
  change Q≤_
  rw [le_div_iff₀ hd]
  have hh:Q*‖1-w j‖<1:=by
    have := (lt_div_iff₀ hQ).1 hDj
    nlinarith
  linarith

/-- Rotate the true limiting unit prime end to 1, then the physical orbit
satisfies a positive affine generalized rational model, diverges to infinity,
and has vanishing half-plane pseudohyperbolic distance. -/
theorem normalized_actual_orbit {d:ℕ}(hd:2≤d){v η u:ℂ}
    (hv:‖v‖<1)(hη:‖η‖=1)(hu:‖u‖=1)(hFix:m (-v) (η*u^d)=u)
    (w:ℕ→ℂ)(hw:∀ j,‖w j‖<1)(hF:∀ j,w (j+1)=m (-v) (η*w j^d))
    (hlim:Tendsto w atTop (𝓝 u))(hρ:Tendsto (fun j=>‖m (w j) (w (j+1))‖) atTop (𝓝 0)) :
    ∃ a β:ℝ, 0<a ∧
      (∀ z∈Hp,cay (conj u*m (-v) (η*(u*chi z)^d))=
        (a:ℂ)*rootHalfPlaneModel d z+(β:ℂ)) ∧
      (let q:=fun j=>cay (conj u*w j)
       (∀ j,q j∈Hp) ∧
       (∀ j,q (j+1)=(a:ℂ)*rootHalfPlaneModel d (q j)+(β:ℂ)) ∧
       Tendsto (fun j=>‖q j‖) atTop atTop ∧
       Tendsto (fun j=>‖q (j+1)-q j‖/‖q (j+1)-conj (q j)‖) atTop (𝓝 0)) := by
  let v':=conj u*v
  let η':=conj u*η*u^d
  let r:=fun j=>conj u*w j
  let q:=fun j=>cay (r j)
  have hu':conj u*u=1:=unit_conj_mul hu
  have hu'' :u*conj u=1:=by rw [mul_comm,hu']
  have hv':‖v'‖<1:=by simp [v',norm_mul,norm_conj,hu,hv]
  have hη':‖η'‖=1:=by simp [η',norm_mul,norm_conj,hu,hη]
  have hFix':m (-v') η'=1:=by
    have he:=rotated_blaschke (d:=d) (v:=v) (η:=η) (z:=1) hu
    rw [mul_one] at he
    simpa [hFix,hu',v',η'] using he.symm
  obtain ⟨a,β,ha,hAff⟩:=normalized_blaschke_affine (by omega : 0<d) hv' hη' hFix'
  have hGlobal:∀ z∈Hp,cay (conj u*m (-v) (η*(u*chi z)^d))=
      (a:ℂ)*rootHalfPlaneModel d z+(β:ℂ):=by
    intro z hz
    rw [rotated_blaschke hu]
    exact hAff z hz
  have hr:∀ j,r j∈ball (0:ℂ) 1:=by
    intro j
    rw [mem_ball_zero_iff]
    simpa [r,norm_mul,norm_conj,hu] using hw j
  have hq:∀ j,q j∈Hp:=fun j=>cay_mem (hr j)
  have hqχ:∀ j,chi (q j)=r j:=fun j=>chi_cay (hr j)
  refine ⟨a,β,ha,hGlobal,hq,?_,?_,?_⟩
  · intro j
    rw [←hGlobal _ (hq j),hqχ]
    dsimp [q,r]
    rw [hF]
    congr 3
    rw [←mul_assoc,hu'',one_mul]
  · apply cay_orbit_inf hr
    simpa [r,hu'] using hlim.const_mul (conj u)
  · refine hρ.congr fun j=>?_
    change ‖m (w j) (w (j+1))‖=_
    rw [←hp_pseudodistance (hq j) (hq (j+1)),hqχ,hqχ]
    rw [show r j=conj u*w j from rfl,show r (j+1)=conj u*w (j+1) from rfl,rotate_mob hu,norm_mul,norm_conj,hu,one_mul]
end GeneralMultibrot.SatelliteParabolicDiskModel
