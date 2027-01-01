/- A single true physical disk step lifts to a disk-cover point
whose distance from the ideal boundary decreases at most by a
universal factor. No path length or boundary extension assumed. -/
module
public import GeneralMultibrot.ActualPhysicalFiniteNet
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.CanonicalHyperbolic
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_universal_one_disk_step {V:Set ℂ}{P:ℂ→ℂ}(hP:Univ V P)
    {s t:ℂ}{ρ:ℝ}(hρ:0<ρ)(hBall:ball s ρ⊆V)
    (hStep:dist t s≤ρ/2)
    {u:ℂ}(hu:u∈ball (0:ℂ) 1)(huP:P u=s):
    ∃v∈ball (0:ℂ) 1,P v=t∧(1-‖u‖^2)/3≤1-‖v‖^2:=by
  let D:=ball (0:ℂ) 1
  let f:ℂ→ℂ:=fun z=>s+(ρ:ℂ)*z
  have hf:DifferentiableOn ℂ f D:=by dsimp[f];fun_prop
  have hm:MapsTo f D V:=by
    intro z hz
    apply hBall
    rw [mem_ball,dist_eq_norm,show f z-s=(ρ:ℂ)*z by dsimp[f];ring,
      norm_mul,norm_real,Real.norm_of_nonneg hρ.le]
    exact (mul_lt_iff_lt_one_right hρ).2 (mem_ball_zero_iff.1 hz)
  have hf0:f 0=s:=by simp[f]
  obtain ⟨G,hG,hGm,hGP,hG0⟩:=hP.lift f hf hm 0 h00 u hu (huP.trans hf0.symm)
  let ξ:ℂ:=(t-s)/(ρ:ℂ)
  have hξ:‖ξ‖≤1/2:=by
    dsimp[ξ]
    rw [norm_div,norm_real,Real.norm_of_nonneg hρ.le,←dist_eq_norm]
    exact (div_le_iff₀ hρ).2 (by linarith)
  have hξD:ξ∈D:=mem_ball_zero_iff.2 (hξ.trans_lt (by norm_num))
  let v:=G ξ
  have hv:v∈D:=hGm hξD
  have hvP:P v=t:=by
    rw [hGP ξ hξD]
    dsimp[f,ξ]
    field_simp [ofReal_ne_zero.2 hρ.ne']
    ring
  let A:ℂ→ℂ:=fun w=>mob (-u) (G w)
  have huN:=mem_ball_zero_iff.1 hu
  have huNeg:‖-u‖<1:=by simpa using huN
  have hA:DifferentiableOn ℂ A D:=(differentiableOn_mob huNeg).comp hG hGm
  have hAm:MapsTo A D D:=(mapsTo_mob huNeg).comp hGm
  have hA0:A 0=0:=by
    dsimp[A];rw [hG0];simp [mob]
  have hAN:‖A ξ‖≤‖ξ‖:=Complex.norm_le_norm_of_mapsTo_ball hA
    (hAm.mono_right ball_subset_closedBall) hA0 (mem_ball_zero_iff.1 hξD)
  let a:=A ξ
  have ha:‖a‖≤1/2:=hAN.trans hξ
  have haD:‖a‖<1:=ha.trans_lt (by norm_num)
  have hMob:mob u a=v:=mob_neg_mob huN (mem_ball_zero_iff.1 hv)
  have hDen:‖1+conj u*a‖≤3/2:=by
    calc
      _≤‖(1:ℂ)‖+‖conj u*a‖:=norm_add_le _ _
      _=1+‖u‖*‖a‖:=by simp [norm_mul]
      _≤3/2:=by nlinarith[norm_nonneg u,norm_nonneg a,huN.le,ha]
  have hDen0:0<‖1+conj u*a‖:=norm_pos_iff.2 (mob_den huN haD)
  have hId:=mob_id u a
  have hEq:(1-‖v‖^2)*‖1+conj u*a‖^2=(1-‖u‖^2)*(1-‖a‖^2):=by
    rw [←hMob,mob,norm_div,div_pow]
    calc
      _=‖1+conj u*a‖^2-‖a+u‖^2:=by rw [sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero 2 hDen0.ne')]
      _=_:=hId
  have hvN:‖v‖<1:=mem_ball_zero_iff.1 hv
  have H:(1-‖u‖^2)*(3/4)≤(1-‖v‖^2)*(9/4):=by
    calc
      _≤(1-‖u‖^2)*(1-‖a‖^2):=mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg a]) (by nlinarith[norm_nonneg u])
      _=_:=hEq.symm
      _≤_:=mul_le_mul_of_nonneg_left (by nlinarith[norm_nonneg (1+conj u*a)]) (by nlinarith[norm_nonneg v])
  exact ⟨v,hv,hvP,by linarith⟩

end GeneralMultibrot.ActualCircleEnergySeparation
