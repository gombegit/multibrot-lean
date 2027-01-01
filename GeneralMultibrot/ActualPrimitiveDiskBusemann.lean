/- Exact disk Busemann coordinates for the boundary-only copy
diameter argument. They are 1-Lipschitz for the genuine
hyperbolic metric, and a suitable direction realizes the
distance of any two points. No boundary local connectivity
is involved. -/
module
public import GeneralMultibrot.UnboundedDiskMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedDiskMetric.Pick
namespace GeneralMultibrot.ActualPrimitiveDiskBusemann
set_option maxHeartbeats 3000000

def poiss (ζ z:ℂ):ℝ:=(1-‖z‖^2)/‖z-ζ‖^2
def buse (ζ z:ℂ):ℝ:=Real.log (poiss ζ z)

theorem actual_disk_poiss_pos {ζ z:ℂ}(hζ:‖ζ‖=1)(hz:‖z‖<1):
    0<poiss ζ z:=by
  have hne:z-ζ≠0:=by
    intro he
    have he':z=ζ:=sub_eq_zero.1 he
    rw[he',hζ] at hz
    exact lt_irrefl _ hz
  exact div_pos (pos hz) (pow_pos (norm_pos_iff.2 hne) _)

private theorem den_closed_ne {a z:ℂ}(ha:‖a‖<1)(hz:‖z‖≤1):
    1-conj a*z≠0:=by
  intro he
  have he':conj a*z=1:=by linear_combination -he
  have h:=congrArg norm he'
  rw[norm_mul,RCLike.norm_conj,norm_one] at h
  have hlt:‖a‖*‖z‖<1:=((mul_le_of_le_one_right (norm_nonneg a) hz).trans_lt ha)
  exact hlt.ne h

private theorem φ_boundary_norm {a ζ:ℂ}(ha:‖a‖<1)(hζ:‖ζ‖=1):
    ‖φ a ζ‖=1:=by
  have he:=sq_one_sub a ζ
  rw[hζ,one_pow,sub_self,zero_mul,add_zero] at he
  have hnorm:‖1-conj a*ζ‖=‖ζ-a‖:=by
    exact le_antisymm (le_of_sq_le_sq he.le (norm_nonneg _))
      (le_of_sq_le_sq he.ge (norm_nonneg _))
  rw[φ,norm_div]
  exact (div_eq_iff (norm_pos_iff.2 (den_closed_ne ha hζ.le)).ne').2
    (by rw[one_mul,hnorm])

private theorem φ_closed_inverse {a ζ:ℂ}(ha:‖a‖<1)(hζ:‖ζ‖=1):
    φ (-a) (φ a ζ)=ζ:=by
  have h:=den_closed_ne ha hζ.le
  have h1:(1:ℂ)-conj a*a≠0:=den_ne ha ha
  have h2:(1:ℂ)-conj (-a)*φ a ζ=(1-conj a*a)/(1-conj a*ζ):=by
    rw[φ,map_neg];field_simp[h];ring
  rw[show φ (-a) (φ a ζ)=(φ a ζ- -a)/(1-conj (-a)*φ a ζ) from rfl,h2]
  have h3:φ a ζ- -a=ζ*(1-conj a*a)/(1-conj a*ζ):=by
    rw[φ,sub_neg_eq_add,div_add' _ _ _ h];congr 1;ring
  rw[h3,div_div_div_cancel_right₀ h,mul_div_cancel_right₀ _ h1]

/-- Poisson kernel covariance under the true disk automorphism.
The boundary point ζ is transformed by the SAME automorphism;
no unrelated boundary labels appear. -/
theorem actual_poiss_moebius_ratio {a z ζ:ℂ}(ha:‖a‖<1)(hz:‖z‖<1)(hζ:‖ζ‖=1):
    poiss (φ a ζ) (φ a z)=poiss ζ z/poiss ζ a:=by
  have hdz:=den_ne ha hz
  have hdζ:=den_closed_ne ha hζ.le
  have hda:=den_ne ha ha
  have hDiff:φ a z-φ a ζ=(z-ζ)*(1-conj a*a)/((1-conj a*z)*(1-conj a*ζ)):=by
    simp only [φ]
    rw [div_sub_div (z-a) (ζ-a) hdz hdζ]
    congr 1
    ring
  have hreal:(1:ℂ)-conj a*a=((1-‖a‖^2:ℝ):ℂ):=by
    apply Complex.ext
    · simp only[Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.conj_re,Complex.conj_im,
        Complex.ofReal_re,Complex.sq_norm,Complex.normSq_apply]
      ring
    · simp only[Complex.sub_im,Complex.one_im,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_im]
      ring
  have hAbs:‖1-conj a*a‖=1-‖a‖^2:=by
    rw[hreal,Complex.norm_real,Real.norm_of_nonneg (pos ha).le]
  have hDen:‖1-conj a*ζ‖^2=‖a-ζ‖^2:=by
    have he:=sq_one_sub a ζ
    rw[hζ,one_pow,sub_self,zero_mul,add_zero,norm_sub_rev ζ a] at he
    exact he
  have hne1:‖z-ζ‖≠0:=by
    intro he
    have he':z=ζ:=sub_eq_zero.1 (norm_eq_zero.1 he)
    rw[he',hζ] at hz
    exact lt_irrefl _ hz
  have hne2:‖a-ζ‖≠0:=by
    intro he
    have he':a=ζ:=sub_eq_zero.1 (norm_eq_zero.1 he)
    rw[he',hζ] at ha
    exact lt_irrefl _ ha
  dsimp[poiss]
  simp only[φ_sq ha hz,hDiff,norm_div,norm_mul,hAbs,div_pow,mul_pow,hDen]
  field_simp[ne_of_gt (pos ha),norm_ne_zero_iff.2 hdz,hne1,hne2]
  <;> ring

/-- Exact elementary bounds on the Poisson kernel by E and its inverse. -/
theorem actual_poiss_between_exp_distance {ζ z:ℂ}(hζ:‖ζ‖=1)(hz:‖z‖<1):
    (E z)⁻¹≤poiss ζ z∧poiss ζ z≤E z:=by
  let r:=‖z‖
  have hr0:0≤r:=norm_nonneg _
  have hr1:r<1:=hz
  have hLo:1-r≤‖z-ζ‖:=by
    have he:=norm_sub_norm_le ζ z
    rw[hζ,norm_sub_rev] at he
    exact he
  have hHi:‖z-ζ‖≤1+r:=by
    have he:=norm_sub_le z ζ
    rw[hζ] at he
    linarith
  have hLo2:(1-r)^2≤‖z-ζ‖^2:=pow_le_pow_left₀ (by linarith) hLo _
  have hHi2:‖z-ζ‖^2≤(1+r)^2:=pow_le_pow_left₀ (norm_nonneg _) hHi _
  have hden:0<‖z-ζ‖^2:=(pow_pos (show 0<‖z-ζ‖ by linarith) 2)
  change ((1+r)/(1-r))⁻¹≤(1-r^2)/‖z-ζ‖^2∧(1-r^2)/‖z-ζ‖^2≤(1+r)/(1-r)
  rw[inv_div]
  constructor
  · apply (div_le_div_iff₀ (by linarith) hden).2
    have he:=mul_le_mul_of_nonneg_left hHi2 (show 0≤1-r by linarith)
    nlinarith[he]
  · apply (div_le_div_iff₀ hden (by linarith)).2
    have he:=mul_le_mul_of_nonneg_left hLo2 (show 0≤1+r by linarith)
    nlinarith[he]

/-- 1-Lipschitz Busemann coordinate for the true hyperbolic distance. -/
theorem actual_buse_is_lipschitz {ζ a z:ℂ}(hζ:‖ζ‖=1)(ha:‖a‖<1)(hz:‖z‖<1):
    |buse ζ z-buse ζ a|≤dd a z:=by
  have hu:=φ_lt ha hz
  have hη:=φ_boundary_norm ha hζ
  have hP:=actual_poiss_between_exp_distance hη hu
  have hp:=actual_disk_poiss_pos hη hu
  have hE:=E_pos hu
  have hDiff:buse ζ z-buse ζ a=Real.log (poiss (φ a ζ) (φ a z)):=by
    dsimp[buse]
    rw[actual_poiss_moebius_ratio ha hz hζ,
      Real.log_div (actual_disk_poiss_pos hζ hz).ne' (actual_disk_poiss_pos hζ ha).ne']
  have hDd:dd a z=Real.log (E (φ a z)):=by
    rw[dd,E,pd_eq_φ]
  rw[hDiff,hDd,abs_le]
  constructor
  · rw[←Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr hE) hP.1
  · exact Real.log_le_log hp hP.2

/-- For any two interior points one direction realizes exactly the
hyperbolic distance. The inverse disk automorphism maps the chosen
unit direction to a genuine unit boundary direction. -/
theorem actual_buse_realizes_distance {a z:ℂ}(ha:‖a‖<1)(hz:‖z‖<1):
    ∃ζ:ℂ,‖ζ‖=1∧buse ζ z-buse ζ a=dd a z:=by
  by_cases he:z=a
  · subst z
    exact ⟨1,by simp,by simp[dd_self]⟩
  let u:=φ a z
  have hu:‖u‖<1:=φ_lt ha hz
  have hU0:u≠0:=by
    dsimp[u,φ];exact div_ne_zero (sub_ne_zero.2 he) (den_ne ha hz)
  let η:ℂ:=u/(‖u‖:ℂ)
  have hη:‖η‖=1:=by
    rw[show ‖η‖=‖u‖/‖u‖ by simp[η,norm_div,abs_of_nonneg (norm_nonneg u)],div_self (norm_ne_zero_iff.2 hU0)]
  let ζ:=φ (-a) η
  have hna:‖-a‖<1:=by simpa using ha
  have hζ:‖ζ‖=1:=φ_boundary_norm hna hη
  have hInv:φ a ζ=η:=by
    have h:=φ_closed_inverse hna hη
    simpa[ζ] using h
  have hEq:u=(‖u‖:ℂ)*η:=by
    dsimp[η]
    field_simp[norm_ne_zero_iff.2 hU0]
  have hDist:‖u-η‖=1-‖u‖:=by
    rw[show u-η=((‖u‖:ℂ)-1)*η by linear_combination hEq,norm_mul,hη,mul_one]
    rw[←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonpos (by linarith)]
    ring
  have hP:poiss η u=E u:=by
    rw[poiss,E,hDist]
    field_simp[ne_of_gt (show 0<1-‖u‖ by linarith)] <;> ring
  have hB:buse ζ z-buse ζ a=Real.log (poiss (φ a ζ) u):=by
    dsimp[buse,u]
    rw[actual_poiss_moebius_ratio ha hz hζ,
      Real.log_div (actual_disk_poiss_pos hζ hz).ne' (actual_disk_poiss_pos hζ ha).ne']
  refine ⟨ζ,hζ,?_⟩
  rw[hB,hInv,hP]
  change Real.log (E (φ a z))=dd a z
  rw[E,pd_eq_φ,dd]
end GeneralMultibrot.ActualPrimitiveDiskBusemann
