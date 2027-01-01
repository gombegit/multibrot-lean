/- Elementary actual disk ball estimates used for a separating-loop
width bound. A smooth cutoff of squared Euclidean distance avoids
nondifferentiability and yields a true local path-metric estimate
without hyperbolic geodesic existence or isoperimetry. -/
module
public import GeneralMultibrot.ActualDiskPunctureCurvature
public import GeneralMultibrot.TauCeti.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex MeasureTheory
open scoped Real ENNReal InnerProductSpace
namespace GeneralMultibrot.ActualDiskLoopLocalMetric
open GeneralMultibrot.UnboundedCuspTheory (lam lam_nonneg)
open GeneralMultibrot.ActualDiskPunctureCurvature (D lam_disk)
set_option maxHeartbeats 2000000

def radialDefect(z:ℂ):ℝ:=1-‖z‖
def innerBall(z:ℂ):Set ℂ:=ball z (radialDefect z/4)
def outerBall(z:ℂ):Set ℂ:=closedBall z (radialDefect z/2)

theorem defect_pos {z:ℂ}(hz:z∈D):0<radialDefect z:=sub_pos.mpr (mem_ball_zero_iff.1 hz)

theorem outerBall_disk {z:ℂ}(hz:z∈D):outerBall z⊆D:=by
  intro w hw
  have h:=mem_closedBall.mp hw
  rw [dist_eq_norm] at h
  have H:=norm_add_le (w-z) z
  rw [sub_add_cancel] at H
  apply mem_ball_zero_iff.2
  have hr:=defect_pos hz
  dsimp [radialDefect] at h hr
  linarith

theorem outerBall_lam_bounds {z w:ℂ}(hz:z∈D)(hw:w∈outerBall z):
    2/(3*radialDefect z)≤lam D w∧lam D w≤4/radialDefect z:=by
  have hr:=defect_pos hz
  have hwD:=outerBall_disk hz hw
  have hN:=mem_ball_zero_iff.1 hwD
  have hW:=norm_nonneg w
  have hdist:‖w-z‖≤radialDefect z/2:=by simpa [outerBall,mem_closedBall,dist_eq_norm] using hw
  have h1:=norm_add_le (w-z) z
  rw [sub_add_cancel] at h1
  have h2:=norm_add_le (z-w) w
  rw [sub_add_cancel,show ‖z-w‖=‖w-z‖ by rw [←norm_neg,neg_sub]] at h2
  have hrlow:radialDefect z/2≤1-‖w‖:=by dsimp [radialDefect] at *;linarith
  have hrhigh:1-‖w‖≤3*radialDefect z/2:=by dsimp [radialDefect] at *;linarith
  have hden:0<1-‖w‖^2:=by nlinarith
  have hprod:1-‖w‖^2=(1-‖w‖)*(1+‖w‖):=by ring
  have hdenL:radialDefect z/2≤1-‖w‖^2:=by
    calc _≤1-‖w‖:=hrlow
         _=(1-‖w‖)*1:=by ring
         _≤(1-‖w‖)*(1+‖w‖):=mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hN.le)
         _=_:=hprod.symm
  have hdenU:1-‖w‖^2≤3*radialDefect z:=by
    rw [hprod]
    calc
      _≤(1-‖w‖)*2:=mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hN.le)
      _≤_:=by linarith
  rw [lam_disk hwD]
  constructor
  · apply (div_le_div_iff₀ (by positivity:0<3*radialDefect z) hden).2
    linarith
  · apply (div_le_div_iff₀ hden hr).2
    linarith

def discBump(z w:ℂ):ℝ:=Real.smoothTransition (16*‖w-z‖^2/(radialDefect z)^2)
def collarBump(z w:ℂ):ℝ:=Real.smoothTransition ((16*‖w-z‖^2/(radialDefect z)^2-1)/3)

theorem discBump_self(z:ℂ):discBump z z=0:=by simp [discBump,Real.smoothTransition.zero_of_nonpos]

theorem discBump_one {z w:ℂ}(hz:z∈D)(hw:w∉innerBall z):discBump z w=1:=by
  have hr:=defect_pos hz
  have H:radialDefect z/4≤‖w-z‖:=by
    simpa [innerBall,mem_ball,dist_eq_norm,not_lt] using hw
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (sq_pos_of_pos hr)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr H) (show 0≤‖w-z‖+radialDefect z/4 by positivity)]

theorem collarBump_zero {z w:ℂ}(hz:z∈D)(hw:w∈innerBall z):collarBump z w=0:=by
  have hr:=defect_pos hz
  have H:‖w-z‖<radialDefect z/4:=by simpa [innerBall,mem_ball,dist_eq_norm] using hw
  apply Real.smoothTransition.zero_of_nonpos
  have hh:16*‖w-z‖^2/(radialDefect z)^2≤1:=by
    apply (div_le_iff₀ (sq_pos_of_pos hr)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr H.le) (show 0≤‖w-z‖+radialDefect z/4 by positivity)]
  linarith

theorem collarBump_one {z w:ℂ}(hz:z∈D)(hw:w∉outerBall z):collarBump z w=1:=by
  have hr:=defect_pos hz
  have H:radialDefect z/2<‖w-z‖:=by simpa [outerBall,mem_closedBall,dist_eq_norm,not_le] using hw
  apply Real.smoothTransition.one_of_one_le
  have hh:4≤16*‖w-z‖^2/(radialDefect z)^2:=by
    apply (le_div_iff₀ (sq_pos_of_pos hr)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr H.le) (show 0≤‖w-z‖+radialDefect z/2 by positivity)]
  linarith

theorem norm_deriv_of_scaled_radial_bump {γ:ℝ→ℂ}{t:ℝ}{v:ℂ}
    (hγ:HasDerivAt γ v t) {z:ℂ}{A B:ℝ}(hA:0≤A)
    {L:ℝ}(hL:0≤L)(hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    let b:ℝ→ℝ:=fun s=>Real.smoothTransition (A*‖γ s-z‖^2+B)
    HasDerivAt b (deriv b t) t∧‖deriv b t‖≤L*(2*A*‖γ t-z‖*‖v‖):=by
  let u:ℝ→ℝ:=fun s=>A*‖γ s-z‖^2+B
  have hU:HasDerivAt u (A*(2*⟪γ t-z,v⟫_ℝ)) t:=
    (((hγ.sub_const z).norm_sq).const_mul A).add_const B
  have hB:=hU.smoothTransition
  refine ⟨hB.congr_deriv hB.deriv.symm,?_⟩
  rw [hB.deriv,norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg hA,Real.norm_of_nonneg (by norm_num:0≤(2:ℝ))]
  calc
    _≤L*(A*(2*(‖γ t-z‖*‖v‖))):=mul_le_mul (hψ _)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜:=ℝ) _ _) (by norm_num)) hA)
      (by positivity) hL
    _=_:=by ring

/-- Every differentiable physical disk path pays for changes in
the local radial bump in the true hyperbolic metric. -/
theorem discBump_deriv_bound {γ:ℝ→ℂ}{t:ℝ}{v:ℂ}(hγ:HasDerivAt γ v t)
    {z:ℂ}(hz:z∈D)(hw:γ t∈D)
    {L:ℝ}(hL:0≤L)(hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    HasDerivAt (fun s=>discBump z (γ s)) (deriv (fun s=>discBump z (γ s)) t) t∧
    ‖deriv (fun s=>discBump z (γ s)) t‖≤10*L*(lam D (γ t)*‖v‖):=by
  let r:=radialDefect z
  have hr:0<r:=defect_pos hz
  let A:=16/r^2
  have hA:0≤A:=by dsimp [A];positivity
  let b:ℝ→ℝ:=fun s=>Real.smoothTransition (A*‖γ s-z‖^2)
  have he:(fun s=>discBump z (γ s))=b:=by funext s;simp [discBump,b,A,r,div_eq_mul_inv];ring
  rw [he]
  obtain ⟨hd,hB⟩:=norm_deriv_of_scaled_radial_bump hγ (z:=z) (A:=A) (B:=0) hA hL hψ
  simp only [add_zero] at hd hB
  refine ⟨hd,?_⟩
  by_cases hdist:‖γ t-z‖≤r/4
  · have hO:γ t∈outerBall z:=by
      change dist (γ t) z≤radialDefect z/2
      rw [dist_eq_norm]
      exact hdist.trans (by dsimp [r];linarith)
    have hM:2/(3*r)≤lam D (γ t):=(outerBall_lam_bounds hz hO).1
    have hB':L*(2*A*‖γ t-z‖*‖v‖)≤10*L*(lam D (γ t)*‖v‖):=by
      -- The sharper r/4-ball lower bound gives 4/(5r).
      have htri:=norm_add_le (z-γ t) (γ t)
      rw [sub_add_cancel,show ‖z-γ t‖=‖γ t-z‖ by rw [←norm_neg,neg_sub]] at htri
      have hN:=mem_ball_zero_iff.1 hw
      have hl:4/(5*r)≤lam D (γ t):=by
        have hden:0<1-‖γ t‖^2:=by nlinarith [norm_nonneg (γ t)]
        rw [lam_disk hw,div_le_div_iff₀ (by positivity:0<5*r) hden]
        dsimp [r,radialDefect] at *
        nlinarith [sq_nonneg (1-‖γ t‖)]
      have hK:2*A*‖γ t-z‖≤10*lam D (γ t):=by
        have hX:2*A*‖γ t-z‖≤8/r:=by
          dsimp [A]
          calc _≤2*(16/r^2)*(r/4):=mul_le_mul_of_nonneg_left hdist (by positivity)
               _=8/r:=by field_simp [hr.ne'] <;> ring
        refine hX.trans ?_
        have H:=mul_le_mul_of_nonneg_left hl (show 0≤(10:ℝ) by norm_num)
        rwa [show 10*(4/(5*r))=8/r by field_simp [hr.ne'] <;> ring] at H
      calc _≤L*(10*lam D (γ t)*‖v‖):=by gcongr
           _=_:=by ring
    exact hB.trans hB'
  · have hArg:1<A*‖γ t-z‖^2:=by
      have ht:r/4<‖γ t-z‖:=lt_of_not_ge hdist
      dsimp [A]
      have hh:(r^2)<16*‖γ t-z‖^2:=by nlinarith [mul_pos (sub_pos.mpr ht) (show 0<‖γ t-z‖+r/4 by positivity)]
      rw [div_mul_eq_mul_div,lt_div_iff₀ (sq_pos_of_pos hr),one_mul]
      exact hh
    have hU:HasDerivAt (fun s=>A*‖γ s-z‖^2) (A*(2*⟪γ t-z,v⟫_ℝ)) t:=
      ((hγ.sub_const z).norm_sq).const_mul A
    rw [show deriv b t=0 by rw [hU.smoothTransition.deriv,Real.smoothTransition.deriv_of_one_lt hArg,zero_mul],norm_zero]
    positivity [lam_nonneg D (γ t)]

/-- For the outer cutoff, the derivative vanishes off the expanded
physical ball and is controlled by a universal multiple of the
intrinsic hyperbolic length inside it. -/
theorem collarBump_deriv_bound {γ:ℝ→ℂ}{t:ℝ}{v:ℂ}(hγ:HasDerivAt γ v t)
    {z:ℂ}(hz:z∈D)(hw:γ t∈D)
    {L:ℝ}(hL:0≤L)(hψ:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    HasDerivAt (fun s=>collarBump z (γ s)) (deriv (fun s=>collarBump z (γ s)) t) t∧
    ‖deriv (fun s=>collarBump z (γ s)) t‖≤
      (outerBall z).indicator (fun w=>8*L*lam D w) (γ t)*‖v‖:=by
  let r:=radialDefect z
  have hr:0<r:=defect_pos hz
  let A:=16/(3*r^2)
  let B:ℝ:=-(1/3)
  have hA:0≤A:=by dsimp [A];positivity
  let b:ℝ→ℝ:=fun s=>Real.smoothTransition (A*‖γ s-z‖^2+B)
  have he:(fun s=>collarBump z (γ s))=b:=by
    funext s
    unfold collarBump b A B r
    congr 1
    field_simp [ne_of_gt (defect_pos hz)]
    ring
  rw [he]
  obtain ⟨hd,hB⟩:=norm_deriv_of_scaled_radial_bump hγ (z:=z) (A:=A) (B:=B) hA hL hψ
  refine ⟨hd,?_⟩
  by_cases hO:γ t∈outerBall z
  · rw [indicator_of_mem hO]
    have hdist:‖γ t-z‖≤r/2:=by simpa [outerBall,r,mem_closedBall,dist_eq_norm] using hO
    have hM:2/(3*r)≤lam D (γ t):=(outerBall_lam_bounds hz hO).1
    have hK:2*A*‖γ t-z‖≤8*lam D (γ t):=by
      calc _≤2*A*(r/2):=mul_le_mul_of_nonneg_left hdist (by positivity)
           _=16/(3*r):=by dsimp [A];field_simp [hr.ne'] <;> ring
           _≤_:=by
             have H:=mul_le_mul_of_nonneg_left hM (show 0≤(8:ℝ) by norm_num)
             rwa [show 8*(2/(3*r))=16/(3*r) by ring] at H
    exact hB.trans (by calc
      _≤L*(8*lam D (γ t)*‖v‖):=by gcongr
      _=_:=by ring)
  · rw [indicator_of_notMem hO,zero_mul]
    have hdist:r/2<‖γ t-z‖:=by simpa [outerBall,r,mem_closedBall,dist_eq_norm,not_le] using hO
    have hArg:1<A*‖γ t-z‖^2+B:=by
      have hX:4<16*‖γ t-z‖^2/r^2:=by
        apply (lt_div_iff₀ (sq_pos_of_pos hr)).2
        nlinarith [mul_pos (sub_pos.mpr hdist) (show 0<‖γ t-z‖+r/2 by positivity)]
      dsimp [A,B]
      calc 1<(16*‖γ t-z‖^2/r^2-1)/3:=by linarith
           _=_:=by field_simp [hr.ne'] <;> ring
    have hU:HasDerivAt (fun s=>A*‖γ s-z‖^2+B) (A*(2*⟪γ t-z,v⟫_ℝ)) t:=
      (((hγ.sub_const z).norm_sq).const_mul A).add_const B
    rw [show deriv b t=0 by rw [hU.smoothTransition.deriv,Real.smoothTransition.deriv_of_one_lt hArg,zero_mul],norm_zero]

/-- Every physical expanded ball has uniformly bounded intrinsic
hyperbolic area in the true unit disk. -/
theorem outerBall_area {z:ℂ}(hz:z∈D):
    (∫⁻w in outerBall z,ENNReal.ofReal (lam D w^2))≤ENNReal.ofReal (4*Real.pi):=by
  have hr:=defect_pos hz
  have hMeas:MeasurableSet (outerBall z):=isClosed_closedBall.measurableSet
  calc
    _≤∫⁻w in outerBall z,ENNReal.ofReal ((4/radialDefect z)^2):=by
      apply setLIntegral_mono' hMeas
      intro w hw
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (lam_nonneg _ _) (outerBall_lam_bounds hz hw).2 2)
    _=ENNReal.ofReal ((4/radialDefect z)^2)*volume (outerBall z):=by rw [setLIntegral_const]
    _=ENNReal.ofReal (4*Real.pi):=by
      rw [outerBall,Complex.volume_closedBall,←NNReal.coe_real_pi,←ENNReal.ofReal_coe_nnreal,
        ←ENNReal.ofReal_pow (half_pos hr).le,←ENNReal.ofReal_mul (by positivity),
        ←ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hr.ne']
      ring

end GeneralMultibrot.ActualDiskLoopLocalMetric
