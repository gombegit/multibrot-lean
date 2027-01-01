/- SPDX-License-Identifier: Apache-2.0
Exact analytic regularization of the k-fold parent return. In the
critical-scale coordinates the first return is the true scalar model;
the remaining k−1 unit rotations encounter only marks distinct from 1,
where the exact quadratic disk error is analytic. Finite rotation
sums therefore give holomorphic extension at t=1, finite nonpole z. -/
module
public import GeneralMultibrot.SatelliteDiskReturnFarAnalytic
public import GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
public import GeneralMultibrot.SatelliteRootKoenigsAccess

@[expose] public section
open Set Filter Topology Metric Complex Function Finset
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.SatelliteNormalizedHalfPlaneModel
open GeneralMultibrot.SatelliteDiskReturnFarAnalytic GeneralMultibrot.SatelliteRootKoenigsAccess
namespace GeneralMultibrot.SatelliteRotatedReturnRegularization
noncomputable section
set_option maxHeartbeats 2200000
open scoped Classical

def complexWidth (T : ℂ) : ℂ := (1-T)/(1+T)

def complexScale (d : ℕ) (T : ℂ) : ℂ := (1+T)*(∑ j∈range d,T^j)/((d:ℂ)*(1+T^d))

def positiveReg (d : ℕ) (T z : ℂ) : ℂ := complexScale d T*rootHalfPlaneModel d z

def start (d : ℕ) (T z : ℂ) : ℂ := -chi (complexWidth T*positiveReg d T z)

def err (d : ℕ) (ξ : ℂ) : ℕ→ℂ→ℂ→ℂ
  | 0,_,_  =>  0
  | j+1,T,z  =>  ξ*(err d ξ j T z+farCorrection d T (ξ^(j+1)*start d T z+(1-T)^2*err d ξ j T z))

def rotWalk (d : ℕ) (ξ : ℂ) (j : ℕ) (T z : ℂ) : ℂ := ξ^(j+1)*start d T z+(1-T)^2*err d ξ j T z

def parentReg (d k : ℕ) (ξ : ℂ) (T z : ℂ) : ℂ :=
  positiveReg d T z-2*I*(1-T)*(1+T)*err d ξ (k-1) T z/((1+rotWalk d ξ (k-1) T z)*(1+start d T z))

lemma complexScale_one {d : ℕ} (hd : 0<d) : complexScale d 1=1 := by
  unfold complexScale;simp
  field_simp [show (d:ℂ)≠0 by exact_mod_cast hd.ne']

lemma complexScale_real (d : ℕ) (t : ℝ) : complexScale d (t:ℂ)=(positiveScale d t:ℂ) := by
  unfold complexScale positiveScale;push_cast;rfl

lemma complexWidth_real (t : ℝ) : complexWidth (t:ℂ)=(scaleWidth t:ℂ) := by unfold complexWidth scaleWidth;push_cast;rfl

lemma positiveReg_one {d : ℕ} (hd : 0<d) (z : ℂ) : positiveReg d 1 z=rootHalfPlaneModel d z := by
  unfold positiveReg;rw [complexScale_one hd,one_mul]

lemma positiveReg_real (d : ℕ) (t : ℝ) (z : ℂ) :
    positiveReg d (t:ℂ) z=GeneralMultibrot.SatelliteRealOrbitCompactness.scaledRoot d (positiveScale d t) z := by
  unfold positiveReg;rw [complexScale_real];rfl

lemma start_one (d : ℕ) (z : ℂ) : start d 1 z=1 := by
  unfold start complexWidth
  simp [chi,I_ne_zero]

lemma start_real (d : ℕ) (t : ℝ) (z : ℂ) : start d (t:ℂ) z=fromHalfPlane t (positiveReg d (t:ℂ) z) := by
  unfold start fromHalfPlane;rw [complexWidth_real]

lemma rotWalk_zero (d : ℕ) (ξ T z : ℂ) : rotWalk d ξ 0 T z=ξ*start d T z := by
  simp [rotWalk,err]

lemma rotWalk_succ (d : ℕ) (ξ : ℂ) (j : ℕ) (T z : ℂ) :
    rotWalk d ξ (j+1) T z=ξ*(rotWalk d ξ j T z+(1-T)^2*farCorrection d T (rotWalk d ξ j T z)) := by
  unfold rotWalk
  rw [err,pow_succ]
  ring

lemma rotWalk_one (d : ℕ) (ξ : ℂ) (j : ℕ) (z : ℂ) : rotWalk d ξ j 1 z=ξ^(j+1) := by simp [rotWalk,start_one]

lemma positiveReg_analytic {d : ℕ} (hd : 0<d) {v : ℂ} (hPole : (modelDen d).eval v≠0) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => positiveReg d q.1 q.2) (1,v) := by
  have hC : AnalyticAt ℂ (complexScale d) 1 := by
    unfold complexScale
    have h : (d:ℂ)*(1+(1:ℂ)^d)≠0 := by simp;exact_mod_cast hd.ne'
    fun_prop (disch := assumption)
  exact (hC.comp (f:=fun q:ℂ × ℂ=>q.1) (show AnalyticAt ℂ (fun q:ℂ × ℂ=>q.1) (1,v) from analyticAt_fst)).mul
    ((root_model_analytic hPole).comp (f:=fun q:ℂ × ℂ=>q.2) (show AnalyticAt ℂ (fun q:ℂ × ℂ=>q.2) (1,v) from analyticAt_snd))

lemma start_analytic {d : ℕ} (hd : 0<d) {v : ℂ} (hPole : (modelDen d).eval v≠0) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => start d q.1 q.2) (1,v) := by
  have hW : AnalyticAt ℂ complexWidth 1 := by
    unfold complexWidth;exact (analyticAt_const.sub analyticAt_id).div (analyticAt_const.add analyticAt_id) (by norm_num)
  have hW' : AnalyticAt ℂ (fun q:ℂ × ℂ=>complexWidth q.1) (1,v) := AnalyticAt.comp (g:=complexWidth) (f:=fun q:ℂ × ℂ=>q.1) hW analyticAt_fst
  have hA : AnalyticAt ℂ (fun q:ℂ × ℂ=>complexWidth q.1*positiveReg d q.1 q.2) (1,v) := hW'.fun_mul (positiveReg_analytic hd hPole)
  have he : complexWidth 1*positiveReg d 1 v=0 := by simp [complexWidth]
  have hχ : AnalyticAt ℂ chi 0 := by
    unfold chi;exact (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) (by simp)
  exact ((show AnalyticAt ℂ chi (complexWidth 1*positiveReg d 1 v) by rwa [he]).comp (f:=fun q:ℂ × ℂ=>complexWidth q.1*positiveReg d q.1 q.2) hA).neg

lemma correction_joint_analytic {d : ℕ} {T w : ℂ} (h₁ : 1-T*w≠0) (h₂ : den d T (ratio T w)≠0) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => farCorrection d q.1 q.2) (T,w) := by
  let p : ℂ × ℂ := (T,w)
  have hT : AnalyticAt ℂ (fun q:ℂ × ℂ=>q.1) p := analyticAt_fst
  have hw : AnalyticAt ℂ (fun q:ℂ × ℂ=>q.2) p := analyticAt_snd
  have hD : AnalyticAt ℂ (fun q:ℂ × ℂ=>1-q.1*q.2) p := analyticAt_const.sub (hT.mul hw)
  have hr : AnalyticAt ℂ (fun q:ℂ × ℂ=>ratio q.1 q.2) p := (hT.sub hw).div hD h₁
  have hgeom (n : ℕ) {f : ℂ × ℂ→ℂ} (hf : AnalyticAt ℂ f p) : AnalyticAt ℂ (fun q=>geom (f q) n) p := by
    unfold geom;exact Finset.analyticAt_fun_sum _ fun j _=>hf.pow j
  have hC : AnalyticAt ℂ (fun q:ℂ × ℂ=>coeffSum d q.1 (ratio q.1 q.2)) p := by
    unfold coeffSum
    exact Finset.analyticAt_fun_sum _ fun j _=>((hgeom _ hT).sub (hgeom _ hT)).mul (hgeom _ hr)
  have hDen : AnalyticAt ℂ (fun q:ℂ × ℂ=>den d q.1 (ratio q.1 q.2)) p := hgeom d (hT.mul hr)
  exact ((((hw.mul (analyticAt_const.add hw)).div hD h₁).mul hC).div hDen h₂)

/-- The finite accumulated error is analytic; the primitive rotation
condition ensures every intermediate mark is distinct from 1. -/
theorem err_analytic {d k : ℕ} (hd : 0<d) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {v : ℂ} (hPole : (modelDen d).eval v≠0) (j : ℕ) (hj : j<k) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => err d ξ j q.1 q.2) (1,v) := by
  induction j with
  | zero => exact analyticAt_const
  | succ j ih => 
    have hj' : j<k := by omega
    have hjne : ξ^(j+1)≠1 := fun h => not_le_of_gt hj (Nat.le_of_dvd (by omega) (hξ.dvd_of_pow_eq_one _ h))
    have hE := ih hj'
    have hA := start_analytic hd hPole
    have hWalk : AnalyticAt ℂ (fun q : ℂ × ℂ => rotWalk d ξ j q.1 q.2) (1,v) := by
      unfold rotWalk;exact (analyticAt_const.mul hA).add (((analyticAt_const.sub analyticAt_fst).pow 2).mul hE)
    have hCorr : AnalyticAt ℂ (fun q : ℂ × ℂ => farCorrection d q.1 q.2) (1,ξ^(j+1)) :=
      correction_joint_analytic (by simpa using sub_ne_zero.mpr hjne.symm) (far_den_at_one hd hjne)
    have hCa : AnalyticAt ℂ (fun q : ℂ × ℂ => farCorrection d q.1 (rotWalk d ξ j q.1 q.2)) (1,v) :=
      AnalyticAt.comp (g:=fun q:ℂ × ℂ=>farCorrection d q.1 q.2) (f:=fun q:ℂ × ℂ => (q.1,rotWalk d ξ j q.1 q.2))
        (by simpa [rotWalk_one] using hCorr) (analyticAt_fst.prod hWalk)
    change AnalyticAt ℂ (fun q : ℂ × ℂ => ξ*(err d ξ j q.1 q.2+farCorrection d q.1 (rotWalk d ξ j q.1 q.2))) (1,v)
    exact analyticAt_const.mul (hE.add hCa)

/-- Holomorphic extension of the true parent k-return's regularized
formula at every finite nonpole root mark. The value is precisely the
general-degree parabolic root model. -/
theorem parentReg_analytic {d k : ℕ} (hd : 0<d) (hk : 0<k) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ k)
    {v : ℂ} (hPole : (modelDen d).eval v≠0) :
    AnalyticAt ℂ (fun q : ℂ × ℂ => parentReg d k ξ q.1 q.2) (1,v) := by
  have hE := err_analytic hd hξ hPole (k-1) (by omega)
  have hA := start_analytic hd hPole
  have hP := positiveReg_analytic hd hPole
  have hWalk : AnalyticAt ℂ (fun q : ℂ × ℂ => rotWalk d ξ (k-1) q.1 q.2) (1,v) := by
    unfold rotWalk;exact (analyticAt_const.mul hA).add (((analyticAt_const.sub analyticAt_fst).pow 2).mul hE)
  have hW1 : rotWalk d ξ (k-1) 1 v=1 := by rw [rotWalk_one,show k-1+1=k by omega,hξ.pow_eq_one]
  have hden : (1+rotWalk d ξ (k-1) 1 v)*(1+start d 1 v)≠0 := by rw [hW1,start_one];norm_num
  unfold parentReg
  exact hP.sub ((((analyticAt_const.mul (analyticAt_const.sub analyticAt_fst)).mul
    (analyticAt_const.add analyticAt_fst)).mul hE).div
      ((analyticAt_const.add hWalk).mul (analyticAt_const.add hA)) hden)

lemma parentReg_one {d k : ℕ} (hd : 0<d) (z : ℂ) (ξ : ℂ) : parentReg d k ξ 1 z=rootHalfPlaneModel d z := by
  unfold parentReg;rw [positiveReg_one hd];simp

end
end GeneralMultibrot.SatelliteRotatedReturnRegularization
