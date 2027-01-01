/- A genuine hyperbolic translation of the upper half-plane with
translation multiplier bounded below by 1+δ. A bounded displacement
puts the point uniformly near the true axis. This is the metric
midline estimate needed for the marked annular strips. -/
module
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
namespace GeneralMultibrot.ActualCircleEnergySeparation

def realDilation (τ:ℝ)(hτ:0<τ)(z:ℍ):ℍ:=
  ⟨(τ:ℂ)*(z:ℂ),by simp [Complex.mul_im,hτ,z.im_pos]⟩

def imaginaryAxisAt (z:ℍ):ℍ:=⟨(z.im:ℂ)*Complex.I,by simp [Complex.mul_im,z.im_pos]⟩

theorem actual_geodesic_axis_near {δ C:ℝ}(hδ:0<δ)(hC:0≤C):
    ∀{τ:ℝ}(hτ:1+δ≤τ)(z:ℍ),
      dist z (realDilation τ (by linarith) z)≤C →
      dist z (imaginaryAxisAt z)≤2*Real.arsinh ((1+δ)/δ*Real.sinh (C/2)):=by
  intro τ hτ z hDist
  have hτ0:0<τ:=by linarith
  have hτ1:1<τ:=by linarith
  have hz:0<z.im:=z.im_pos
  have hnorm:0≤‖(z:ℂ)‖:=norm_nonneg _
  have hIm: (realDilation τ hτ0 z).im=τ*z.im:=by
    simp [realDilation,Complex.mul_im]
  have hd:dist (z:ℂ) (realDilation τ hτ0 z:ℍ)=
      (τ-1)*‖(z:ℂ)‖:=by
    rw [Complex.dist_eq]
    change ‖(z:ℂ)-(τ:ℂ)*(z:ℂ)‖=_
    rw [show (z:ℂ)-(τ:ℂ)*(z:ℂ)=((1-τ:ℝ):ℂ)*(z:ℂ) by push_cast;ring,
      norm_mul,Complex.norm_real,Real.norm_of_nonpos (by linarith :1-τ≤0)]
    ring
  have hsqrt:Real.sqrt (z.im*(τ*z.im))=Real.sqrt τ*z.im:=by
    rw [show z.im*(τ*z.im)=τ*(z.im*z.im) by ring,Real.sqrt_mul hτ0.le,
      ←pow_two,Real.sqrt_sq hz.le]
  have H:=UpperHalfPlane.dist_le_iff_le_sinh.1 hDist
  rw [hd,hIm,hsqrt,←mul_assoc] at H
  have hs0:0<Real.sqrt τ:=Real.sqrt_pos.2 hτ0
  have hsLe:Real.sqrt τ≤τ:=by
    exact (Real.sqrt_le_iff).2 ⟨hτ0.le,by nlinarith⟩
  have hSinh:0≤Real.sinh (C/2):=Real.sinh_nonneg_iff.2 (by positivity)
  have hRatio:(τ-1)*‖(z:ℂ)‖≤Real.sinh (C/2)*(2*Real.sqrt τ*z.im):=
    (div_le_iff₀ (by positivity)).1 H
  have hzAbs:|z.re|≤‖(z:ℂ)‖:=Complex.abs_re_le_norm _
  have hBound:|z.re|/(2*z.im)≤(1+δ)/δ*Real.sinh (C/2):=by
    have h₁:(τ-1)*|z.re|≤Real.sinh (C/2)*(2*τ*z.im):=
      (mul_le_mul_of_nonneg_left hzAbs (by linarith)).trans
        (hRatio.trans (by gcongr))
    have hFrac:τ/(τ-1)≤(1+δ)/δ:=by
      apply (div_le_div_iff₀ (by linarith) hδ).2
      nlinarith
    calc
      _≤(τ/(τ-1))*Real.sinh (C/2):=by
        apply (div_le_iff₀ (by positivity :0<2*z.im)).2
        have H:|z.re|≤(Real.sinh (C/2)*(2*τ*z.im))/(τ-1):=
          (le_div_iff₀ (by linarith :0<τ-1)).2 (by simpa [mul_comm] using h₁)
        convert H using 1 <;> ring
      _≤_:=mul_le_mul_of_nonneg_right hFrac hSinh
  have himAxis:(imaginaryAxisAt z).im=z.im:=by simp [imaginaryAxisAt,Complex.mul_im]
  have hdAxis:dist (z:ℂ) (imaginaryAxisAt z:ℍ)=|z.re|:=by
    rw [Complex.dist_eq_re_im]
    simp [imaginaryAxisAt,Complex.mul_re,Complex.mul_im,Real.sqrt_sq_eq_abs]
  rw [UpperHalfPlane.dist_eq,hdAxis,himAxis,←pow_two,Real.sqrt_sq hz.le]
  exact mul_le_mul_of_nonneg_left (Real.arsinh_le_arsinh.2 hBound) (by norm_num)

end GeneralMultibrot.ActualCircleEnergySeparation
