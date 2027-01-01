/- Exact physical width of every measurable subfamily of actual
normalized radial harmonic annular leaves (with angular seam omitted).
The formula is the true transverse Lebesgue mass divided by annular
height, not a surrogate based on the bounding interval. -/
module
public import GeneralMultibrot.ActualMeasuredVerticalWidth
public import GeneralMultibrot.ActualClosedHarmonicStrip
public import GeneralMultibrot.ActualPlanarHarmonicSys

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex Metric
open scoped ENNReal Real
open GeneralMultibrot.ParametricWidth GeneralMultibrot.PhysicalHolomorphicWidth
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualMeasuredVerticalWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve smoothCurveIn smooth_projection_scale)
open GeneralMultibrot.ActualClosedHarmonicStrip GeneralMultibrot.BoundedCoverWidth
namespace GeneralMultibrot.ActualMeasuredAnnularLeaves
set_option maxHeartbeats 7000000

/-- Unit vertical flat arclength is exactly the genuine smooth
arclength of this actual geometric normalized segment. -/
theorem verticalCurve_eq_smooth {a x:ℝ} (hx:x∈Ioo 0 a):
    verticalCurve x hx=smoothCurveIn (fun t:ℝ=>(x:ℂ)+(t:ℂ)*I) (by fun_prop) (fun t ht=>bx_pt hx ht):=by
  have hD(t:ℝ):deriv (fun t:ℝ=>(x:ℂ)+(t:ℂ)*I) t=I:=by
    have hd:HasDerivAt (fun t:ℝ=>(x:ℂ)+(t:ℂ)*I) I t:=by
      convert (hasDerivAt_const t (x:ℂ)).add ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=t)).mul_const I) using 1
      <;> first | rfl | simp [Pi.add_apply]
    exact hd.deriv
  have hnorm:(fun t:Ipar=>‖deriv (fun t:ℝ=>(x:ℂ)+(t:ℂ)*I) t‖ₑ)=fun _=>1:=by
    funext t;rw [hD,←ofReal_norm,norm_I,ENNReal.ofReal_one]
  unfold verticalCurve smoothCurveIn smoothCurve
  congr 1
  change (volume.comap (Subtype.val:Ipar→ℝ))=(volume.comap (Subtype.val:Ipar→ℝ)).withDensity _
  rw [hnorm]
  exact (withDensity_one (μ:=volume.comap (Subtype.val:Ipar→ℝ))).symm

/-- Exact actual harmonic physical curve from outer to inner
boundary, with normalized parameter t∈(0,1). -/
def measuredLeaf {U K:Set ℂ} (C:RingCoordinates U K) (x:ℝ):ℝ→ℂ:=
  fun t=>C.P ((-(x:ℂ))+((C.h*(1-t):ℝ):ℂ)*I)

theorem measuredLeaf_maps {U K:Set ℂ} (C:RingCoordinates U K) (x:ℝ):
    MapsTo (fun t:ℝ=>(-(x:ℂ))+((C.h*(1-t):ℝ):ℂ)*I) Ipar (S C.h):=by
  have hh:=C.chart.af.h_pos
  intro t ht
  change 0<((-(x:ℂ))+((C.h*(1-t):ℝ):ℂ)*I).im∧((-(x:ℂ))+((C.h*(1-t):ℝ):ℂ)*I).im<C.h
  simp
  exact ⟨mul_pos hh (sub_pos.mpr ht.2),by nlinarith [mul_pos hh ht.1]⟩

theorem measuredLeaf_cont {U K:Set ℂ} (C:RingCoordinates U K) (x:ℝ):ContinuousOn (measuredLeaf C x) Ipar:=
  C.chart.af.diff.continuousOn.comp (by fun_prop) (measuredLeaf_maps C x)

def measuredLeaves {U K:Set ℂ} (C:RingCoordinates U K) (E:Set ℝ):Set (Curve Ipar ℂ):=
  {γ|∃ x∈E,γ=smoothCurve (measuredLeaf C x) (measuredLeaf_cont C x)}

/-- These are exactly the same physical leaves as the actual fully
closed harmonic strip used in the finite-island walk construction. -/
theorem measuredLeaf_eq_closedLeaf {U K:Set ℂ} (C:RingCoordinates U K) {F:ℂ→ℂ}
    (hF:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h)) (x:ℝ):
    EqOn (measuredLeaf C x) (fun t=>GeneralMultibrot.ActualPlanarHarmonicSys.closedLeaf F C.h x (C.h*t)) Ipar:=by
  intro t ht
  let z:ℂ:=((C.h-C.h*t:ℝ):ℂ)+(x:ℂ)*I
  have hz:z∈verticalStrip C.h:=by
    change 0<z.re∧z.re<C.h
    simp [z]
    constructor <;> nlinarith [mul_pos C.chart.af.h_pos ht.1,mul_pos C.chart.af.h_pos (sub_pos.mpr ht.2)]
  change C.P ((-(x:ℂ))+((C.h*(1-t):ℝ):ℂ)*I)=F z
  rw [hF hz]
  congr 1
  dsimp [z]
  push_cast
  linear_combination -(x:ℂ)*I_sq

/-- Actual measured subfamily width in a genuine annular conformal
coordinate. No convexity of E or of first-hit route classes. -/
theorem actual_measured_annular_width {U K:Set ℂ} (C:RingCoordinates U K)
    (E:Set ℝ) (hE:E⊆Ioo 0 1) (hEm:MeasurableSet E):
    width volume (measuredLeaves C E)=(ENNReal.ofReal C.h)⁻¹*volume E:=by
  let h:=C.h
  have hh:0<h:=C.chart.af.h_pos
  let a:=1/h
  let L:ℂ→ℂ:=fun z=>-(h:ℂ)*z+(h:ℂ)*I
  let qmap : ℂ → ℂ := fun z => C.P (L z)
  have qmap_def (z : ℂ) : qmap z = C.P (L z) := rfl
  have hLre(z:ℂ):(L z).re= -h*z.re:=by simp [L,mul_re]
  have hLim(z:ℂ):(L z).im=h*(1-z.im):=by simp [L,mul_im];ring
  have hLm:MapsTo L (Bx a) (S h):=by
    intro z hz
    change 0<(L z).im∧(L z).im<h
    rw [hLim]
    exact ⟨mul_pos hh (sub_pos.mpr hz.2.2),by nlinarith [mul_pos hh hz.2.1]⟩
  have Qd : DifferentiableOn ℂ qmap (Bx a) := C.chart.af.diff.comp (by unfold L;fun_prop) hLm
  have hBounds(z:ℂ)(hz:z∈Bx a):-(1:ℝ)<(L z).re∧(L z).re<0:=by
    rw [hLre]
    have H:h*z.re<1:=by
      have := (lt_div_iff₀ hh).1 (show z.re<1/h from hz.1.2)
      nlinarith
    constructor <;> nlinarith [mul_pos hh hz.1.1]
  have Qi : Set.InjOn qmap (Bx a) := by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=C.fibers _ (hLm hz) _ (hLm hw) he
    have hRe:(L w).re=(L z).re+n:=by simpa using congrArg Complex.re hn
    have hn0:n=0:=by
      have hLt:(-1:ℤ)<n:=by exact_mod_cast (show -(1:ℝ)<(n:ℝ) by linarith [(hBounds z hz).1,(hBounds z hz).2,(hBounds w hw).1,(hBounds w hw).2])
      have hGt:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith [(hBounds z hz).1,(hBounds z hz).2,(hBounds w hw).1,(hBounds w hw).2])
      omega
    have hEq:L w=L z:=by simpa [hn0] using hn
    have hEq':-(h:ℂ)*w=-(h:ℂ)*z:=add_right_cancel hEq
    exact (mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hh.ne')) hEq').symm
  let T: Set ℝ:=(h * ·) ⁻¹' E
  have hTm:MeasurableSet T:=(show Continuous (h * · :ℝ→ℝ) from continuous_const.mul continuous_id).measurable hEm
  have hT:T⊆Ioo 0 a:=by
    intro y hy
    have hy':h*y∈Ioo 0 1:=hE hy
    exact ⟨pos_of_mul_pos_right hy'.1 hh.le,(lt_div_iff₀ hh).2 (by simpa [mul_comm] using hy'.2)⟩
  let hp : Continuous (fun z : ↥(Bx a) => qmap z) := continuousOn_iff_continuous_restrict.1 Qd.continuousOn
  have hW : width volume (project hp '' (scaleCurve (fun z : ↥(Bx a) => scale qmap z) '' verticalFamily T hT)) = volume T := actual_embedded_measured_vertical_width Qd Qi T hT hTm
  have heLeaf(y:ℝ)(hy:y∈Ioo 0 a):project hp (scaleCurve (fun z : ↥(Bx a) =>scale qmap z) (verticalCurve y hy))=
      smoothCurve (measuredLeaf C (h*y)) (measuredLeaf_cont C (h*y)):=by
    have gd:DifferentiableOn ℝ (fun t:ℝ=>(y:ℂ)+(t:ℂ)*I) Ipar:=by fun_prop
    have gm:MapsTo (fun t:ℝ=>(y:ℂ)+(t:ℂ)*I) Ipar (Bx a):=fun t ht=>bx_pt hy ht
    rw [verticalCurve_eq_smooth,smooth_projection_scale (isOpen_Bx a) Qd hp gd gm]
    have he: (qmap∘fun t:ℝ=>(y:ℂ)+(t:ℂ)*I)=measuredLeaf C (h*y):=by
      funext t
      change C.P (-(h:ℂ)*((y:ℂ)+(t:ℂ)*I)+(h:ℂ)*I)=C.P (-(↑(h*y):ℂ)+((h*(1-t):ℝ):ℂ)*I)
      congr 1
      push_cast;ring
    exact GeneralMultibrot.CanonicalIdeal.smoothCurve_eqOn (fun t ht=>congrFun he t)
  have heSet:project hp '' (scaleCurve (fun z : ↥(Bx a) =>scale qmap z) '' verticalFamily T hT)=measuredLeaves C E:=by
    ext γ;constructor
    · rintro ⟨β,⟨v,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
      exact ⟨h*y,hy,heLeaf y (hT hy)⟩
    · rintro ⟨x,hx,rfl⟩
      have hy:x/h∈T:=show h*(x/h)∈E from by rwa [mul_div_cancel₀ _ hh.ne']
      refine ⟨scaleCurve (fun z : ↥(Bx a) =>scale qmap z) (verticalCurve (x/h) (hT hy)),⟨_,⟨x/h,hy,rfl⟩,rfl⟩,?_⟩
      rw [heLeaf (x/h) (hT hy),mul_div_cancel₀ _ hh.ne']
  rw [←heSet,hW,show T=(h * ·) ⁻¹' E from rfl,Real.volume_preimage_mul_left hh.ne',abs_of_pos (inv_pos.mpr hh),ENNReal.ofReal_inv_of_pos hh]

end GeneralMultibrot.ActualMeasuredAnnularLeaves
