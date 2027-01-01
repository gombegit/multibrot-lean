/- Actual canonical harmonic annulus overlap between different
physical target islands. The competing leaf is an actual selected
one, and the hit fraction is the genuine unnormalized angular mass.
The open harmonic leaves are used here; finite boundary exceptions
are handled separately using actual analytic island contacts. -/
module
public import GeneralMultibrot.ActualTransverseSmallOverlap
public import GeneralMultibrot.ActualMeasuredAnnularLeaves

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex Metric
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualMeasuredVerticalWidth
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualMeasuredAnnularLeaves
open GeneralMultibrot.ActualTransverseChartMetric GeneralMultibrot.ActualTransverseSmallOverlap
namespace GeneralMultibrot.ActualAnnularTransverseOverlap
set_option maxHeartbeats 8000000

/-- The actual conformal chart of the normalized angle window after
the angular seam removal and exact height rescaling. -/
def annularWindow {U K:Set ℂ} (C:RingCoordinates U K):ℂ→ℂ:=
  fun z=>C.P (-(C.h:ℂ)*z+(C.h:ℂ)*Complex.I)

theorem actual_annular_window_embedding {U K:Set ℂ} (C:RingCoordinates U K):
    DifferentiableOn ℂ (annularWindow C) (Bx (1/C.h))∧InjOn (annularWindow C) (Bx (1/C.h)):=by
  let h:=C.h
  have hh:0<h:=C.chart.af.h_pos
  let a:=1/h
  let L:ℂ→ℂ:=fun z=>-(h:ℂ)*z+(h:ℂ)*I
  have hLre(z:ℂ):(L z).re= -h*z.re:=by simp [L,mul_re]
  have hLim(z:ℂ):(L z).im=h*(1-z.im):=by simp [L,mul_im];ring
  have hLm:MapsTo L (Bx a) (S h):=by
    intro z hz
    change 0<(L z).im∧(L z).im<h
    rw [hLim]
    exact ⟨mul_pos hh (sub_pos.mpr hz.2.2),by nlinarith [mul_pos hh hz.2.1]⟩
  refine ⟨C.chart.af.diff.comp (by fun_prop) hLm,?_⟩
  have hBounds(z:ℂ)(hz:z∈Bx a):-(1:ℝ)<(L z).re∧(L z).re<0:=by
    rw [hLre]
    have H:h*z.re<1:=by
      have := (lt_div_iff₀ hh).1 (show z.re<1/h from hz.1.2)
      nlinarith
    constructor <;> nlinarith [mul_pos hh hz.1.1]
  intro z hz w hw he
  obtain ⟨n,hn⟩:=C.fibers _ (hLm hz) _ (hLm hw) he
  have hRe:(L w).re=(L z).re+n:=by simpa using congrArg Complex.re hn
  have hn0:n=0:=by
    have hlo:(-1:ℤ)<n:=by exact_mod_cast (show -(1:ℝ)<(n:ℝ) by linarith [(hBounds z hz).1,(hBounds z hz).2,(hBounds w hw).1,(hBounds w hw).2])
    have hhi:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith [(hBounds z hz).1,(hBounds z hz).2,(hBounds w hw).1,(hBounds w hw).2])
    omega
  have hEq:L w=L z:=by simpa [hn0] using hn
  have hEq':-(h:ℂ)*w=-(h:ℂ)*z:=add_right_cancel hEq
  exact (mul_left_cancel₀ (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hh.ne')) hEq').symm

theorem window_eq_leaf {U K:Set ℂ} (C:RingCoordinates U K) (x u:ℝ):
    annularWindow C ((x:ℂ)+(u:ℂ)*I)=measuredLeaf C (C.h*x) u:=by
  unfold annularWindow measuredLeaf
  congr 1
  push_cast;ring

theorem measuredLeaf_differentiable {U K:Set ℂ} (C:RingCoordinates U K) (x:ℝ):DifferentiableOn ℝ (measuredLeaf C x) Ipar:=
  (C.chart.af.diff.restrictScalars ℝ).comp (by fun_prop) (measuredLeaf_maps C x)

/-- True open harmonic leaf-to-leaf hit relation in original angle
coordinates, without an assumed measurable intersection relation. -/
def annularOpenHits {U K U' K':Set ℂ} (C:RingCoordinates U K) (C':RingCoordinates U' K') (E:Set ℝ) (y:ℝ):Set ℝ:=
  {x∈E|∃s∈Ipar,∃t∈Ipar,measuredLeaf C x s=measuredLeaf C' y t}

theorem scaled_hits_exact {U K U' K':Set ℂ} (C:RingCoordinates U K) (C':RingCoordinates U' K')
    (E:Set ℝ) (hE:E⊆Ioo 0 1) (y:ℝ):
    transverseHits (a:=1/C.h) (annularWindow C) ((C.h * ·) ⁻¹' E) (measuredLeaf C' y)=
      (C.h * ·) ⁻¹' annularOpenHits C C' E y:=by
  have hh:=C.chart.af.h_pos
  ext x;constructor
  · rintro ⟨hx,t,ht,z,hz,hzx,he⟩
    have hzEq:z=(x:ℂ)+(z.im:ℂ)*I:=by apply Complex.ext <;> simp [hzx]
    refine ⟨hx,z.im,hz.2,t,ht,?_⟩
    rw [hzEq,window_eq_leaf] at he;exact he
  · rintro ⟨hx,s,hs,t,ht,he⟩
    have hPos:C.h*x∈Ioo (0:ℝ) 1:=hE hx
    have hx':x∈Ioo 0 (1/C.h):=⟨pos_of_mul_pos_right hPos.1 hh.le,(lt_div_iff₀ hh).2 (by simpa [mul_comm] using hPos.2)⟩
    refine ⟨hx,t,ht,(x:ℂ)+(s:ℂ)*I,bx_pt hx' hs,by simp,?_⟩
    rw [window_eq_leaf];exact he

/-- Genuine annulus small-overlap: if the alpha union of two buffers
has width >8 and the beta buffer width ≥4, choose an actual beta
leaf crossing strictly less than a quarter of the original alpha
selected angular measure. These thresholds are ample for KL 2.14. -/
theorem actual_annular_open_small_overlap {U K U' K':Set ℂ} (C:RingCoordinates U K) (C':RingCoordinates U' K')
    (E G:Set ℝ) (hE:E⊆Ioo 0 1) (hG:G⊆Ioo 0 1) (hEm:MeasurableSet E) (hGm:MeasurableSet G)
    (hAlpha:(8:ℝ≥0∞)<width volume (measuredLeaves C E))
    (hBeta:(4:ℝ≥0∞)≤width volume (measuredLeaves C' G)):
    ∃y∈G,volume (annularOpenHits C C' E y)<volume E/4:=by
  classical
  let h:=C.h
  have hh:0<h:=C.chart.af.h_pos
  let T:Set ℝ:=(h * ·) ⁻¹' E
  have hT:T⊆Ioo 0 (1/h):=by
    intro x hx
    have hx':h*x∈Ioo 0 1:=hE hx
    exact ⟨pos_of_mul_pos_right hx'.1 hh.le,(lt_div_iff₀ hh).2 (by simpa [mul_comm] using hx'.2)⟩
  have hTm:MeasurableSet T:=(show Continuous (h * · :ℝ→ℝ) from continuous_const.mul continuous_id).measurable hEm
  let Γ:=measuredLeaves C' G
  let m:=volume T
  let ν:=width volume Γ
  have hm:m=(ENNReal.ofReal h)⁻¹*volume E:=by
    rw [show m=volume ((h * ·) ⁻¹' E) from rfl,Real.volume_preimage_mul_left hh.ne',abs_of_pos (inv_pos.mpr hh),ENNReal.ofReal_inv_of_pos hh]
  have hMAlpha:8<m:=by rw [actual_measured_annular_width C E hE hEm] at hAlpha;simpa [hm,h] using hAlpha
  have hMBeta:4≤ν:=hBeta
  have hmFin:m≠∞:=ne_top_of_le_ne_top (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top) (measure_mono hT)
  have hνFin:ν≠∞:=by
    rw [show ν=width volume (measuredLeaves C' G) from rfl,actual_measured_annular_width C' G hG hGm]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_ne_zero_iff.2 C'.chart.af.h_pos))
      (ne_top_of_le_ne_top (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top) (measure_mono hG))
  let t:=m/4
  have ht0:t≠0:=ENNReal.div_ne_zero.2 ⟨ne_of_gt ((by norm_num:(0:ℝ≥0∞)<8).trans hMAlpha),by norm_num⟩
  have htFin:t≠∞:=ENNReal.div_ne_top hmFin (by norm_num)
  have hMR:8<m.toReal:=by
    have H:((8:ℝ≥0∞).toReal)<m.toReal:=(ENNReal.toReal_lt_toReal (by norm_num) hmFin).2 hMAlpha
    simpa using H
  have hνR:4≤ν.toReal:=by simpa using ENNReal.toReal_mono hνFin hMBeta
  have hArea:m<ν*t^2:=by
    apply (ENNReal.toReal_lt_toReal hmFin (ENNReal.mul_ne_top hνFin (ENNReal.pow_ne_top htFin))).1
    rw [ENNReal.toReal_mul,ENNReal.toReal_pow,show t.toReal=m.toReal/4 by rw [show t=m/4 from rfl,ENNReal.toReal_div];norm_num]
    have h1:m.toReal<4*(m.toReal/4)^2:=by nlinarith [mul_pos (by linarith:0<m.toReal) (by linarith:0<m.toReal-4)]
    exact h1.trans_le (mul_le_mul_of_nonneg_right hνR (sq_nonneg _))
  have hSmooth(γ:Curve Ipar ℂ)(hγ:γ∈Γ):∃g:ℝ→ℂ,∃gd:DifferentiableOn ℝ g Ipar,γ=smoothCurve g gd.continuousOn:=by
    obtain ⟨y,hy,rfl⟩:=hγ
    exact ⟨_,measuredLeaf_differentiable C' y,rfl⟩
  obtain ⟨Qd,Qi⟩:=actual_annular_window_embedding C
  obtain ⟨g,gd,hγ,hHit⟩:=actual_small_transverse_overlap Qd Qi T hT hTm Γ hSmooth ht0 htFin hArea
  obtain ⟨y,hy,hCurve⟩:=hγ
  have hg:EqOn g (measuredLeaf C' y) Ipar:=fun x hx=>congrArg (fun c:Curve Ipar ℂ=>c.path ⟨x,hx⟩) hCurve
  have heHit:transverseHits (a:=1/h) (annularWindow C) T g=transverseHits (a:=1/h) (annularWindow C) T (measuredLeaf C' y):=by
    ext x;constructor <;> rintro ⟨hx,t,ht,z,hz,hze,hq⟩
    · exact ⟨hx,t,ht,z,hz,hze,hq.trans (hg ht)⟩
    · exact ⟨hx,t,ht,z,hz,hze,hq.trans (hg ht).symm⟩
  rw [heHit,scaled_hits_exact C C' E hE y,Real.volume_preimage_mul_left hh.ne',abs_of_pos (inv_pos.mpr hh),ENNReal.ofReal_inv_of_pos hh] at hHit
  refine ⟨y,hy,?_⟩
  by_contra! hNo
  have hMono:(ENNReal.ofReal h)⁻¹*(volume E/4)≤(ENNReal.ofReal h)⁻¹*volume (annularOpenHits C C' E y):=by gcongr
  have heq:(ENNReal.ofReal h)⁻¹*(volume E/4)=t:=by
    rw [show t=m/4 from rfl,hm,div_eq_mul_inv,div_eq_mul_inv,mul_assoc]
  rw [heq] at hMono
  exact (not_lt_of_ge hMono hHit)

end GeneralMultibrot.ActualAnnularTransverseOverlap
