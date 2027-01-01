/- Exact width-5 physical left/right buffers and width-1 slacks in
any true measurable selected harmonic route family of width >12.
The coordinates may be a marked boundary circle coordinate rather
than the original flat angle, so an angular seam is harmless. -/
module
public import GeneralMultibrot.ActualAtomlessQuantile
public import GeneralMultibrot.ActualPlanarMeasuredRouteCells

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualRimRouteClassMeasurable GeneralMultibrot.ActualAtomlessQuantile
open GeneralMultibrot.ActualMeasuredAnnularLeaves GeneralMultibrot.ActualPlanarMeasuredRouteCells
open GeneralMultibrot.ParametricWidth GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualHarmonicQuantileBuffers
set_option maxHeartbeats 8000000

/-- Exact actual measured annulus width is finite and its real value
is the physical selected angular mass divided by the true height. -/
theorem actual_annular_measure_real_width {U K:Set ℂ} (C:RingCoordinates U K)
    (S:Set ℝ) (hS:S⊆Ioo 0 1) (hSm:MeasurableSet S):
    width volume (measuredLeaves C S)≠∞∧
      (width volume (measuredLeaves C S)).toReal=volume.real S/C.h:=by
  have hh:=C.chart.af.h_pos
  have hFin:volume S≠∞:=ne_top_of_le_ne_top (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top) (measure_mono hS)
  rw [actual_measured_annular_width C S hS hSm]
  refine ⟨ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (ENNReal.ofReal_ne_zero_iff.2 hh)) hFin,?_⟩
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal hh.le]
  change C.h⁻¹*(volume S).toReal=(volume S).toReal/C.h
  ring

/-- Exact buffers and true side leaves. Both selected core sides lie
strictly between the comparison buffers. Every retained leaf lies
strictly between the selected core sides. Width is retained exactly
except for the two width-5 buffers and two width-1 slacks. -/
theorem actual_wide_harmonic_quantile_buffers {U K:Set ℂ} (C:RingCoordinates U K)
    (E:Set ℝ) (hE:E⊆Ioo 0 1) (hEm:MeasurableSet E)
    (q:ℝ→ℝ) (hq:Measurable q) (hqI:InjOn q E) (hqMap:MapsTo q E (Ico (0:ℝ) 1))
    (hWide:12<(width volume (measuredLeaves C E)).toReal):
    ∃L R F:Set ℝ,MeasurableSet L∧MeasurableSet R∧MeasurableSet F∧
      L⊆E∧R⊆E∧F⊆E∧Disjoint L R∧
      width volume (measuredLeaves C L)=5∧width volume (measuredLeaves C R)=5∧
      width volume (measuredLeaves C (L∪R))=10∧
      (width volume (measuredLeaves C F)).toReal=(width volume (measuredLeaves C E)).toReal-12∧
      ∃l∈E,∃r∈E,q l<q r∧(∀x∈L,q x<q l)∧(∀x∈R,q r<q x)∧(∀x∈F,q l<q x∧q x<q r):=by
  classical
  let h:=C.h
  have hh:0<h:=C.chart.af.h_pos
  have hWR:=actual_annular_measure_real_width C E hE hEm
  have hMass:2*(5*h)+2*h<volume.real E:=by
    rw [hWR.2] at hWide
    have hL:12*h<volume.real E:=(lt_div_iff₀ hh).1 hWide
    linarith
  obtain ⟨a,a',z',z,ha,haa,haz,hzz,hz,hL,hR,hSL,hSR,hF⟩:=
    actual_coordinate_buffer_quantiles E hE hEm q hq hqI hqMap (b:=5*h) (e:=h) (by positivity) hh hMass
  let L:=E∩q ⁻¹' Iio a
  let R:=E∩q ⁻¹' Ioi z
  let F:=E∩q ⁻¹' Ioo a' z'
  have hLm:MeasurableSet L:=hEm.inter (measurableSet_Iio.preimage hq)
  have hRm:MeasurableSet R:=hEm.inter (measurableSet_Ioi.preimage hq)
  have hFm:MeasurableSet F:=hEm.inter (measurableSet_Ioo.preimage hq)
  have hD:Disjoint L R:=disjoint_left.2 fun x hx hy=>by
    have hxl:q x<a:=hx.2
    have hxR:z<q x:=hy.2
    linarith
  have hLr:=actual_annular_measure_real_width C L (inter_subset_left.trans hE) hLm
  have hRr:=actual_annular_measure_real_width C R (inter_subset_left.trans hE) hRm
  have hFr:=actual_annular_measure_real_width C F (inter_subset_left.trans hE) hFm
  have hUsub:L∪R⊆E:=union_subset inter_subset_left inter_subset_left
  have hU:=actual_annular_measure_real_width C (L∪R) (hUsub.trans hE) (hLm.union hRm)
  have hL5:width volume (measuredLeaves C L)=5:=by
    have he:(width volume (measuredLeaves C L)).toReal=5:=by rw [hLr.2,show volume.real L=5*h from hL,mul_div_cancel_right₀ _ hh.ne']
    exact (ENNReal.toReal_eq_toReal_iff' hLr.1 (by norm_num)).1 (by simpa using he)
  have hR5:width volume (measuredLeaves C R)=5:=by
    have he:(width volume (measuredLeaves C R)).toReal=5:=by rw [hRr.2,show volume.real R=5*h from hR,mul_div_cancel_right₀ _ hh.ne']
    exact (ENNReal.toReal_eq_toReal_iff' hRr.1 (by norm_num)).1 (by simpa using he)
  have hUnion10:width volume (measuredLeaves C (L∪R))=10:=by
    have hFin:volume E≠∞:=ne_top_of_le_ne_top (by rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top) (measure_mono hE)
    have hMu:volume.real (L∪R)=10*h:=by
      rw [measureReal_union hD hRm (measure_ne_top_of_subset (show L⊆E from inter_subset_left) hFin)
        (measure_ne_top_of_subset (show R⊆E from inter_subset_left) hFin),show volume.real L=5*h from hL,show volume.real R=5*h from hR]
      ring
    have he:(width volume (measuredLeaves C (L∪R))).toReal=10:=by rw [hU.2,hMu,mul_div_cancel_right₀ _ hh.ne']
    exact (ENNReal.toReal_eq_toReal_iff' hU.1 (by norm_num)).1 (by simpa using he)
  have hCore:(width volume (measuredLeaves C F)).toReal=(width volume (measuredLeaves C E)).toReal-12:=by
    rw [hFr.2,hWR.2,show volume.real F=volume.real E-2*(5*h)-2*h from hF]
    change (volume.real E-2*(5*h)-2*h)/h=volume.real E/h-12
    field_simp [hh.ne'];ring
  have hLeft:(E∩q ⁻¹' Ioo a a').Nonempty:=by
    by_contra! hN
    rw [hN,measureReal_empty] at hSL
    linarith
  have hRight:(E∩q ⁻¹' Ioo z' z).Nonempty:=by
    by_contra! hN
    rw [hN,measureReal_empty] at hSR
    linarith
  obtain ⟨l,hl⟩:=hLeft
  obtain ⟨r,hr⟩:=hRight
  have hlq:q l∈Ioo a a':=hl.2
  have hrq:q r∈Ioo z' z:=hr.2
  refine ⟨L,R,F,hLm,hRm,hFm,inter_subset_left,inter_subset_left,inter_subset_left,hD,hL5,hR5,hUnion10,hCore,
    l,hl.1,r,hr.1,(hlq.2.trans haz).trans hrq.1,?_ ,?_ ,?_⟩
  · intro x hx;exact (show q x<a from hx.2).trans hlq.1
  · intro x hx;exact hrq.2.trans (show z<q x from hx.2)
  · intro x hx;exact ⟨hlq.2.trans hx.2.1,hx.2.2.trans hrq.1⟩

end GeneralMultibrot.ActualHarmonicQuantileBuffers
