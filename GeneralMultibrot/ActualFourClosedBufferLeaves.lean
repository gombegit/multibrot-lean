/- Four genuinely disjoint COMPLETE physical harmonic buffer leaves
for two actual annuli among analytic level islands. This is KL Lemma
2.14 for arbitrary measurable buffer selections. Width thresholds
are fixed and the disjointness includes the true landing endpoints. -/
module
public import GeneralMultibrot.ActualClosedHarmonicOverlap

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex Metric
open scoped ENNReal
open GeneralMultibrot.ActualClosedHarmonicOverlap GeneralMultibrot.ActualMeasuredAnnularLeaves
open GeneralMultibrot.ActualPlanarLevelArch GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualClosedHarmonicStrip GeneralMultibrot.ParametricWidth
open GeneralMultibrot.BoundedCoverWidth
namespace GeneralMultibrot.ActualFourClosedBufferLeaves
set_option maxHeartbeats 7000000

/-- Strictly less than half the mass in both actual hit sets leaves
an actual selected complete path disjoint from both competitors. -/
theorem avoid_two_actual_closed_leaves (F:ℂ→ℂ) (h:ℝ) (F':ℂ→ℂ) (h':ℝ)
    (A:Set ℝ) (x y:ℝ)
    (hx:volume (annularClosedHits F h F' h' A x)<(1/2:ℝ≥0∞)*volume A)
    (hy:volume (annularClosedHits F h F' h' A y)<(1/2:ℝ≥0∞)*volume A):
    ∃a∈A,Disjoint (closedHarmonicLeaf F h a) (closedHarmonicLeaf F' h' x)∧
      Disjoint (closedHarmonicLeaf F h a) (closedHarmonicLeaf F' h' y):=by
  classical
  by_contra hNo
  have hSub:A⊆annularClosedHits F h F' h' A x∪annularClosedHits F h F' h' A y:=by
    intro a ha
    by_cases h:Disjoint (closedHarmonicLeaf F h a) (closedHarmonicLeaf F' h' x)
    · exact Or.inr ⟨ha,fun hy=>hNo ⟨a,ha,h,hy⟩⟩
    · exact Or.inl ⟨ha,h⟩
  have hSum:=ENNReal.add_lt_add hx hy
  rw [←add_mul,show (1/2:ℝ≥0∞)+(1/2:ℝ≥0∞)=1 from by simpa [one_div] using ENNReal.inv_two_add_inv_two,one_mul] at hSum
  exact (not_lt_of_ge ((measure_mono hSub).trans (measure_union_le _ _))) hSum

/-- Equal widths in one actual canonical annulus give equal true
angular masses, without any interval assumption. -/
theorem actual_equal_width_equal_mass {U K:Set ℂ} (C:RingCoordinates U K) (L R:Set ℝ)
    (hL:L⊆Ioo 0 1) (hR:R⊆Ioo 0 1) (hLm:MeasurableSet L) (hRm:MeasurableSet R)
    (he:width volume (measuredLeaves C L)=width volume (measuredLeaves C R)):
    volume L=volume R:=by
  have hh:=C.chart.af.h_pos
  rw [actual_measured_annular_width C L hL hLm,actual_measured_annular_width C R hR hRm] at he
  have hk:(ENNReal.ofReal C.h)⁻¹≠0:=ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hkt:(ENNReal.ofReal C.h)⁻¹≠∞:=ENNReal.inv_ne_top.2 (ENNReal.ofReal_ne_zero_iff.2 hh)
  exact (ENNReal.mul_left_inj hk hkt).1 (by simpa only [mul_comm] using he)

/-- Select the four true closed comparison buffer leaves. Their
actual physical images are mutually disjoint. -/
theorem actual_four_closed_buffer_leaves {V K K':Set ℂ} (hV:TauCeti.IsJordanDomain V)
    (D:LevelDisk K) (D':LevelDisk K') (hNest:closure K⊆V) (hNest':closure K'⊆V)
    (hDis:K=K'∨Disjoint (closure K) (closure K'))
    (C:RingCoordinates V (closure K)) (C':RingCoordinates V (closure K'))
    {F F':ℂ→ℂ} (hFc:ContinuousOn F (closedStrip C.h)) (hF'c:ContinuousOn F' (closedStrip C'.h))
    (hFE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h))
    (hF'E:EqOn F' (fun z=>C'.P (I*z)) (verticalStrip C'.h))
    (Al Ar Bl Br:Set ℝ) (hAl:Al⊆Ioo 0 1) (hAr:Ar⊆Ioo 0 1) (hBl:Bl⊆Ioo 0 1) (hBr:Br⊆Ioo 0 1)
    (hAlm:MeasurableSet Al) (hArm:MeasurableSet Ar) (hBlm:MeasurableSet Bl) (hBrm:MeasurableSet Br)
    (hAD:Disjoint Al Ar) (hBD:Disjoint Bl Br)
    (hAlW:width volume (measuredLeaves C Al)=5) (hArW:width volume (measuredLeaves C Ar)=5)
    (hAUW:width volume (measuredLeaves C (Al∪Ar))=10)
    (hBlW:width volume (measuredLeaves C' Bl)=5) (hBrW:width volume (measuredLeaves C' Br)=5):
    ∃al∈Al,∃ar∈Ar,∃bl∈Bl,∃br∈Br,
      Disjoint (closedHarmonicLeaf F C.h al) (closedHarmonicLeaf F C.h ar)∧
      Disjoint (closedHarmonicLeaf F' C'.h bl) (closedHarmonicLeaf F' C'.h br)∧
      Disjoint (closedHarmonicLeaf F C.h al) (closedHarmonicLeaf F' C'.h bl)∧
      Disjoint (closedHarmonicLeaf F C.h al) (closedHarmonicLeaf F' C'.h br)∧
      Disjoint (closedHarmonicLeaf F C.h ar) (closedHarmonicLeaf F' C'.h bl)∧
      Disjoint (closedHarmonicLeaf F C.h ar) (closedHarmonicLeaf F' C'.h br):=by
  have hM:volume Al=volume Ar:=actual_equal_width_equal_mass C Al Ar hAl hAr hAlm hArm (hAlW.trans hArW.symm)
  have hBoth(y:ℝ)(h:volume (annularClosedHits F C.h F' C'.h (Al∪Ar) y)<volume (Al∪Ar)/4):
      volume (annularClosedHits F C.h F' C'.h Al y)<(1/2:ℝ≥0∞)*volume Al∧
      volume (annularClosedHits F C.h F' C'.h Ar y)<(1/2:ℝ≥0∞)*volume Ar:=by
    have hUnion:volume (Al∪Ar)=volume Al+volume Ar:=measure_union hAD hArm
    have hEq:volume (Al∪Ar)/4=(1/2:ℝ≥0∞)*volume Al:=by
      rw [hUnion,←hM,←two_mul,div_eq_mul_inv,mul_comm,←mul_assoc]
      have hc:(4:ℝ≥0∞)⁻¹*2=(2:ℝ≥0∞)⁻¹:=by
        apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (by norm_num)) (by simp)).1
        rw [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_inv]
        norm_num
      rw [hc,one_div]
    rw [hEq] at h
    have hAL:annularClosedHits F C.h F' C'.h Al y⊆annularClosedHits F C.h F' C'.h (Al∪Ar) y:=fun x hx=>⟨Or.inl hx.1,hx.2⟩
    have hAR:annularClosedHits F C.h F' C'.h Ar y⊆annularClosedHits F C.h F' C'.h (Al∪Ar) y:=fun x hx=>⟨Or.inr hx.1,hx.2⟩
    exact ⟨(measure_mono hAL).trans_lt h, hM ▸ ((measure_mono hAR).trans_lt h)⟩
  obtain ⟨bl,hbl,hblHit⟩:=actual_annular_closed_small_overlap hV D D' hNest hNest' hDis C C' hFc hFE hF'E
    (Al∪Ar) Bl (union_subset hAl hAr) hBl (hAlm.union hArm) hBlm (by rw [hAUW];norm_num) (by rw [hBlW];norm_num)
  obtain ⟨br,hbr,hbrHit⟩:=actual_annular_closed_small_overlap hV D D' hNest hNest' hDis C C' hFc hFE hF'E
    (Al∪Ar) Br (union_subset hAl hAr) hBr (hAlm.union hArm) hBrm (by rw [hAUW];norm_num) (by rw [hBrW];norm_num)
  obtain ⟨al,hal,halbl,halbr⟩:=avoid_two_actual_closed_leaves F C.h F' C'.h Al bl br (hBoth bl hblHit).1 (hBoth br hbrHit).1
  obtain ⟨ar,har,harbl,harbr⟩:=avoid_two_actual_closed_leaves F C.h F' C'.h Ar bl br (hBoth bl hblHit).2 (hBoth br hbrHit).2
  obtain ⟨_,_,hFib⟩:=actual_closed_chart_properties hV D hNest C hFc hFE
  obtain ⟨_,_,hFib'⟩:=actual_closed_chart_properties hV D' hNest' C' hF'c hF'E
  have ha:al≠ar:=fun h=>disjoint_left.1 hAD hal (h.symm ▸ har)
  have hb:bl≠br:=fun h=>disjoint_left.1 hBD hbl (h.symm ▸ hbr)
  exact ⟨al,hal,ar,har,bl,hbl,br,hbr,actual_closed_leaves_disjoint hFib (hAl hal) (hAr har) ha,
    actual_closed_leaves_disjoint hFib' (hBl hbl) (hBr hbr) hb,halbl,halbr,harbl,harbr⟩

end GeneralMultibrot.ActualFourClosedBufferLeaves
