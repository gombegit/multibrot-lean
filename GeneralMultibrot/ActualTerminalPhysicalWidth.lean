/- Actual width comparison of literal selected harmonic terminals:
every true selected whole leaf contains its genuine terminal, and
every genuine terminal crossing a physical collar contains a real
proper annular crossing. Neither a width assignment to little
rectangles nor existence of an optimizing metric is needed. -/
module
public import GeneralMultibrot.ActualTerminalSupportPlane
public import GeneralMultibrot.ActualPhysicalCrossingSubsegment
public import GeneralMultibrot.ActualSupportedWidthPacking
public import GeneralMultibrot.ActualPlanarMeasuredRouteCells

@[expose] public section
noncomputable section
open Set Filter Topology Function MeasureTheory Complex
open scoped ENNReal
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualTerminalSupportPlane (terminalLeaf terminalFamily terminal_leaf_geometry)
open GeneralMultibrot.ActualPhysicalAnnularWidth
open GeneralMultibrot.ActualMeasuredAnnularLeaves GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualPlanarMeasuredRouteCells GeneralMultibrot.ActualSmoothSubsegmentLength
open GeneralMultibrot.ActualSupportedWidthPacking GeneralMultibrot.ActualPhysicalCrossingSubsegment
open GeneralMultibrot.ActualAnnularTransverseOverlap GeneralMultibrot.ActualClosedHarmonicStrip
open GeneralMultibrot.ActualMeasuredVerticalWidth GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualPlanarHarmonicSys (closedLeaf)
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
namespace GeneralMultibrot.ActualTerminalPhysicalWidth
set_option maxHeartbeats 8000000

variable {Isl:Type} {A:Arch ℂ Isl}

/-- For every literal measured leaf in the core, its actual terminal
curve is a smooth affine subsegment and is shorter for every physical
test metric. -/
theorem actual_full_measured_leaf_overflows_terminal (Z:Sys A Λ)
    {V K:Set ℂ} (C:RingCoordinates V K) {F:ℂ→ℂ}
    (hFE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h)) (hγ:∀x t,Z.γ x t=closedLeaf F C.h x t)
    (hDom:∀x,Z.dom x=Icc 0 C.h) (hEnds:∀x,Z.c x 0=0)
    (E:Set Λ) {j:ℕ} (hj:1≤j) (hHit:∀x∈E,Z.Hits x j)
    {g:Curve Ipar ℂ} (hg:g∈measuredLeaves C (physicalAngles E))
    {ρ:ℂ→ℝ≥0∞} (hρ:Measurable ρ):
    ∃δ∈terminalFamily Z C E j,length δ ρ≤length g ρ:=by
  obtain ⟨a,ha,rfl⟩:=hg
  obtain ⟨x,hx,he⟩:=ha
  subst a
  have hH:=hHit x hx.1
  let p:=Z.c x (Z.M x j-1)
  let q:=Z.d x (Z.M x j-1)
  have hpq:p<q:=(hH.last hj).1
  have hSub:Icc p q⊆Icc (0:ℝ) C.h:=by rw [←hDom x];exact (hH.last hj).2.trans (Z.sub x j hj hH)
  have hp:0≤p:=(hSub ⟨le_rfl,hpq.le⟩).1
  have hq:q≤C.h:=(hSub ⟨hpq.le,le_rfl⟩).2
  have hh:=C.chart.af.h_pos
  obtain ⟨sd,hLen⟩:=actual_smooth_subsegment_overflows (measuredLeaf_differentiable C x)
    (p:=p/C.h) (q:=q/C.h) (div_nonneg hp hh.le) ((div_lt_div_iff_of_pos_right hh).2 hpq) ((div_le_one hh).2 hq) hρ
  have hEq:EqOn (fun t:ℝ=>measuredLeaf C x (p/C.h+t*(q/C.h-p/C.h))) (terminalLeaf Z C j x) Ipar:=by
    intro t ht
    have he:p/C.h+t*(q/C.h-p/C.h)=(p+t*(q-p))/C.h:=by ring
    change measuredLeaf C x (p/C.h+t*(q/C.h-p/C.h))=measuredLeaf C x ((p+t*(q-p))/C.h)
    rw [he]
  let td: DifferentiableOn ℝ (terminalLeaf Z C j x) Ipar:=(terminal_leaf_geometry Z C hFE hγ hDom hEnds hj hH).1
  have he: smoothCurve _ sd.continuousOn=smoothCurve (terminalLeaf Z C j x) td.continuousOn:=
    GeneralMultibrot.CanonicalIdeal.smoothCurve_eqOn hEq
  refine ⟨smoothCurve (terminalLeaf Z C j x) td.continuousOn,⟨x,hx.1,td,rfl⟩,?_⟩
  rwa [he] at hLen

/-- Actual selected terminal family width is at least the width of
the whole measured core (overflow through actual terminal paths). -/
theorem actual_core_width_le_terminal_width (Z:Sys A Λ)
    {V K:Set ℂ} (C:RingCoordinates V K) {F:ℂ→ℂ}
    (hFE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h)) (hγ:∀x t,Z.γ x t=closedLeaf F C.h x t)
    (hDom:∀x,Z.dom x=Icc 0 C.h) (hEnds:∀x,Z.c x 0=0)
    (E:Set Λ) {j:ℕ} (hj:1≤j) (hHit:∀x∈E,Z.Hits x j):
    width volume (measuredLeaves C (physicalAngles E))≤width volume (terminalFamily Z C E j):=
  actual_width_mono_overflow _ _ (fun g hg ρ hρ=>actual_full_measured_leaf_overflows_terminal Z C hFE hγ hDom hEnds E hj hHit hg hρ)

/-- Genuine selected terminal has an entire proper physical crossing
of the specified annulus when its two actual endpoint labels lie
outside the outer disk and in its inner compact set, respectively. -/
theorem actual_terminal_overflows_physical_collar (Z:Sys A Λ)
    {V K:Set ℂ} (C:RingCoordinates V K) {F:ℂ→ℂ}
    (hFE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h)) (hγ:∀x t,Z.γ x t=closedLeaf F C.h x t)
    (hDom:∀x,Z.dom x=Icc 0 C.h) (hEnds:∀x,Z.c x 0=0)
    (E:Set Λ) {j:ℕ} (hj:1≤j) (hHit:∀x∈E,Z.Hits x j)
    {U K':Set ℂ} (hU:IsOpen U) (hK:IsClosed K') (hNest:K'⊆U)
    (hStart:∀x∈E,Z.γ x (Z.c x (Z.M x j-1))∉U)
    (hEnd:∀x∈E,Z.γ x (Z.d x (Z.M x j-1))∈K')
    {g:Curve Ipar ℂ} (hg:g∈terminalFamily Z C E j)
    {ρ:ℂ→ℝ≥0∞} (hρ:Measurable ρ):
    ∃δ∈physicalCross U K',length δ ρ≤length g ρ:=by
  obtain ⟨x,hx,gd,rfl⟩:=hg
  have hH:=hHit x hx
  let p:=Z.c x (Z.M x j-1)
  let q:=Z.d x (Z.M x j-1)
  let τ:ℝ→ℝ:=fun t=>p+t*(q-p)
  let g':ℝ→ℂ:=Z.γ x∘τ
  have hpq:p<q:=(hH.last hj).1
  have hMap:MapsTo τ (Icc (0:ℝ) 1) (Icc p q):=by
    intro t ht;exact ⟨by dsimp [τ];nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hpq.le)],
      by dsimp [τ];nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hpq.le)]⟩
  have hτc:Continuous τ:=by unfold τ;fun_prop
  have gc':ContinuousOn g' (Icc (0:ℝ) 1):=((hH.wk hj).cont.mono (hH.last hj).2).comp hτc.continuousOn hMap
  have hEq:EqOn (terminalLeaf Z C j x) g' Ipar:=(terminal_leaf_geometry Z C hFE hγ hDom hEnds hj hH).2
  have gd':DifferentiableOn ℝ g' Ipar:=gd.congr (fun t ht=>(hEq ht).symm)
  have hCur:smoothCurve (terminalLeaf Z C j x) gd.continuousOn=smoothCurve g' gd'.continuousOn:=
    GeneralMultibrot.CanonicalIdeal.smoothCurve_eqOn hEq
  have h0:g' 0∉U:=by simpa [g',τ] using hStart x hx
  have h1:g' 1∈K':=by simpa [g',τ,show p+1*(q-p)=q by ring] using hEnd x hx
  rw [hCur]
  exact actual_path_contains_physical_crossing hU hK hNest gc' gd' h0 h1 hρ

end GeneralMultibrot.ActualTerminalPhysicalWidth
