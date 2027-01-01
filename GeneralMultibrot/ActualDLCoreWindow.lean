/-
Private general-degree Multibrot. An actual smooth curve crossing
a true conformal width-one window contributes one unit of the
actual pulled-back flat metric, even if the larger curve leaves
and re-enters the window. Two disjoint crossing intervals give two.
-/
module
public import GeneralMultibrot.ActualDLSeries

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualSmoothSubsegmentLength
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.ActualDLSeriesMetric
noncomputable section
namespace GeneralMultibrot.ActualDLCoreWindow
set_option maxHeartbeats 1800000

def window (a:ℝ):Set ℂ:=Ioo a (a+1) ×ℂ Ioo (0:ℝ) 1

lemma window_open (a:ℝ):IsOpen (window a):=isOpen_Ioo.reProdIm isOpen_Ioo

variable {K:ℝ}{U:Set ℂ}{Q q:ℂ→ℂ}

/-- The actual normalized subarc traverses the true coordinate
window from opposite sides (either orientation). -/
theorem actual_window_crossing (H:PhysicalRect K U Q q)
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U)
    {a r t:ℝ}(hr:r∈Ipar)(ht:t∈Ipar)(hrt:r<t)
    (hEnds:((Q (g r)).re≤a∧a+1≤(Q (g t)).re)∨
      ((Q (g t)).re≤a∧a+1≤(Q (g r)).re)):
    1≤∫⁻s in Ioo r t,‖deriv g s‖ₑ*pulledFlatMetric U (window a) Q (g s):=by
  let Z:=window a
  let ρ:=pulledFlatMetric U Z Q
  have hρ:Measurable ρ:=pulledFlatMetric_measurable H.op (window_open a) H.Qd
  obtain ⟨sd,hL⟩:=actual_smooth_subsegment_length gd hr.1.le hrt ht.2.le hρ
  let τ:ℝ→ℝ:=fun s=>r+s*(t-r)
  let f:=g∘τ
  have hτ:τ '' Ipar=Ioo r t:=actual_affine_interval_image hrt
  have hm:MapsTo f Ipar U:=fun s hs=>gm (by
    have h:τ s∈Ioo r t:=hτ ▸ mem_image_of_mem τ hs
    exact ⟨hr.1.trans h.1,h.2.trans ht.2⟩)
  let G:=Q∘f
  have Gd:DifferentiableOn ℝ G Ipar:=(H.Qd.restrictScalars ℝ).comp sd hm
  rw [←hL]
  change 1≤length (smoothCurve f sd.continuousOn) (pulledFlatMetric U Z Q)
  rw [actual_pulled_flat_length H.op (window_open a) H.Qd (g:=f) sd hm]
  apply unit_of_coordinate Gd (window_open a).measurableSet reCLM abs_re_le_norm (a:=a)
  intro x hx
  have hsub:Icc r t⊆Ipar:=fun s hs=>⟨hr.1.trans_le hs.1,hs.2.trans_lt ht.2⟩
  have hC:ContinuousOn (fun s=>(Q (g s)).re) (Icc r t):=
    continuous_re.comp_continuousOn (H.Qd.continuousOn.comp (gd.continuousOn.mono hsub) (gm.mono_left hsub))
  have hrC:r∈Icc r t:=⟨le_rfl,hrt.le⟩
  have htC:t∈Icc r t:=⟨hrt.le,le_rfl⟩
  obtain ⟨v,hv,he⟩:∃v∈Icc r t,(Q (g v)).re=x:=by
    rcases hEnds with h|h
    · exact isPreconnected_Icc.intermediate_value hrC htC hC ⟨h.1.trans hx.1.le,hx.2.le.trans h.2⟩
    · exact isPreconnected_Icc.intermediate_value htC hrC hC ⟨h.1.trans hx.1.le,hx.2.le.trans h.2⟩
  have hv₀:v≠r:=by
    intro e;rw [e] at he
    rcases hEnds with h|h <;> linarith [h.1,h.2,hx.1,hx.2]
  have hv₁:v≠t:=by
    intro e;rw [e] at he
    rcases hEnds with h|h <;> linarith [h.1,h.2,hx.1,hx.2]
  have hvO:v∈Ioo r t:=⟨lt_of_le_of_ne hv.1 (Ne.symm hv₀),lt_of_le_of_ne hv.2 hv₁⟩
  obtain ⟨w,hw,hwV⟩:=show v∈τ '' Ipar from hτ.symm ▸ hvO
  have hRe:(G w).re=x:=by change (Q (g (τ w))).re=x;rw [hwV];exact he
  have hZ:G w∈Z:=by
    refine ⟨?_,(H.Qm (hm hw)).2⟩
    change (G w).re∈Ioo a (a+1)
    rw [hRe];exact hx
  exact ⟨w,⟨hw,hZ⟩,hRe⟩

/-- Two disjoint true time intervals traverse the width-one window,
hence the complete actual curve has at least two units of its
pulled-back metric. -/
theorem actual_double_window_crossing (H:PhysicalRect K U Q q)
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar U)
    {a r t s:ℝ}(hr:r∈Ipar)(ht:t∈Ipar)(hs:s∈Ipar)(hrt:r<t)(hts:t<s)
    (hR:(Q (g r)).re≤a)(hT:a+1≤(Q (g t)).re)(hS:(Q (g s)).re≤a):
    2≤length (smoothCurve g gd.continuousOn) (pulledFlatMetric U (window a) Q):=by
  have h1:=actual_window_crossing H gd gm hr ht hrt (Or.inl ⟨hR,hT⟩)
  have h2:=actual_window_crossing H gd gm ht hs hts (Or.inr ⟨hS,hT⟩)
  have hm:=pulledFlatMetric_measurable H.op (window_open a) H.Qd
  rw [actual_smooth_length_integral gd hm]
  have hd:Disjoint (Ioo r t) (Ioo t s):=disjoint_left.mpr fun w hw hw'=>lt_asymm hw.2 hw'.1
  rw [show (2:ℝ≥0∞)=1+1 by norm_num]
  refine (add_le_add h1 h2).trans ?_
  rw [←lintegral_union measurableSet_Ioo hd]
  exact lintegral_mono_set (union_subset (Ioo_subset_Ioo hr.1.le ht.2.le) (Ioo_subset_Ioo ht.1.le hs.2.le))

end GeneralMultibrot.ActualDLCoreWindow
