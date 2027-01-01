/-
Private general-degree Multibrot. Exact H4′ middle metric adapter.
The full actual class lift may fail injectivity outside its
width-one central core. The physical embedded rectangle used by
the overlapping series law is this very same core; the actual
middle subcurve may move outside and reenter it.
-/
module
public import GeneralMultibrot.ActualDLSeriesTail
public import GeneralMultibrot.ActualFullLiftTrimMetric
public import GeneralMultibrot.ActualAffineSmoothSubcurve

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.ActualDLSeriesMetric
open GeneralMultibrot.ActualSmoothSubsegmentLength
noncomputable section
namespace GeneralMultibrot.ActualDLExactMiddleCore
set_option maxHeartbeats 2500000
local notation "Ipar" => Ioo (0:ℝ) 1

def centralDomain (B:ℝ):Set ℂ:=Ioo (1:ℝ) (B-1) ×ℂ Ioo (0:ℝ) 1

lemma centralDomain_open (B:ℝ):IsOpen (centralDomain B):=isOpen_Ioo.reProdIm isOpen_Ioo

lemma centralDomain_sub (B:ℝ):centralDomain B⊆Bx B:=by
  intro z hz
  exact ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,hz.2⟩

lemma central_shift_maps (B:ℝ):MapsTo (fun w:ℂ=>w+1) (Bx (B-2)) (centralDomain B):=by
  intro z hz
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp only [add_re,one_re];linarith [hz.1.1]
  · simp only [add_re,one_re];linarith [hz.1.2]
  · simpa using hz.2

lemma central_shift_back (B:ℝ):MapsTo (fun z:ℂ=>z-1) (centralDomain B) (Bx (B-2)):=by
  intro z hz
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp only [sub_re,one_re];linarith [hz.1.1]
  · simp only [sub_re,one_re];linarith [hz.1.2]
  · simpa using hz.2

/-- The actual selected core has the series-law's literal
embedded rectangular chart of width B−2. Its conformal inverse
is the exact horizontal translation of the given actual full
lift, not another independently selected sheet. -/
theorem actual_core_physical_rect {B:ℝ}(hB:2<B){L:ℂ→ℂ}
    (Ld:DifferentiableOn ℂ L (Bx B))(Li:InjOn L (centralDomain B)):
    ∃ U Q q,U=L '' centralDomain B∧PhysicalRect (B-2) U Q q∧
      (∀w∈Bx (B-2),q w=L (w+1)):=by
  let q:ℂ→ℂ:=fun w=>L (w+1)
  let W:=Bx (B-2)
  have hW:IsOpen W:=isOpen_Bx _
  have qd:DifferentiableOn ℂ q W:=Ld.comp (by fun_prop) (fun w hw=>centralDomain_sub B (central_shift_maps B hw))
  have qi:InjOn q W:=fun z hz w hw he=>add_right_cancel (Li (central_shift_maps B hz) (central_shift_maps B hw) he)
  let U:=q '' W
  let Q:=invFunOn q W
  have hU:IsOpen U:=TauCeti.isOpen_image_of_differentiableOn_of_injOn hW qd qi
  have Qd:DifferentiableOn ℂ Q U:=DifferentiableOn.invFunOn qd hW qi
  have hLeft:∀z∈W,Q (q z)=z:=fun z hz=>qi.leftInvOn_invFunOn hz
  have hQm:MapsTo Q U W:=by
    rintro x ⟨y,hy,rfl⟩
    rw [hLeft _ hy];exact hy
  have hRight:∀x∈U,q (Q x)=x:=by rintro x ⟨z,hz,rfl⟩;rw [hLeft z hz]
  have hEq:U=L '' centralDomain B:=by
    ext x;constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z+1,central_shift_maps B hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      refine ⟨z-1,central_shift_back B hz,?_⟩
      change L (z-1+1)=L z;rw [sub_add_cancel]
  exact ⟨U,Q,q,hEq,⟨by linarith,hU,Qd,qd,hQm,fun w hw=>mem_image_of_mem q hw,hRight,hLeft⟩,fun _ _=>rfl⟩

/-- Exact physical series metric comparison on the SAME core,
for actual middle coordinate paths through the full chart. -/
theorem actual_same_core_metric_dominates {B:ℝ}{L Q q:ℂ→ℂ}{U:Set ℂ}
    (Ld:DifferentiableOn ℂ L (Bx B))(H:PhysicalRect (B-2) U Q q)
    (hCore:∀w∈Bx (B-2),q w=L (w+1))
    {u g:ℝ→ℂ}(ud:DifferentiableOn ℝ u Ipar)(gd:DifferentiableOn ℝ g Ipar)
    (um:MapsTo u Ipar (Bx B))(hRel:∀t∈Ipar,g t=L (u t)):
    length (smoothCurve u ud.continuousOn) (flatMetric (centralDomain B))≤
      length (smoothCurve g gd.continuousOn) (rectMetric U Q (B-2)):=by
  let Z:=centralDomain B
  have hZ:IsOpen Z:=centralDomain_open B
  have hQleft(z:ℂ)(hz:z∈Z):Q (L z)=z-1:=by
    have hw:=central_shift_back B hz
    rw [←H.right (z-1) hw,hCore _ hw,sub_add_cancel]
  have hLU(z:ℂ)(hz:z∈Z):L z∈U:=by
    have hw:=central_shift_back B hz
    have h:=H.qm hw
    rw [hCore _ hw,sub_add_cancel] at h
    exact h
  have hFlat:Measurable (flatMetric (centralDomain B)):=measurable_one.indicator hZ.measurableSet
  rw [actual_smooth_length_integral ud hFlat,
    actual_smooth_length_integral gd (rectMetric_meas H)]
  refine setLIntegral_mono' measurableSet_Ioo fun t ht=>?_
  by_cases hz:u t∈Z
  · have hgU:g t∈U:=by rw [hRel t ht];exact hLU _ hz
    have hQu:Q (g t)=u t-1:=by rw [hRel t ht,hQleft _ hz]
    have hNear:(fun s:ℝ=>u s-1)=ᶠ[𝓝 t] Q∘g:=by
      filter_upwards [isOpen_Ioo.mem_nhds ht,
        (ud.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht)).tendsto.eventually (hZ.mem_nhds hz)] with s hs hsZ
      change u s-1=Q (g s)
      rw [hRel s hs,hQleft _ hsZ]
    have hdQ:HasDerivAt (Q∘g) (deriv g t*deriv Q (g t)) t:=
      ((H.Qd.differentiableAt (H.op.mem_nhds hgU)).hasDerivAt.scomp t
        (gd.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt)
    have hdU:HasDerivAt (fun s:ℝ=>u s-1) (deriv u t) t:=
      (ud.differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt.sub_const _
    have hd:deriv u t=deriv g t*deriv Q (g t):=hdU.deriv.symm.trans (hdQ.congr_of_eventuallyEq hNear).deriv
    rw [rectMetric_on H hgU,hd,enorm_mul]
    simp [flatMetric,Z,hz]
  · simp [flatMetric,Z,hz]

/-- The actual middle subcurve after the earlier split contributes
at least one unit in the SAME embedded core metric, even if it
exits and re-enters the core. The coordinate path is allowed to
range over the entire lifted marked class rectangle. -/
theorem actual_middle_after_split_length {B:ℝ}(hB:5<B){L Q q:ℂ→ℂ}{U:Set ℂ}
    (Ld:DifferentiableOn ℂ L (Bx B))(H:PhysicalRect (B-2) U Q q)
    (hCore:∀w∈Bx (B-2),q w=L (w+1))
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar){s a b:ℝ}
    (hs:0≤s)(hsa:s≤a)(hab:a<b)(hb:b≤1)
    {u:ℝ→ℂ}(ud:DifferentiableOn ℝ u Ipar)(um:MapsTo u Ipar (Bx B))
    (hRel:∀t∈Ipar,g (a+t*(b-a))=L (u t))
    (hbot:∀t>0,∃y∈Ipar,(u y).im<t)(htop:∀t<1,∃y∈Ipar,t<(u y).im)
    (hLend:∀t<2,∃y∈Ipar,t<(u y).re)(hRend:∀t>B-2,∃y∈Ipar,(u y).re<t):
    1≤∫⁻ t in Ioo s 1,‖deriv g t‖ₑ*rectMetric U Q (B-2) (g t):=by
  obtain ⟨sd,hLen⟩:=actual_smooth_subsegment_length gd (hs.trans hsa) hab hb (rectMetric_meas H)
  have hU:=actual_central_end_trim hB ud um hbot htop hLend hRend
  have hL:=actual_same_core_metric_dominates Ld H hCore ud sd um hRel
  rw [hLen] at hL
  exact hU.trans (hL.trans (lintegral_mono_set (Ioo_subset_Ioo hsa hb)))

/-- Construct exactly the generalized series path from actual
H4′ full class coordinates, an actual earlier affine subarc, and
the physical split outside the true selected core. -/
theorem actual_series_path_from_full_middle {B:ℝ}(hB:5<B){L Q q:ℂ→ℂ}{U:Set ℂ}
    (Ld:DifferentiableOn ℂ L (Bx B))(H:PhysicalRect (B-2) U Q q)
    (hCore:∀w∈Bx (B-2),q w=L (w+1))
    {Γ:Set (Curve Ipar ℂ)}{g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar){s a b:ℝ}
    (hs:s∈Ipar)(hOut:g s∉U)(hsa:s≤a)(hab:a<b)(hb:b≤1)
    (hEarlier:∃a' b':ℝ,0≤a'∧a'<b'∧b'≤s∧
        ∃ld:DifferentiableOn ℝ (fun t:ℝ=>g (a'+t*(b'-a'))) Ipar,
          smoothCurve (fun t:ℝ=>g (a'+t*(b'-a'))) ld.continuousOn∈Γ)
    {u:ℝ→ℂ}(ud:DifferentiableOn ℝ u Ipar)(um:MapsTo u Ipar (Bx B))
    (hRel:∀t∈Ipar,g (a+t*(b-a))=L (u t))
    (hbot:∀t>0,∃y∈Ipar,(u y).im<t)(htop:∀t<1,∃y∈Ipar,t<(u y).im)
    (hLend:∀t<2,∃y∈Ipar,t<(u y).re)(hRend:∀t>B-2,∃y∈Ipar,(u y).re<t):
    SeriesMetricPath Γ U Q (B-2) (smoothCurve g gd.continuousOn):=
  ⟨g,gd,rfl,s,hs,hOut,hEarlier,
    actual_middle_after_split_length hB Ld H hCore gd hs.1.le hsa hab hb ud um hRel hbot htop hLend hRend⟩

end GeneralMultibrot.ActualDLExactMiddleCore
