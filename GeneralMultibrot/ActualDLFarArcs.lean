/-
Private general-degree Multibrot, DL-waves §1 Lemmas 1–2.
An actual smooth proper path joining a unit real interval of a strip
to a point at least one unit away has unit length in a fixed area-3
window. Actual conformal affine normalization and W3 then give the
uniform width ≤3 for arbitrary scales and genuine physical strip
projections, with no finite-sheet penalty. The reflected orientation
is also handled by true arclength reversal.
-/
module
public import GeneralMultibrot.SmoothPhysicalOverflow
public import GeneralMultibrot.ActualSmoothSubsegmentLength
public import GeneralMultibrot.TauCeti.Topology.Order.ExtendIoo

@[expose] public section
open Set Filter Topology Complex Function Metric MeasureTheory
open scoped ENNReal Real
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualSmoothSubsegmentLength
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal (strip_vol)
noncomputable section
namespace GeneralMultibrot.ActualDLFarArcs
set_option maxHeartbeats 2500000

abbrev Ipar:=Ioo (0:ℝ) 1

def unitFarBox:Set ℂ:=Icc (-1:ℝ) 2 ×ℂ Ioo (0:ℝ) 1
lemma unitFarBox_meas:MeasurableSet unitFarBox:=by
  change MeasurableSet ((re ⁻¹' Icc (-1:ℝ) 2)∩(im ⁻¹' Ioo (0:ℝ) 1))
  exact (measurableSet_Icc.preimage continuous_re.measurable).inter (measurableSet_Ioo.preimage continuous_im.measurable)
lemma unitFarBox_area:volume unitFarBox=3:=by
  unfold unitFarBox
  rw [strip_vol measurableSet_Icc,Real.volume_Icc]
  norm_num

/-- Unit actual far-arc metric. Complete the path only at its two
specified true ideal limits, and stop at the first exit of the
unit square about the starting ordinary real mark. A full unit real
or imaginary coordinate interval is covered in the fixed area-3
window, so the arclength lower bound follows from the actual 1D
area formula. No boundary extension of a conformal map is used. -/
theorem actual_unit_far_arc_length {h:ℝ}{g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    (gm:MapsTo g Ipar (S h)){x y:ℝ}(hx:x∈Icc (0:ℝ) 1)(hfar:1≤|y-x|)
    (h0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))
    (h1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ))):
    1≤length (smoothCurve g gd.continuousOn) (flatMetric unitFarBox):=by
  let G:=TauCeti.extendIoo (0:ℝ) 1 (x:ℂ) (y:ℂ) g
  have Gc:ContinuousOn G (Icc (0:ℝ) 1):=TauCeti.continuousOn_Icc_extendIoo gd.continuousOn h0 h1
  have G0:G 0=(x:ℂ):=TauCeti.extendIoo_apply_of_le_left le_rfl
  have G1:G 1=(y:ℂ):=TauCeti.extendIoo_apply_of_left_lt_of_right_le one_pos le_rfl
  have Ge(t:ℝ)(ht:t∈Ipar):G t=g t:=TauCeti.extendIoo_apply_of_mem_Ioo ht
  let q:ℝ→ℝ:=fun t=>max |(G t).re-x| (G t).im
  have qc:ContinuousOn q (Icc (0:ℝ) 1):=
    continuous_max.comp_continuousOn (((continuous_re.comp_continuousOn Gc).sub continuousOn_const).abs.prodMk (continuous_im.comp_continuousOn Gc))
  have q0:q 0=0:=by simp [q,G0]
  have q1:1≤q 1:=by
    rw [show q 1=max |y-x| 0 by simp [q,G1]]
    exact hfar.trans (le_max_left _ _)
  let A:=Icc (0:ℝ) 1∩q ⁻¹' Ici 1
  have hAc:IsCompact A:=isCompact_Icc.of_isClosed_subset (qc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨u,hu,hMin⟩:=hAc.exists_isLeast (show A.Nonempty from ⟨1,⟨⟨zero_le_one,le_rfl⟩,q1⟩⟩)
  have huQ:1≤q u:=hu.2
  have hu0:0<u:=by
    by_contra! h
    have he:u=0:=le_antisymm h hu.1.1
    rw [he,q0] at huQ
    norm_num at huQ
  have hu1:u≤1:=hu.1.2
  have hSmall:Icc (0:ℝ) u⊆Icc 0 1:=fun t ht=>⟨ht.1,ht.2.trans hu1⟩
  have hBox(t:ℝ)(ht:t∈Ioo (0:ℝ) u):g t∈unitFarBox:=by
    have hqt:q t<1:=by
      by_contra! h
      exact (not_le_of_gt ht.2) (hMin ⟨⟨ht.1.le,ht.2.le.trans hu1⟩,h⟩)
    have htI:t∈Ipar:=⟨ht.1,ht.2.trans_le hu1⟩
    have hP:=max_lt_iff.mp hqt
    change |(G t).re-x|<1∧(G t).im<1 at hP
    rw [Ge t htI] at hP
    have hAbs:=abs_lt.mp hP.1
    exact ⟨⟨by linarith [hx.1,hAbs.1],by linarith [hx.2,hAbs.2]⟩,⟨(gm htI).1,hP.2⟩⟩
  have key (φ:ℂ→L[ℝ] ℝ){a:ℝ}
      (hEnds:(φ (G 0)≤a∧a+1≤φ (G u))∨(φ (G u)≤a∧a+1≤φ (G 0))):
      Ioo a (a+1)⊆(φ∘g) '' (Ipar∩g ⁻¹'unitFarBox):=by
    intro v hv
    have hCont:ContinuousOn (φ∘G) (Icc (0:ℝ) u):=φ.continuous.comp_continuousOn (Gc.mono hSmall)
    have h₀:(0:ℝ)∈Icc 0 u:=⟨le_rfl,hu0.le⟩
    have hU:u∈Icc 0 u:=⟨hu0.le,le_rfl⟩
    obtain ⟨w,hw,he⟩ : ∃ w∈Icc (0:ℝ) u,(φ∘G) w=v:=by
      rcases hEnds with h|h
      · exact isPreconnected_Icc.intermediate_value h₀ hU hCont ⟨h.1.trans hv.1.le,hv.2.le.trans h.2⟩
      · exact isPreconnected_Icc.intermediate_value hU h₀ hCont ⟨h.1.trans hv.1.le,hv.2.le.trans h.2⟩
    change φ (G w)=v at he
    have hw0:w≠0:=by
      intro hw0;rw [hw0] at he
      rcases hEnds with h|h <;> linarith [h.1,h.2,hv.1,hv.2]
    have hwu:w≠u:=by
      intro hwu;rw [hwu] at he
      rcases hEnds with h|h <;> linarith [h.1,h.2,hv.1,hv.2]
    have hwT:w∈Ioo (0:ℝ) u:=⟨lt_of_le_of_ne hw.1 hw0.symm,lt_of_le_of_ne hw.2 hwu⟩
    have hwI:w∈Ipar:=⟨hwT.1,hwT.2.trans_le hu1⟩
    refine ⟨w,⟨hwI,hBox w hwT⟩,?_⟩
    simpa [Function.comp_apply,Ge w hwI] using he
  change 1≤max |(G u).re-x| (G u).im at huQ
  rcases le_max_iff.mp huQ with hR|hI
  · rcases le_or_gt x (G u).re with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hR
      apply unit_of_coordinate gd unitFarBox_meas reCLM (fun z=>abs_re_le_norm z) (a:=x)
      apply key
      left
      change (G 0).re≤x∧x+1≤(G u).re
      rw [G0,ofReal_re]
      exact ⟨le_rfl,by linarith⟩
    · rw [abs_of_neg (sub_neg.mpr h)] at hR
      apply unit_of_coordinate gd unitFarBox_meas reCLM (fun z=>abs_re_le_norm z) (a:=x-1)
      apply key
      right
      change (G u).re≤x-1∧x-1+1≤(G 0).re
      rw [G0,ofReal_re]
      exact ⟨by linarith,by linarith⟩
  · apply unit_of_coordinate gd unitFarBox_meas imCLM (fun z=>abs_im_le_norm z) (a:=0)
    apply key
    left
    change (G 0).im≤0∧0+1≤(G u).im
    rw [G0,ofReal_im]
    exact ⟨le_rfl,by simpa using hI⟩

/-- Reversing the physical traversal has exactly the needed arclength
comparison and the actual opposite one-sided endpoint limits. -/
theorem actual_unit_far_arc_length_rev {h:ℝ}{g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    (gm:MapsTo g Ipar (S h)){x y:ℝ}(hx:x∈Icc (0:ℝ) 1)(hfar:1≤|y-x|)
    (h0:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (y:ℂ)))
    (h1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (x:ℂ))):
    1≤length (smoothCurve g gd.continuousOn) (flatMetric unitFarBox):=by
  let τ:ℝ→ℝ:=fun t=>1+t*(0-1)
  have τc:Continuous τ:=by unfold τ;fun_prop
  have τm:MapsTo τ Ipar Ipar:=by intro t ht;dsimp [τ];exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have τ0:Tendsto τ (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [τ] using (τc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      exact (τm ht).2
  have τ1:Tendsto τ (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [τ] using (τc.continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact (τm ht).1
  obtain ⟨sd,hLen⟩:=actual_smooth_reverse_subsegment_overflows gd (p:=0) (q:=1) le_rfl one_pos le_rfl
    (measurable_one.indicator unitFarBox_meas : Measurable (flatMetric unitFarBox))
  exact (actual_unit_far_arc_length sd (gm.comp τm) hx hfar (h1.comp τ0) (h0.comp τ1)).trans hLen

/-- Actual smooth far-arc family in a physical strip projection. The
source strip can be universal/infinite sheet; no sheet factor enters
because the unit metric is pushed by the genuine checked W3 theorem. -/
theorem actual_physical_far_arc_width {h r x₀:ℝ}(hr:0<r){P:ℂ→ℂ}
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar (S h)),
      γ=smoothCurve (P∘g) (Pd.continuousOn.comp gd.continuousOn gm)∧
      ∃ x y:ℝ,x∈Icc x₀ (x₀+r)∧r≤|y-x|∧
      ((Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))∧Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)))∨
       (Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (y:ℂ))∧Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (x:ℂ))))):
    width volume Γ≤3:=by
  let A:ℂ→ℂ:=fun z=>(x₀:ℂ)+(r:ℂ)*z
  let Q:=P∘A
  have Am:MapsTo A (S (h/r)) (S h):=by
    intro z hz
    change 0<(A z).im∧(A z).im<h
    have hzi:0<z.im∧z.im<h/r:=hz
    simp only [A,add_im,ofReal_im,mul_im,ofReal_re,zero_mul,add_zero,zero_add]
    exact ⟨mul_pos hr hzi.1,by nlinarith [(lt_div_iff₀ hr).mp hzi.2]⟩
  have Ad:Differentiable ℂ A:=by unfold A;fun_prop
  have Qd:DifferentiableOn ℂ Q (S (h/r)):=Pd.comp Ad.differentiableOn Am
  have Qn:∀z∈S (h/r),deriv Q z≠0:=by
    intro z hz
    have hA:HasDerivAt A (r:ℂ) z:=by unfold A;simpa using ((hasDerivAt_id z).const_mul (r:ℂ)).const_add (x₀:ℂ)
    have hQ:=((Pd.differentiableAt ((isOpen_S h).mem_nhds (Am hz))).hasDerivAt.comp z hA).deriv
    rw [hQ];exact mul_ne_zero (Pn _ (Am hz)) (by exact_mod_cast hr.ne')
  let U:=S (h/r)
  have hU:IsOpen U:=isOpen_S _
  letI:PolishSpace U:=hU.polishSpace
  refine (actual_smooth_overflow_window hU unitFarBox_meas Qd Qn Γ ?_).trans_eq unitFarBox_area
  intro γ hγ
  obtain ⟨g,gd,gm,hγ',x,y,hx,hfar,hEnds⟩:=hΓ γ hγ
  let w:ℝ→ℂ:=fun t=>(g t-(x₀:ℂ))/(r:ℂ)
  have wd:DifferentiableOn ℝ w Ipar:=(gd.sub_const _).div_const _
  have wm:MapsTo w Ipar U:=by
    intro t ht
    change 0<(w t).im∧(w t).im<h/r
    have hg:=gm ht
    simp only [w,div_ofReal_im,sub_im,ofReal_im,sub_zero]
    exact ⟨div_pos hg.1 hr,div_lt_div_of_pos_right hg.2 hr⟩
  have he:P∘g=Q∘w:=by
    funext t
    change P (g t)=P (A (w t))
    congr 1
    dsimp [A,w]
    field_simp [show (r:ℂ)≠0 by exact_mod_cast hr.ne'] <;> ring
  refine ⟨w,wd,wm,?_,?_⟩
  · refine hγ'.trans ?_
    have hc : ∀ (f g : ℝ→ℂ) (hf:ContinuousOn f Ipar)(hg:ContinuousOn g Ipar), f=g→smoothCurve f hf=smoothCurve g hg:=by
      intro f g hf hg e;subst g;rfl
    exact hc _ _ _ _ he
  have hx':(x-x₀)/r∈Icc (0:ℝ) 1:=⟨div_nonneg (sub_nonneg.mpr hx.1) hr.le,(div_le_one hr).mpr (by linarith [hx.2])⟩
  have hfar':1≤|((y-x₀)/r)-((x-x₀)/r)|:=by
    rw [show (y-x₀)/r-(x-x₀)/r=(y-x)/r by rw [←sub_div];ring,abs_div,abs_of_pos hr]
    exact (le_div_iff₀ hr).mpr (by simpa using hfar)
  have hLim {a:ℝ}{l:Filter ℝ}(ha:Tendsto g l (𝓝 (a:ℂ))):
      Tendsto w l (𝓝 (((a-x₀)/r:ℝ):ℂ)):=by
    simpa [w] using (ha.sub_const (x₀:ℂ)).div_const (r:ℂ)
  rcases hEnds with ⟨h0,h1⟩|⟨h0,h1⟩
  · exact actual_unit_far_arc_length wd wm hx' hfar' (hLim h0) (hLim h1)
  · exact actual_unit_far_arc_length_rev wd wm hx' hfar' (hLim h0) (hLim h1)

end GeneralMultibrot.ActualDLFarArcs
