/-
Private general-degree Multibrot. Any actual completed physical
curve landing at a point and later outside a genuine annular
band has an actual open subsegment entirely crossing that band.
The genuine original smooth canonical parametrization carries
at least the band's radial thickness in physical derivative
length. This is the point-capacity-zero metric argument for
AL4.3 cusp endpoint exception mass, independent of cusp topology.
-/
module
public import GeneralMultibrot.CanonicalMeasuredFamily
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.LengthArea

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory unitInterval
open scoped ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.FoliatedRectangleFlow
set_option maxHeartbeats 1800000

/-- Select the first outer radius hit, and the last inner radius
hit before it. Thus the complete intervening open subsegment
lies inside the actual open physical annular band. -/
theorem actual_landed_curve_crosses_band {p:ℂ} (γ:C(I,ℂ))
    (hγ:γ 0=p) {r R:ℝ} (hr:0<r) (hR:r<R)
    {v:I} (hv:v∈Ioo (0:I) 1) (hvR:R≤dist (γ v) p) :
    ∃ a b:I,0<a∧a<b∧b<1∧dist (γ a) p=r∧dist (γ b) p=R∧
      ∀ t∈Ioo a b,r<dist (γ t) p∧dist (γ t) p<R := by
  let f:I→ℝ:=fun t=>dist (γ t) p
  have fc:Continuous f:=γ.continuous.dist continuous_const
  have f0:f 0=0:=by simp [f,hγ]
  let B:Set I:=Icc 0 v∩f⁻¹'{R}
  have hBC:IsCompact B:=isCompact_Icc.inter_right (isClosed_singleton.preimage fc)
  obtain ⟨b₀,hb₀,hbR⟩:=intermediate_value_Icc (show (0:I)≤v from v.2.1)
    fc.continuousOn (show R∈Icc (f 0) (f v) from ⟨by rw [f0];linarith,hvR⟩)
  have hBN:B.Nonempty:=⟨b₀,hb₀,hbR⟩
  obtain ⟨b,hb,hMin⟩:=hBC.exists_isLeast hBN
  have hbR':f b=R:=hb.2
  have hb0:0<b:=lt_of_le_of_ne hb.1.1 (by
    intro e;rw [←e,f0] at hbR';linarith)
  have hb1:b<1:=hb.1.2.trans_lt hv.2
  have hLess(t:I)(ht:t∈Ioo (0:I) b):f t<R := by
    by_contra! h
    obtain ⟨s,hs,he⟩:=intermediate_value_Icc ht.1.le fc.continuousOn
      (show R∈Icc (f 0) (f t) from ⟨by rw [f0];linarith,h⟩)
    have hsB:s∈B:=⟨⟨hs.1,hs.2.trans (ht.2.le.trans hb.1.2)⟩,he⟩
    exact ht.2.not_ge ((hMin hsB).trans hs.2)
  let A:Set I:=Icc 0 b∩f⁻¹'{r}
  have hAC:IsCompact A:=isCompact_Icc.inter_right (isClosed_singleton.preimage fc)
  obtain ⟨a₀,ha₀,har⟩:=intermediate_value_Icc hb0.le fc.continuousOn
    (show r∈Icc (f 0) (f b) from ⟨by rw [f0];exact hr.le,by rw [hbR'];exact hR.le⟩)
  have hAN:A.Nonempty:=⟨a₀,ha₀,har⟩
  obtain ⟨a,ha,hMax⟩:=hAC.exists_isGreatest hAN
  have har':f a=r:=ha.2
  have ha0:0<a:=lt_of_le_of_ne ha.1.1 (by intro e;rw [←e,f0] at har';exact hr.ne' har'.symm)
  have hab:a<b:=lt_of_le_of_ne ha.1.2 (by intro e;rw [e,hbR'] at har';exact hR.ne har'.symm)
  refine ⟨a,b,ha0,hab,hb1,har',hbR',fun t ht=>⟨?_,hLess t ⟨ha0.trans ht.1,ht.2⟩⟩⟩
  by_contra! h
  obtain ⟨s,hs,he⟩:=intermediate_value_Icc ht.2.le fc.continuousOn
    (show r∈Icc (f t) (f b) from ⟨h,by rw [hbR'];exact hR.le⟩)
  have hsA:s∈A:=⟨⟨(ha0.le.trans ht.1.le).trans hs.1,hs.2⟩,he⟩
  exact ht.1.not_ge (hs.1.trans (hMax hsA))


/-- Either true endpoint may be the physical landing point.
For the terminal endpoint reverse the actual compact path only
to select the crossing times, then return to the original
physical parameters. -/
theorem actual_either_landed_path_crosses_band {p u w:ℂ}(γ:Path u w)
    (hEnd:u=p∨w=p) {r R:ℝ}(hr:0<r)(hR:r<R)
    {v:I}(hv:v∈Ioo (0:I) 1)(hvR:R≤dist (γ v) p):
    ∃ a b:I,0<a∧a<b∧b<1∧
      ((dist (γ a) p=r∧dist (γ b) p=R)∨
       (dist (γ a) p=R∧dist (γ b) p=r))∧
      ∀t∈Ioo a b,r<dist (γ t) p∧dist (γ t) p<R := by
  rcases hEnd with he|he
  · obtain ⟨a,b,ha,hab,hb,har,hbR,hBand⟩:=actual_landed_curve_crosses_band
      γ.toContinuousMap (γ.source.trans he) hr hR hv hvR
    exact ⟨a,b,ha,hab,hb,Or.inl ⟨har,hbR⟩,hBand⟩
  · let v':I:=unitInterval.symm v
    have hv':v'∈Ioo (0:I) 1 := by
      change 0<1-(v:ℝ)∧1-(v:ℝ)<1
      exact ⟨sub_pos.mpr hv.2,sub_lt_self _ hv.1⟩
    have hvR':R≤dist (γ.symm v') p:=by simpa [v'] using hvR
    obtain ⟨a,b,ha,hab,hb,har,hbR,hBand⟩:=actual_landed_curve_crosses_band
      γ.symm.toContinuousMap (γ.symm.source.trans he) hr hR hv' hvR'
    refine ⟨unitInterval.symm b,unitInterval.symm a,?_,?_,?_,Or.inr ⟨?_,?_⟩,?_⟩
    · change 0<1-(b:ℝ);exact sub_pos.mpr hb
    · change 1-(b:ℝ)<1-(a:ℝ);exact sub_lt_sub_left (show (a:ℝ)<(b:ℝ) from hab) _
    · change 1-(a:ℝ)<1;exact sub_lt_self _ ha
    · simpa using hbR
    · simpa using har
    · intro t ht
      let t':I:=unitInterval.symm t
      have ht':t'∈Ioo a b := by
        change (a:ℝ)<1-(t:ℝ)∧1-(t:ℝ)<(b:ℝ)
        change 1-(b:ℝ)<(t:ℝ)∧(t:ℝ)<1-(a:ℝ) at ht
        constructor <;> linarith [ht.1,ht.2]
      simpa [t'] using hBand t' ht'

/-- The exact actual holomorphic vertical leaf's derivative
arclength on that band is at least its positive radial thickness.
This is relative to the original vertical height parameter; no
reparametrization or assumed metric speed is used. -/
theorem actual_vertical_annular_band_length {B x:ℝ} {q:ℂ→ℂ}
    (hq:DifferentiableOn ℂ q (Bx B)) (hx:x∈Ioo 0 B)
    {p u z:ℂ} (γ:Path u z) (hEnd:u=p∨z=p)
    (hγ:∀ t∈Ioo (0:I) 1,γ t=q ((x:ℂ)+(t:ℝ)*Complex.I))
    {r R:ℝ} (hr:0<r) (hR:r<R)
    {v:I} (hv:v∈Ioo (0:I) 1) (hvR:R≤dist (γ v) p) :
    ∃ a b:ℝ,0<a∧a<b∧b<1∧
      (∀ t∈Ioo a b,r<dist (q ((x:ℂ)+t*Complex.I)) p∧
        dist (q ((x:ℂ)+t*Complex.I)) p<R)∧
      ENNReal.ofReal (R-r)≤∫⁻ t in Ioo a b,‖deriv q ((x:ℂ)+t*Complex.I)‖ₑ := by
  obtain ⟨a,b,ha,hab,hb,hEnds,hBand⟩:=
    actual_either_landed_path_crosses_band γ hEnd hr hR hv hvR
  have hAi:a∈Ioo (0:I) 1:=⟨ha,hab.trans hb⟩
  have hBi:b∈Ioo (0:I) 1:=⟨ha.trans hab,hb⟩
  have haR : 0<(a:ℝ):=ha
  have hbR : (b:ℝ)<1:=hb
  let w:ℝ→ℂ:=fun t=>(x:ℂ)+t*Complex.I
  have hW:ContDiffOn ℝ 1 w (Icc (a:ℝ) (b:ℝ)):=(show ContDiff ℝ 1 w from by
    exact contDiff_const.add (Complex.ofRealCLM.contDiff.mul contDiff_const)).contDiffOn
  have hM(t:ℝ)(ht:t∈Icc (a:ℝ) (b:ℝ)):w t∈Bx B:=by
    change (w t).re∈Ioo 0 B∧(w t).im∈Ioo (0:ℝ) 1
    simpa [w] using And.intro hx (show t∈Ioo (0:ℝ) 1 from ⟨haR.trans_le ht.1,ht.2.trans_lt hbR⟩)
  have hVel(t:ℝ):deriv w t=Complex.I:=by
    have hD:HasDerivAt w (1*Complex.I) t:=((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).const_add _
    simpa using hD.deriv
  have hLen:=TauCeti.edist_comp_le_lintegral_Ioc (isOpen_Bx B) hq hW
    (show (a:ℝ)≤(b:ℝ) from hab.le) hM
  have hI : ‖Complex.I‖ₑ=1:=by rw [←ofReal_norm,Complex.norm_I,ENNReal.ofReal_one]
  simp_rw [hVel,hI,one_mul] at hLen
  rw [←restrict_Ioo_eq_restrict_Ioc] at hLen
  have hDist : R-r≤dist (q (w a)) (q (w b)) := by
    rw [←hγ a hAi,←hγ b hBi]
    rcases hEnds with ⟨har,hbR⟩|⟨haR,hbr⟩
    · have h:=dist_triangle (γ b) (γ a) p
      rw [har,hbR,dist_comm (γ b) (γ a)] at h
      linarith
    · have h:=dist_triangle (γ a) (γ b) p
      rw [haR,hbr] at h
      linarith
  refine ⟨a,b,ha,hab,hb,fun t ht=>?_,(ENNReal.ofReal_le_ofReal hDist).trans (by simpa [edist_dist,w] using hLen)⟩
  let u:I:=⟨t,haR.le.trans ht.1.le,ht.2.le.trans hbR.le⟩
  have hu:u∈Ioo a b:=ht
  have huI:u∈Ioo (0:I) 1:=⟨haR.trans ht.1,ht.2.trans hbR⟩
  have he:=hBand u hu
  rw [hγ u huI] at he
  exact he

end GeneralMultibrot.CanonicalIdeal
