/- The SAME canonical ideal Arc supplies one measured metric for any
actual literal raw path in its attached proper class. Actual low
physical tails, chosen before refinement, imply the endpoint lift
heights; both orientations are accepted. No global AF-level contour
assumption appears. The area has the exact 1.1 source factor. -/
module
public import GeneralMultibrot.ActualPrimitiveAttachedMiddleLift
public import GeneralMultibrot.ActualPrimitiveAlignedMetricChain
public import GeneralMultibrot.PrimitiveKahnSourcePaths
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric MeasureTheory unitInterval
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveAttachedMiddleLift
open GeneralMultibrot.ActualPrimitiveAlignedClassMetric
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J)
open GeneralMultibrot.PrimitiveKahnSource (revp revp_apply)
namespace GeneralMultibrot.ActualPrimitiveAttachedClassMetric
set_option maxHeartbeats 4500000
variable {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)(a:Arc P h)(Q:Rec a)
variable (hSmall:∀e,L.k e<h e/50)
variable {c d:ℝ}(hcd:c<d)
def par(y:ℝ):unitInterval:=projIcc 0 1 zero_le_one ((y-c)/(d-c))
include hcd in
theorem par_val (y:ℝ)(hy:y∈Icc c d):((par (c:=c) (d:=d) y):ℝ)=(y-c)/(d-c):=by
  unfold par
  let z:unitInterval:=⟨(y-c)/(d-c),div_nonneg (sub_nonneg.2 hy.1) (sub_pos.2 hcd).le,(div_le_one (sub_pos.2 hcd)).2 (sub_le_sub_right hy.2 _)⟩
  exact congrArg (fun u:unitInterval=>(u:ℝ)) (projIcc_val zero_le_one z)
include hcd in
theorem par_affine(y:ℝ)(hy:y∈Icc c d):c+((par (c:=c) (d:=d) y):ℝ)*(d-c)=y:=by
  rw [par_val hcd y hy,div_mul_cancel₀ _ (sub_ne_zero.2 hcd.ne')];ring
include hcd in
theorem par_left:par (c:=c) (d:=d) c=0:=Subtype.ext (by rw [par_val hcd _ ⟨le_rfl,hcd.le⟩,sub_self,zero_div];rfl)
include hcd in
theorem par_right:par (c:=c) (d:=d) d=1:=Subtype.ext (by rw [par_val hcd _ ⟨hcd.le,le_rfl⟩,div_self (sub_ne_zero.2 hcd.ne')];rfl)
theorem par_cont:Continuous (par (c:=c) (d:=d)):=continuous_projIcc.comp (by fun_prop)
include Q hSmall in
theorem actual_attached_class_metric:
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (1.1*max a.wid 2)∧
      ∀(A:MarkedPath (Y:=Y) a)(γ:C(unitInterval,ℂ))(c d:ℝ),c<d→
      (∀t:J,(t:ℝ)≤1/3→(A.path t:ℂ)∈P a.e '' S (L.k a.e))→
      (∀t:J,2/3≤(t:ℝ)→(A.path t:ℂ)∈P a.f '' S (L.k a.f))→
      ((∀t:unitInterval,(A.path (middleAt t):ℂ)=γ t)∨
        (∀t:unitInterval,(A.path (middleAt t):ℂ)=revp γ t))→
      ∀f v:ℝ→ℂ,(∀t:unitInterval,γ t=f (c+(t:ℝ)*(d-c)))→
      (∀y∈Ioo c d,HasDerivAt f (v y) y)→1≤∫⁻y in Ioo c d,ρ (f y)*ENNReal.ofReal ‖v y‖:=by
  have hδ:((L.k a.e)/(h a.e))+((L.k a.f)/(h a.f))≤1/25:=by
    have he:L.k a.e/h a.e<1/50:=(div_lt_iff₀ (H.pos a.e)).2 (by linarith [hSmall a.e])
    have hf:L.k a.f/h a.f<1/50:=(div_lt_iff₀ (H.pos a.f)).2 (by linarith [hSmall a.f])
    linarith
  obtain ⟨ρ,hρ,hρA,hTest⟩:=actual_marked_class_test_11 H a Q hδ
  refine ⟨ρ,hρ,hρA,?_⟩
  intro A γ c d hcd hLeft hRight hOrient f v hg hd
  have hLift:∃u:C(unitInterval,ℂ),(∀t,u t∈S (h a.e))∧(∀t,P a.e (u t)=γ t)∧
      ((u 0).im≤L.k a.e∧(a.T (u 1)).im≤L.k a.f∨
       (a.T (u 0)).im≤L.k a.f∧(u 1).im≤L.k a.e):=by
    rcases hOrient with h|h
    · obtain ⟨u,hU,hP,h0,h1⟩:=actual_literal_middle_lift H L a A γ h hLeft hRight
      exact ⟨u,hU,hP,Or.inl ⟨h0.le,h1.le⟩⟩
    · obtain ⟨u,hU,hP,h0,h1⟩:=actual_literal_middle_lift H L a A (revp γ) h hLeft hRight
      let u':=revp u
      have he(t:unitInterval):P a.e (u' t)=γ t:=by
        change P a.e (u (unitInterval.symm t))=γ t
        rw [hP];simp [revp_apply]
      refine ⟨u',fun t=>hU _,he,Or.inr ⟨?_,?_⟩⟩
      · change (a.T (u (unitInterval.symm 0))).im≤L.k a.f;simpa using h1.le
      · change (u (unitInterval.symm 1)).im≤L.k a.e;simpa using h0.le
  obtain ⟨u,hU,hP,hEnds⟩:=hLift
  let w:ℝ→ℂ:=u∘par (c:=c) (d:=d)
  have hwc:ContinuousOn w (Icc c d):=(u.continuous.comp par_cont).continuousOn
  have hwS:∀y∈Icc c d,w y∈S (h a.e):=fun y _=>hU _
  have heq:∀y∈Icc c d,P a.e (w y)=f y:=by
    intro y hy
    change P a.e (u (par y))=f y
    rw [hP,hg,par_affine hcd y hy]
  have hEnds':(w c).im/h a.e≤L.k a.e/h a.e∧(a.T (w d)).im/h a.f≤L.k a.f/h a.f∨
      (a.T (w c)).im/h a.f≤L.k a.f/h a.f∧(w d).im/h a.e≤L.k a.e/h a.e:=by
    change (u (par c)).im/h a.e≤_∧(a.T (u (par d))).im/h a.f≤_∨
      (a.T (u (par c))).im/h a.f≤_∧(u (par d)).im/h a.e≤_
    rw [par_left hcd,par_right hcd]
    rcases hEnds with hh|hh
    · exact Or.inl ⟨div_le_div_of_nonneg_right hh.1 (H.pos a.e).le,div_le_div_of_nonneg_right hh.2 (H.pos a.f).le⟩
    · exact Or.inr ⟨div_le_div_of_nonneg_right hh.1 (H.pos a.f).le,div_le_div_of_nonneg_right hh.2 (H.pos a.e).le⟩
  exact hTest c d w f v hcd.le hwc hwS heq hd hEnds'

section
variable {Λ:Type}[MeasurableSpace Λ]{μ:Measure Λ}{AN:Measure ℂ}{κ:ℝ≥0∞}
variable (F:Flow μ AN κ)(hAN:AN≤volume)
include Q hSmall hAN in
/-- Actual measured-flow version: the source plane metric has its
real area bound in AN (including normalized QR area ≤ plane volume),
and tests the same physical leaf and literal retained time piece. -/
theorem actual_attached_class_flow_metric:
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2 ∂AN)≤ENNReal.ofReal (1.1*max a.wid 2)∧
      ∀(ℓ:Λ)(A:MarkedPath (Y:=Y) a)(γ:C(unitInterval,ℂ))(c d:ℝ),c<d→
      (∀t:J,(t:ℝ)≤1/3→(A.path t:ℂ)∈P a.e '' S (L.k a.e))→
      (∀t:J,2/3≤(t:ℝ)→(A.path t:ℂ)∈P a.f '' S (L.k a.f))→
      ((∀t:unitInterval,(A.path (middleAt t):ℂ)=γ t)∨
        (∀t:unitInterval,(A.path (middleAt t):ℂ)=revp γ t))→
      ∀f v:ℝ→ℂ,(∀t:unitInterval,γ t=f (c+(t:ℝ)*(d-c)))→
      (∀y∈Ioo c d,HasDerivAt f (v y) y)→
      (∀y∈Ioo c d,F.pos (ℓ,y)=f y)→(∀y∈Ioo c d,F.speed (ℓ,y)=‖v y‖ₑ)→
      ∀J₀:Set ℝ,Ioo c d⊆J₀→1≤F.len ρ ℓ J₀:=by
  obtain ⟨ρ,hρ,hArea,hTest⟩:=actual_attached_class_metric H L a Q hSmall
  refine ⟨ρ,hρ,(lintegral_mono' hAN le_rfl).trans hArea,?_⟩
  intro ℓ A γ c d hcd hLeft hRight hOrient f v hRaw hd hPos hSpeed J₀ hJ
  have hL:=hTest A γ c d hcd hLeft hRight hOrient f v hRaw hd
  calc 1≤∫⁻y in Ioo c d,ρ (f y)*‖v y‖ₑ:=by simpa only[ofReal_norm] using hL
    _=F.len ρ ℓ (Ioo c d):=by
      unfold Flow.len
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro y hy
      change ρ (f y)*‖v y‖ₑ=ρ (F.pos (ℓ,y))*F.speed (ℓ,y)
      rw [hPos y hy,hSpeed y hy]
    _≤F.len ρ ℓ J₀:=F.len_mono_set hJ
end

end GeneralMultibrot.ActualPrimitiveAttachedClassMetric
#print axioms GeneralMultibrot.ActualPrimitiveAttachedClassMetric.actual_attached_class_metric

#print axioms GeneralMultibrot.ActualPrimitiveAttachedClassMetric.actual_attached_class_flow_metric
