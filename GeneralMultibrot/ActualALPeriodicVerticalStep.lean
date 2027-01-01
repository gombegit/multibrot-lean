/- Private general-degree Multibrot AL6.4. Actual periodic petal
lift selection and crossing descent with the true local degree.
Every critical value-petal lift is periodic, while for every
positive source phase the unique periodic inverse is selected.
The critical-petal crossing improvement is exactly d, without
an absolute-period multiplier. -/
module
public import GeneralMultibrot.ActualAccessiblePeriodicLift
public import GeneralMultibrot.ActualALPeriodicPetalMaps
public import GeneralMultibrot.CanonicalPeriodicOuterRayExtension

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualALPeriodicPetalMaps GeneralMultibrot.ActualPeriodicLiftCrossingCount
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.CanonicalIdeal
noncomputable section
namespace GeneralMultibrot.ActualALPeriodicVerticalStep
set_option maxHeartbeats 1900000

/-- Literal one-step periodic petal lift with genuine crossing
census. Target phase j+1 may be the return phase n, where the
actual little return equality supplies the same periodic phase.
No unramified assumption at the inner critical endpoint. -/
theorem actual_periodic_petal_lift_crossings {d n j:ℕ}(hd:2≤d)(hn:0<n)(hj:j<n){c:ℂ}
    (hc:c∈multibrotSet d)(L:LittleReturn d c n)(R:ReturnGeom L)
    {X:Set ℂ}(hX:BijOn (criticalIter d c) X X)(hcX:c∉X)
    (α:C(I,ℂ))(hα:∀t:I,0<t → α t≠c)
    (hα0:α 0∈(criticalIter d c)^[j+1] '' littleFill L)
    (hCut0:α 0∉oldCuts d hd c X)
    (B:Finset I)(hB:∀t,t∈B↔α t∈oldCuts d hd c X):
    ∃β:C(I,ℂ),(∀t,criticalIter d c (β t)=α t)∧
      β 0∈(criticalIter d c)^[j] '' littleFill L∧
      (Injective α → Injective β)∧
      ∃B':Finset I,(∀t,t∈B'↔β t∈oldCuts d hd c X)∧B'.card≤B.card∧
        (j=0 → d*B'.card≤B.card):=by
  classical
  let f:=criticalIter d c
  let Q:=f^[j] '' littleFill L
  let P:=f^[j+1] '' littleFill L
  have hImg:f '' Q=P:=actual_petal_step_image L
  have hMap:MapsTo f Q P:=fun z hz=>by rw [←hImg];exact mem_image_of_mem f hz
  have hSurj:SurjOn f Q P:=(hImg.symm).subset
  by_cases h0:j=0
  · obtain ⟨β,hβ,B',hB',hGain⟩:=actual_access_lift_crossing_reduction hd hc hX hcX α hα hCut0 B hB
    have hCrit:Q=f⁻¹' P:=by
      simp only [Q,P,h0,iterate_zero,image_id,zero_add]
      exact actual_critical_petal_full_inverse hd hn L R
    have hβ0:β 0∈Q:=by rw [hCrit];change criticalIter d c (β 0)∈P;rw [hβ];exact hα0
    have hLess:B'.card≤B.card:=le_trans (by have h:=Nat.mul_le_mul_right B'.card (show 1≤d by omega);simpa using h) hGain
    exact ⟨β,hβ,hβ0,fun hαI s t he=>hαI (by rw [←hβ s,←hβ t,he]),B',hB',hLess,fun _=>hGain⟩
  · have hPos:0 < j:=Nat.pos_of_ne_zero h0
    have hI:InjOn f Q:=actual_positive_petal_step_inj hd hn hPos hj L R
    have hQ0:(0:ℂ)∉Q:=actual_positive_petal_avoids_zero L R hPos hj
    have hP0:c∉P:=by
      intro he
      obtain ⟨z,hz,hzF⟩:=hSurj he
      have hz0:z^d=0:=by change z^d+c=c at hzF;linear_combination hzF
      exact hQ0 ((eq_zero_of_pow_eq_zero hz0) ▸ hz)
    obtain ⟨β,hβ,_,hNon,_⟩:=actual_periodic_access_lift_selection_all (by omega:0<d) c α hα hα0 hMap
    obtain ⟨i,hi,_⟩:=hNon hP0 ⟨hMap,hI,hSurj⟩
    let B':=crossingTimes B (oldCuts d hd c X) (β i)
    have hB':∀t,t∈B'↔β i t∈oldCuts d hd c X:=by
      intro t
      change t∈B.filter (fun t=>β i t∈oldCuts d hd c X)↔_
      rw [Finset.mem_filter]
      refine ⟨And.right,fun ht=>⟨(hB t).mpr ?_,ht⟩⟩
      rw [←hβ]
      exact old_cut_forward hd hc hX.mapsTo ht
    exact ⟨β i,hβ i,hi,fun hαI s t he=>hαI (by rw [←hβ i s,←hβ i t,he]),B',hB',
      Finset.card_filter_le _ _,fun h=>False.elim (h0 h)⟩

/-- Genuine appended external ray between two positive Green heights.
The exact crossing census is retained, merely rescaling original
crossing times by one half, and the new vertical is embedded. -/
theorem actual_periodic_outer_extension_crossings {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {X:Set ℂ}{a b:ℝ}(ha:0<a)(hab:a<b)
    (β:C(I,ℂ))(hβI:Injective β)(hβh:∀t:I,t < 1 → greenPotential d c (β t)<a)
    (hβ1:greenPotential d c (β 1)=a)(hβCut:β 1∉oldCuts d hd c X)
    (B:Finset I)(hB:∀t,t∈B↔β t∈oldCuts d hd c X):
    ∃γ:C(I,ℂ),Injective γ∧γ 0=β 0∧greenPotential d c (γ 1)=b∧
      (∀t:I,t < 1 → greenPotential d c (γ t)<b)∧
      ∃B':Finset I,(∀t,t∈B'↔γ t∈oldCuts d hd c X)∧B'.card=B.card:=by
  classical
  obtain ⟨w,ρ,hρI,hρG,hρCut,_⟩:=actual_cut_free_outer_ray_extension hd hc ha hab hβ1 hβCut
  let β₀:Path (β 0) (β 1):=⟨β,rfl,rfl⟩
  let γ:=β₀.trans ρ
  let m:I→I:=fun t=>⟨(t:ℝ)/2,by constructor <;> linarith[t.2.1,t.2.2]⟩
  have hM:Injective m:=by
    intro s t he
    have h:=congrArg Subtype.val he
    apply Subtype.ext
    change (s:ℝ)/2=(t:ℝ)/2 at h
    linarith
  let B':=B.image m
  have hβG(t:I):greenPotential d c (β t)≤a:=by
    by_cases he:t=1
    · rw [he,hβ1]
    · exact (hβh t (lt_of_le_of_ne (unitInterval.le_one _) he)).le
  have hI:Injective γ:=by
    intro s t he
    change (β₀.trans ρ) s=(β₀.trans ρ) t at he
    rw [Path.trans_apply,Path.trans_apply] at he
    split_ifs at he with hs ht ht
    · have e:=congrArg Subtype.val (hβI he)
      apply Subtype.ext;change 2*(s:ℝ)=2*(t:ℝ) at e;linarith
    · have h₁:=hβG ⟨2*(s:ℝ),by constructor <;> linarith[s.2.1]⟩
      have h₂:=hρG ⟨2*(t:ℝ)-1,by constructor <;> linarith[t.2.2]⟩
      change β _=ρ _ at he
      rw [he,h₂] at h₁
      have ht':0<2*(t:ℝ)-1:=by linarith
      exfalso;nlinarith [mul_pos (sub_pos.mpr hab) ht']
    · have h₁:=hβG ⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
      have h₂:=hρG ⟨2*(s:ℝ)-1,by constructor <;> linarith[s.2.2]⟩
      change ρ _=β _ at he
      rw [←he,h₂] at h₁
      have hs':0<2*(s:ℝ)-1:=by linarith
      exfalso;nlinarith [mul_pos (sub_pos.mpr hab) hs']
    · have e:=congrArg Subtype.val (hρI he)
      apply Subtype.ext;change 2*(s:ℝ)-1=2*(t:ℝ)-1 at e;linarith
  have hEnd:greenPotential d c (γ 1)=b:=by rw [γ.target,←ρ.target,hρG];norm_num
  have hUpper(t:I)(ht:t < 1):greenPotential d c (γ t)<b:=by
    change greenPotential d c ((β₀.trans ρ) t)<b
    rw [Path.trans_apply]
    split_ifs with h
    · exact (hβG _).trans_lt hab
    · rw [hρG]
      have ht':(2*(t:ℝ)-1)<1:=by linarith [show (t:ℝ)<1 from ht]
      nlinarith [mul_pos (sub_pos.mpr hab) (sub_pos.mpr ht')]
  have hB':∀t,t∈B'↔γ t∈oldCuts d hd c X:=by
    intro t
    change t∈B.image m↔(β₀.trans ρ) t∈oldCuts d hd c X
    rw [Path.trans_apply]
    split_ifs with h
    · let s:I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
      change t∈B.image m↔β s∈oldCuts d hd c X
      have hms:m s=t:=by apply Subtype.ext;change (2*(t:ℝ))/2=(t:ℝ);ring
      constructor
      · intro ht;obtain ⟨v,hv,hvt⟩:=Finset.mem_image.mp ht
        exact (hB s).mp ((hM (hvt.trans hms.symm)) ▸ hv)
      · intro ht;exact Finset.mem_image.mpr ⟨s,(hB s).mpr ht,hms⟩
    · have htB:t∉B.image m:=by
        intro ht;obtain ⟨s,hs,hst⟩:=Finset.mem_image.mp ht
        have hs':(s:ℝ)/2=(t:ℝ):=congrArg Subtype.val hst
        linarith [s.2.2]
      exact iff_of_false htB (hρCut _)
  exact ⟨γ.toContinuousMap,hI,γ.source,hEnd,hUpper,B',hB',Finset.card_image_of_injective _ hM⟩

end GeneralMultibrot.ActualALPeriodicVerticalStep
