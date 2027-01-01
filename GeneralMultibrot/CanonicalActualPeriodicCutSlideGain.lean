/- Private general-degree Multibrot AL6.4. The critical depth-one
proper lift crossing decrease is compatible with ANY designated
physical periodic ordinary marker on the same true enlarged
inverse island. The complete lower collar slide is actual, and
keeps the exact upper endpoint without adding any Γ crossings.
This is the critical geometric step in the minimal-crossing
flower-class descent, not a scalar division assumption. -/
module
public import GeneralMultibrot.CanonicalActualProperCrossingReduction

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualOldStarMarks
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1800000

/-- Literal physical crossing set and covering pullback crossing
set agree on all proper open times. -/
theorem actual_proper_strip_cut_times_eq {h e f:ℝ}{J K:Set ℝ}{P:ℂ→ℂ}
    (α:ProperIdealPath h e f J K)(C:Set ℂ):
    {t:I|t∈Ioo 0 1∧α.path t∈stripCut (fun z:S h=>P z) C}=
      {t:I|t∈Ioo 0 1∧P (α.path t)∈C}:=by
  ext t
  constructor
  · rintro ⟨ht,⟨hz,hP⟩⟩
    exact ⟨ht,hP⟩
  · rintro ⟨ht,hP⟩
    exact ⟨ht,⟨α.interior t ht,hP⟩⟩

/-- Actual compact fine island with a closed cut-free collar:
every designated marker produces a true same-flower upper
endpoint lift with no crossing increase. -/
theorem actual_proper_periodic_marker_slide {Y K:Set ℂ}{P:ℂ→ℂ}{h f:ℝ}
    (A:AF Y (𝓝ˢ K) P h){C:Set ℂ}(hC:IsClosed C)(hKC:Disjoint K C)
    (β:ProperIdealPath h 0 f univ univ)
    (hFin:{t:I|t∈Ioo 0 1∧P (β.path t)∈C}.Finite)(x:ℝ):
    ∃γ:ProperIdealPath h 0 f univ univ,γ.path 0=(x:ℂ)∧γ.path 1=β.path 1∧
      {t:I|t∈Ioo 0 1∧P (γ.path t)∈C}.Finite∧
      {t:I|t∈Ioo 0 1∧P (γ.path t)∈C}.ncard≤{t:I|t∈Ioo 0 1∧P (β.path t)∈C}.ncard∧
      ∃H:C(I×I,ℂ),(∀t,H (0,t)=β.path t)∧(∀t,H (1,t)=γ.path t)∧
        (∀s,∀t∈Ioo (0:I) 1,H (s,t)∈S h)∧(∀s,(H (s,0)).im=0)∧∀s,(H (s,1)).im=f:=by
  obtain ⟨δ,hδ,hLow⟩:=actual_cut_free_physical_low A hC hKC
  have hFin':ProperFiniteCutTimes (fun z:S h=>P z) C β:=by
    unfold ProperFiniteCutTimes
    rwa [actual_proper_strip_cut_times_eq]
  obtain ⟨γ,h0,h1,hf,hcount,H,hH0,hH1,hS,hl,hu⟩:=actual_cut_free_lower_periodic_slide convex_univ β hFin' hδ
    (fun z hz=>hLow _ z.2 hz) x
  unfold ProperFiniteCutTimes at hf
  rw [actual_proper_strip_cut_times_eq] at hf
  rw [actual_proper_strip_cut_times_eq,actual_proper_strip_cut_times_eq] at hcount
  exact ⟨γ,h0,h1,hf,hcount,H,hH0,hH1,hS,hl,fun s=>(hu s).2⟩

/-- True d-fold physical peripheral inverse family followed by
actual cut-free lower marker slide. At every critical step there
is an actual member with at most the original crossing count/d,
and that member can be slid to its own periodic landing-side
marker without undoing this geometric improvement. -/
theorem actual_critical_periodic_lift_slide_gain {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {X Y K:Set ℂ}(hX:BijOn (criticalIter d c) X X)(hcX:c∉X)
    (hCut:IsClosed (oldCuts d hd c X))(hKC:Disjoint K (oldCuts d hd c X))
    {h k:ℝ}{P Q:ℂ→ℂ}(A:AF Y (𝓝ˢ K) P h){J L:Set ℝ}
    (α:ProperIdealPath k 0 k J L)(β:Fin d→ProperIdealPath h 0 h univ univ)
    (hF:∀j t,t∈Ioo (0:I) 1→criticalIter d c (P ((β j).path t))=Q (α.path t))
    (hA:∀t∈Ioo (0:I) 1,Q (α.path t)≠c)
    (hi:∀t∈Ioo (0:I) 1,Injective (fun j=>P ((β j).path t)))
    (hFin:{t:I|t∈Ioo 0 1∧Q (α.path t)∈oldCuts d hd c X}.Finite)
    (x:Fin d→ℝ):
    ∃i:Fin d,∃γ:ProperIdealPath h 0 h univ univ,γ.path 0=(x i:ℂ)∧γ.path 1=(β i).path 1∧
      {t:I|t∈Ioo 0 1∧P (γ.path t)∈oldCuts d hd c X}.Finite∧
      d*{t:I|t∈Ioo 0 1∧P (γ.path t)∈oldCuts d hd c X}.ncard≤
        {t:I|t∈Ioo 0 1∧Q (α.path t)∈oldCuts d hd c X}.ncard∧
      ∃H:C(I×I,ℂ),(∀t,H (0,t)=(β i).path t)∧(∀t,H (1,t)=γ.path t)∧
        (∀s,∀t∈Ioo (0:I) 1,H (s,t)∈S h)∧(∀s,(H (s,0)).im=0)∧∀s,(H (s,1)).im=h:=by
  obtain ⟨i,hiFin,hGain⟩:=actual_proper_periodic_crossing_reduction hd hc hX hcX α β hF hA hi hFin
  obtain ⟨γ,h0,h1,hγFin,hγCount,H,hH⟩:=actual_proper_periodic_marker_slide A hCut hKC (β i) hiFin (x i)
  exact ⟨i,γ,h0,h1,hγFin,(Nat.mul_le_mul_left d hγCount).trans hGain,H,hH⟩

end GeneralMultibrot.CanonicalFullContinuum
