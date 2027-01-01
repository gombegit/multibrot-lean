/- Simultaneously re-pick an actual vertical at the fixed
ordinary side used by the invariant horizontal family, while
retaining its EXACT outer ideal endpoint. Inputs are the true
proper avoiding representatives of the horizontal classes,
not an assumption of analytic width preservation. The
re-picked physical geometric path is simple and disjoint
from EVERY fixed original horizontal geodesic.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALExactOuterGeodesicSimple
public import GeneralMultibrot.ActualALMarkedGeodesicFamily

@[expose] public section
open Set Filter Topology Complex Function unitInterval Bornology
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3800000

theorem actual_AL_fixed_family_exact_outer_repick
    {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(hY:IsBounded Y){b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(e:ι)(j:ℕ),j<num e → r e j<r e (j+1))(hm:∀e,r e (num e)=r e 0+1)
    (base:ι){F:Finset (IntrinsicClass P h b)}{Bad:Set ℂ}
    (G:FixedHorizontalFamily H num r hr hm base F Bad)
    (V:LiftedHPSide H (actualIncreasingSidePartition num r hr hm) base)
    {v w:ℝ}(m:HPOrdinaryPoint H base w)(hv:v∈V.ideal)(he:m.e≠V.e)
    (hInner:∀x:↥F,m.e≠(G.J x).first.e∧m.e≠(G.J x).last.e)
    (τ:Path (v:ℂ) (w:ℂ))(hτI:Injective τ)(hτ:∀t∈Ioo (0:I) 1,τ t∈upperHP)
    (hTauI:InjOn (physicalHP (P base) (h base)∘τ) (Ioo (0:I) 1))
    (hAvoid:∀x:↥F,actualIntrinsicProperTest (paddedLo num r) (paddedHi num r) x.val
      (fun _ z=>z∉(physicalHP (P base) (h base)∘τ) '' Ioo (0:I) 1))
    {q:ℂ}(hq:Tendsto (fun t:ℝ=>P m.e ((m.mark:ℂ)+t*Complex.I)) (𝓝[>] 0) (𝓝 q)):
    ∃p∉Bad, ∃C:CompletedGeneralHPPath H (V.pickedPoint G.Q) m p q,
      (∀x:↥F,Disjoint (C.γ '' Ioo (0:I) 1) ((G.C x).γ '' Ioo (0:I) 1))∧
      Tendsto (fun t:ℝ=>P V.e (((V.pickedPoint G.Q).mark:ℂ)+t*Complex.I)) (𝓝[>] 0) (𝓝 p):=by
  have hNe:V.picked G.Q≠w:=fun h=>actual_HP_foreign_mark_not_in_side m V he (h ▸ V.picked_mem G.Q)
  have hSimple:=actual_AL_exact_outer_repick_simple G.Q V m he hv τ hτI hτ hTauI
  have hDis:∀x:↥F,Disjoint
      (physicalHP (P base) (h base) '' hpGeodesic (V.picked G.Q) w)
      (physicalHP (P base) (h base) '' hpGeodesic ((G.J x).first.picked G.Q) ((G.J x).last.picked G.Q)):=by
    intro x
    let J:=G.J x
    obtain ⟨u,hu,z,hz,ω,hω,hωP⟩:=actual_AL_marked_pair_test_path H num r hr hm base J
      (fun _ z=>z∉(physicalHP (P base) (h base)∘τ) '' Ioo (0:I) 1) (hAvoid x)
    have hT:Disjoint ((physicalHP (P base) (h base)∘τ) '' Ioo (0:I) 1)
      ((physicalHP (P base) (h base)∘ω) '' Ioo (0:I) 1):=by
      rw [disjoint_left]
      rintro z hz ⟨t,ht,rfl⟩
      exact hωP t ht hz
    have hAB:=IntrinsicMarkedPair.picked_ne H num r hr hm base J G.Q
    have hs:=actual_AL_exact_outer_all_deck_nonlink G.Q V J.first J.last m hv hu hz
      he (hInner x).1 (hInner x).2 hAB τ ω hτI hτ hω hT
    exact actual_AL_exact_outer_repick_avoids G.Q V J.first J.last m he (hInner x).1 (hInner x).2 hAB hs
  obtain ⟨p,hp,hpRad⟩:=V.picked_radial_landing_safe G.Q G.land
  obtain ⟨C⟩:=actual_AL_completed_general_HP_path H (V.pickedPoint G.Q) m hY hNe hSimple hpRad hq
  refine ⟨p,hp,C,?_,hpRad⟩
  intro x
  rw [C.fullPhys,(G.C x).fullPhys]
  exact hDis x

end GeneralMultibrot.ActualALMeasuredSelection
