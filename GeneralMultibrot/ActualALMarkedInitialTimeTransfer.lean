/- On the SAME canonical target leaf and exact uniform physical low
seed, any genuinely continued later initial lift projects to the
earlier marked initial lift at every height in its actual Good set.
The true nested inclusions need not be globally injective.
Recovery source pending kernel check. -/
module
public import GeneralMultibrot.ActualALCoherentInitialLift
public import GeneralMultibrot.ActualALCoherentTimeInclusions

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2000000

variable {Y₀ Y₁ Y₂ K₀ K₁ K₂:Set ℂ}
    (A₀:FilledEnd Y₀ K₀)(A₁:FilledEnd Y₁ K₁)(A₂:FilledEnd Y₂ K₂)
    (J₁:NestedInclusion A₁ A₀)(J₂:NestedInclusion A₂ A₀)(I:NestedInclusion A₂ A₁)
    {X:ℝ}{q:ℂ→ℂ}{F:Set ℂ}

/-- Literal compatible seed equality on the common physical low
collar; its neighborhood works for the complete physical F. -/
theorem actual_AL_coherent_low_seeds
    (hK:K₀⊆K₁)(hF:F⊆K₀)
    (L₁:MarkedInitialLift X q J₁.G A₁.D)(L₂:MarkedInitialLift X q J₂.G A₂.D)
    (hS₁:L₁.seed=(invFunOn J₁.G (A₁.H '' J₁.O))∘q)
    (hS₂:L₂.seed=(invFunOn J₂.G (A₂.H '' J₂.O))∘q)
    (hx:∀x∈Ioo (0:ℝ) X,∀O∈𝓝ˢ (A₀.H '' F),∀ᶠ t:ℝ in 𝓝[>] 0,q (linePt x t)∈O):
    ∀x∈Ioo (0:ℝ) X,∀ᶠ t:ℝ in 𝓝[>] 0,
      I.G (L₂.seed (linePt x t))=L₁.seed (linePt x t):=by
  let O:=J₁.O∩J₂.O∩I.O
  have hOo:IsOpen O:=(J₁.openO.inter J₂.openO).inter I.openO
  have hOF:F⊆O:=fun z hz=>⟨⟨J₁.KO (hF hz),J₂.KO (hF hz)⟩,I.KO (hK (hF hz))⟩
  have hT:A₀.H '' O∈𝓝ˢ (A₀.H '' F):=(A₀.H.isOpenMap _ hOo).mem_nhdsSet.mpr (image_mono hOF)
  have hi₁:InjOn J₁.G (A₁.H '' J₁.O):=(actual_AL_nested_common_initial_collar A₁ A₀ J₁).2.2.1
  have hi₂:InjOn J₂.G (A₂.H '' J₂.O):=(actual_AL_nested_common_initial_collar A₂ A₀ J₂).2.2.1
  intro x hx'
  filter_upwards [hx x hx' _ hT] with t ht
  obtain ⟨z,hz,hze⟩:=ht
  have hz₁:L₁.seed (linePt x t)=A₁.H z:=by
    rw [hS₁,Function.comp_apply,←hze,←J₁.phys _ hz.1.1]
    exact hi₁.leftInvOn_invFunOn (mem_image_of_mem _ hz.1.1)
  have hz₂:L₂.seed (linePt x t)=A₂.H z:=by
    rw [hS₂,Function.comp_apply,←hze,←J₂.phys _ hz.1.2]
    exact hi₂.leftInvOn_invFunOn (mem_image_of_mem _ hz.1.2)
  rw [hz₁,hz₂,I.phys _ hz.2]

/-- Exact continuation transfer. All points of the tested earlier
branch are produced from the SAME later actual lifted path. -/
theorem actual_AL_initial_lift_time_transfer
    (L₁:MarkedInitialLift X q J₁.G A₁.D)(L₂:MarkedInitialLift X q J₂.G A₂.D)
    (hComm:EqOn (J₁.G∘I.G) J₂.G A₂.D)
    (hLow₁:∀x∈Ioo 0 X,∃η>0,∃s∈Ioo (0:ℝ) 1,∀x'∈ball x η,∀t∈Ioc 0 s,linePt x' t∈L₁.L)
    (hLow₂:∀x∈Ioo 0 X,∃η>0,∃s∈Ioo (0:ℝ) 1,∀x'∈ball x η,∀t∈Ioc 0 s,linePt x' t∈L₂.L)
    (hSeed:∀x∈Ioo (0:ℝ) X,∀ᶠ t:ℝ in 𝓝[>] 0,I.G (L₂.seed (linePt x t))=L₁.seed (linePt x t)):
    L₂.Good⊆L₁.Good∧EqOn (I.G∘ L₂.endpoint) L₁.endpoint L₂.Good:=by
  have hG (x t:ℝ)(hz:linePt x t∈L₂.Good):
      linePt x t∈L₁.Good∧I.G (L₂.endpoint (linePt x t))=L₁.endpoint (linePt x t):=by
    have hb:linePt x t∈Bx X:=hz.1
    change (linePt x t).re∈Ioo 0 X∧(linePt x t).im∈Ioo (0:ℝ) 1 at hb
    simp only [linePt_re,linePt_im] at hb
    obtain ⟨η₁,hη₁,s₁,hs₁,hL₁⟩:=hLow₁ x hb.1
    obtain ⟨η₂,hη₂,s₂,hs₂,hL₂⟩:=hLow₂ x hb.1
    let s:=min (t/2) (min s₁ s₂)
    have hs:0<s:=lt_min (half_pos hb.2.1) (lt_min hs₁.1 hs₂.1)
    have hst:s<t:=(min_le_left _ _).trans_lt (half_lt_self hb.2.1)
    have hs₁':s≤s₁:=(min_le_right _ _).trans (min_le_left _ _)
    have hs₂':s≤s₂:=(min_le_right _ _).trans (min_le_right _ _)
    have hEx:∀ᶠ r:ℝ in 𝓝[>] 0,r∈Ioc 0 s∧
        I.G (L₂.seed (linePt x r))=L₁.seed (linePt x r):=
      (Filter.eventually_mem_set.mpr (Ioc_mem_nhdsGT hs)).and (hSeed x hb.1)
    obtain ⟨r,hr,hPin⟩:=hEx.exists
    have hrt:r<t:=hr.2.trans_lt hst
    have hL:MapsTo (linePt x) (Icc r t) L₂.Good:=fun u hu=>
      L₂.actual_good_downward hz (hr.1.trans_le hu.1) hu.2
    let a:=I.G∘ L₂.endpoint∘linePt x
    have hD:MapsTo (L₂.endpoint∘linePt x) (Icc r t) A₂.D:=fun u hu=>
      (L₂.endpoint_maps_eq (hL hu)).1
    have haC:ContinuousOn a (Icc r t):=I.diff.continuousOn.comp
      (L₂.actual_partial_lift_open_holomorphic.2.2.1.continuousOn.comp (linePt_continuous x).continuousOn hL) hD
    have haD:MapsTo a (Icc r t) A₁.D:=I.maps.comp hD
    have haE:∀u∈Icc r t,J₁.G (a u)=q (linePt x u):=by
      intro u hu
      change (J₁.G∘I.G) (L₂.endpoint (linePt x u))=_
      exact (hComm (hD hu)).trans (L₂.endpoint_maps_eq (hL hu)).2
    have ha₀:a r=L₁.seed (linePt x r):=by
      change I.G (L₂.endpoint (linePt x r))=_
      rw [(actual_low_seed_endpoint L₂ hb.1 hη₂ hs₂ hL₂ ⟨hr.1,hr.2.trans hs₂'⟩).2]
      exact hPin
    have hW:L₁.LiftWitness x t r a:=⟨hr.1,hrt,⟨η₁,hη₁,fun x' hx' u hu=>
      hL₁ x' hx' u ⟨hu.1,hu.2.trans (hr.2.trans hs₁')⟩⟩,haC,haD,haE,ha₀⟩
    have hz₁:linePt x t∈L₁.Good:=⟨hz.1,r,a,by simpa only [linePt_re,linePt_im] using hW⟩
    exact ⟨hz₁,(L₁.endpoint_eq hz₁ hW).symm⟩
  have hAll(z:ℂ)(hz:z∈L₂.Good):z∈L₁.Good∧I.G (L₂.endpoint z)=L₁.endpoint z:=by
    simpa only [linePt_self] using hG z.re z.im (by simpa only [linePt_self] using hz)
  exact ⟨fun z hz=>(hAll z hz).1,fun z hz=>(hAll z hz).2⟩

end GeneralMultibrot.ActualALMeasuredSelection
