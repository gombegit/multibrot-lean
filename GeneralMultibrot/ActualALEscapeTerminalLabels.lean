/- Recovery reconstruction: Borel escaping vertical labels
include the actual full-height paths with terminal escape. No
mistaken identification of all positive-time lifts with completed
source endpoints. -/
module
public import GeneralMultibrot.CanonicalActualPartialLiftLanding
public import GeneralMultibrot.ActualDLMaximalLiftCurves
public import GeneralMultibrot.ActualALEscapingPartialFlow
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory Metric
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalJointOpenLift.MarkedInitialLift
open GeneralMultibrot.ActualDLMaximalInitialLift
namespace GeneralMultibrot.ActualALIncompletePrefix
set_option maxHeartbeats 2400000
variable {B:ℝ}{q f:ℂ→ℂ}{D:Set ℂ}(A:MarkedInitialLift B q f D)

def escapingLabels (T:Set ℂ):Set ℝ:=Ioo 0 B\A.terminalSelector T
theorem actual_escaping_labels_measurable (T:Set ℂ):MeasurableSet (escapingLabels A T):=
  measurableSet_Ioo.diff (A.actual_terminalSelector_measurable T)

theorem actual_marked_terminal_approach_selects {x:ℝ}{T:Set ℂ}(hT:T.Nonempty)
    (hFull:∀s∈Ioo (0:ℝ) 1,linePt x s∈A.Good)
    (hLim:Tendsto (fun s:ℝ=>A.endpoint (linePt x s)) (𝓝[<] (1:ℝ)) (𝓝ˢ T)):
    x∈A.terminalSelector T:=by
  refine ⟨hFull,?_⟩
  intro k
  let O: Set ℂ:={z|infDist z T<(1/2:ℝ)^(k+1)}
  have hO:IsOpen O:=isOpen_lt (continuous_infDist_pt T) continuous_const
  have hTO:T⊆O:=by
    intro z hz
    change infDist z T<(1/2:ℝ)^(k+1)
    rw[infDist_zero_of_mem hz]
    positivity
  have hEv:∀ᶠ n:ℕ in atTop,A.endpoint (linePt x (terminalSample n))∈O:=
    (hLim.comp terminalSample_tendsto).eventually (hO.mem_nhdsSet.2 hTO)
  obtain ⟨n,hn⟩:=eventually_atTop.1 hEv
  exact ⟨n,hn⟩

/-- The actual maximal leaf in the escaping set leaves every compact
subset, also when its maximal positive height is exactly one. -/
theorem actual_escaping_maximal_height {x:ℝ}{T O:Set ℂ}
    (hx:x∈escapingLabels A T)(hNon:(fiber A x).Nonempty)
    (hT:IsCompact T)(hTn:T.Nonempty)(hTO:T⊆O)(hOo:IsOpen O)(hOD:O⊆D)
    (hInj:InjOn f O)(hInvT:D∩f⁻¹'(f '' T)⊆T)
    (hTarget:Tendsto (targetLeaf q x) (𝓝[<] (1:ℝ)) (𝓝ˢ (f '' T))):
    ∃τ:ℝ,0<τ∧τ≤1∧fiber A x=Ioo 0 τ∧
      ∀C:Set ℂ,IsCompact C→C⊆D→∀ᶠ t:ℝ in 𝓝[<] τ,A.endpoint (linePt x t)∉C:=by
  obtain ⟨τ,hτ,hτ1,hF⟩:=actual_maximal_lift_interval A x hNon
  refine ⟨τ,hτ,hτ1,hF,?_⟩
  rcases lt_or_eq_of_le hτ1 with hlt|he
  · exact fun C hC hCD=>actual_incomplete_lift_leaves_compact A hx.1 hτ hlt hF hC hCD
  · subst τ
    rcases actual_complete_lift_collar_or_escape A hF hT hTO hOo hOD hInj hInvT hTarget with h|h
    · exact h
    · exact False.elim (hx.2 (actual_marked_terminal_approach_selects A hTn
        (fun t ht=>show t∈fiber A x from hF.symm ▸ ht) h.2))

variable {m:ℕ}{X:Fin m→ℝ}{Q:Fin m→ℂ→ℂ}{G:ℂ→ℂ}
variable (L:∀i,MarkedInitialLift (X i) (Q i) G D)(T:Fin m→Set ℂ)
def escapingFamily:Set (Fin m×ℝ):={z|z.2∈escapingLabels (L z.1) (T z.1)}
theorem actual_escaping_family_measurable:MeasurableSet (escapingFamily L T):=by
  have he:escapingFamily L T=⋃i:Fin m,({i}:Set (Fin m))×ˢescapingLabels (L i) (T i):=by
    ext z
    simp[escapingFamily]
  rw[he]
  exact MeasurableSet.iUnion fun i=>(measurableSet_singleton i).prod (actual_escaping_labels_measurable (L i) (T i))

theorem actual_escaping_family_sub:escapingFamily L T⊆Lv X:=fun z hz=>hz.1

end GeneralMultibrot.ActualALIncompletePrefix
