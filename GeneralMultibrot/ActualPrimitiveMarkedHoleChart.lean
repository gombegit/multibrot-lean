/- Genuine specified ordinary-marked universal end with exact turn.
Degree-neutral checkpoint theorem factored from deep diagram. -/
module
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
public import GeneralMultibrot.CanonicalBoundedDomainCover
public import GeneralMultibrot.CanonicalUniversalEnd
public import GeneralMultibrot.CanonicalInnerTurn
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualPrimitiveMarkedHoleChart
set_option autoImplicit false
set_option maxHeartbeats 3000000
/-- A genuine universal annular end with a *specified* ordinary
normalized exterior marking, retaining both its marked log and
its derivative turn. -/
theorem actual_marked_hole_chart {K Y : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) (hKfull : IsPreconnected Kᶜ)
    (hY : IsOpen Y) (hYb : IsBounded Y) (hYc : IsPreconnected Y) (hYK : Y⊆Kᶜ)
    (hnear : ∃ O,IsOpen O∧K⊆O∧O\K⊆Y) :
    ∃ P h,UniversalEnd Y (𝓝ˢ K) θ P h ∧ Turn P h (-1) := by
  obtain ⟨ρ,C⟩ := physical_inner_collar E hYK hYb hnear
  obtain ⟨p,D,_,ps⟩ := bounded_cover hY hYb hYc (C.maps (vertical_middle C.rho_pos))
  obtain ⟨P,h,W⟩ := exists_universal_end hY D ps C
  obtain ⟨lam,hlam,hlim⟩ := E.phi_norm
  refine ⟨P,h,W,inner_turn_of_physical_marking hK hKfull W.af (fun z hz=>hYK (W.af.maps hz)) ?_⟩
  intro y hy hyh a ha
  exact W.physical_winding (fun z hz=>E.theta_maps (hYK hz))
    (fun z hz=>E.right _ (hYK hz)) E.phi_diff
    (fun w hw he=>E.phi_maps hw (he ▸ ha)) hlam hlim y hy hyh


end GeneralMultibrot.ActualPrimitiveMarkedHoleChart
