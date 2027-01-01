/- The actual Entry and §19 center seed on the same physical arbitrary-base
satellite tail. Cutoffs may depend on the fixed initial center. -/
module
public import GeneralMultibrot.UnboundedActualTailEntryClass
public import GeneralMultibrot.UnboundedActualEntryComplete
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling19
open UnboundedCuspTheory UnboundedNearRoot
open UnboundedNearRoot.Cyc (Sat Disks Entry InjDisks RayDisks)
open ElementarySchottkyConsequences ParameterRaysCore ActualDynamicalBoettcher
open SatelliteChains (UU)
variable [Deg:CuspDegree] {C Λ:ℝ}
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

lemma PhysicalTailMetricClass.mono {𝓒:Set (Sat C Λ)}{D:∀Z∈𝓒,Disks Z}{p₀ Q₀ Q₁:ℕ}{c₀:ℂ}
    (h:Q₀≤Q₁)(hCl:PhysicalTailMetricClass p₀ c₀ D Q₁):PhysicalTailMetricClass p₀ c₀ D Q₀:=by
  intro Z hZ
  obtain ⟨Q,hQ,hRest⟩:=hCl Z hZ
  exact ⟨Q,h.trans hQ,hRest⟩

lemma PhysicalTailRayClass.mono {𝓒:Set (Sat C Λ)}{D:∀Z∈𝓒,Disks Z}{p₀ Q₀ Q₁:ℕ}{c₀:ℂ}
    (h:Q₀≤Q₁)(hCl:PhysicalTailRayClass p₀ c₀ D Q₁):PhysicalTailRayClass p₀ c₀ D Q₀:=
  ⟨hCl.1.mono h,hCl.2⟩

/-- Proposition 17.7 and Lemma 19.1 from the actual bounded-record
geometry, without any prescribed metric or ray-entry premise. -/
theorem actual_entry_from_tail_NF {p₀:ℕ}{c₀:ℂ}(hc₀:IsCenter Deg.d c₀ p₀) (E:ExteriorData Deg.d)(hE:∀c,E.chart c=parameterPhi Deg.d Deg.hd c)
    (hC:0<C):∃ Q₀:ℕ,∀{𝓒:Set (Sat C Λ)}{D:∀Z∈𝓒,Disks Z},
      PhysicalTailRayClass p₀ c₀ D Q₀→InjDisks 𝓒 D ∧ RayDisks 𝓒 D ∧ Entry 𝓒 ∧ CenterSeed D:=by
  obtain ⟨Q₁,hM⟩:=actual_metric_from_tail_NF (C:=C) (Λ:=Λ) hc₀ E hE
  obtain ⟨Q₂,hR⟩:=actual_ray_disks_from_tail_NF (C:=C) (Λ:=Λ) hc₀ E hE
  refine ⟨max Q₁ Q₂,?_⟩
  intro 𝓒 D hCl
  have hMetric:=hM (hCl.1.mono (le_max_left _ _))
  obtain ⟨hI,hRD⟩:=hR (hCl.mono (le_max_right _ _))
  have hEntry:=Cyc.prop_17_7 hC schottky hI hRD
  exact ⟨hI,hRD,hEntry,actual_center_seed_of_metric hC hEntry hMetric⟩

end GeneralMultibrot.ActualSibling19
