/- A neutral limit of the actual repelling characteristic branch must
be the unique common parameter-ray landing, not a spurious interior
point of its wake. This is the exact boundary attachment implication
used after a hyperbolic branch deformation has been established. -/
module
public import GeneralMultibrot.ActualWakeRepellingGap

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.ActualRepellingColandingLocus
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualParameterShiftedModel
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualCharacteristicParameterWake GeneralMultibrot.ActualWakeRepellingGap
open GeneralMultibrot.PrimitiveHullInversion
namespace GeneralMultibrot.ActualWakeNeutralAttachment
set_option maxHeartbeats 1200000

/-- Any genuine neutral limit of a period-n characteristic wake's
periodic-ray landing branch, approached through that wake, equals its
actual common parameter-ray landing. No claim about construction of
the approaching hyperbolic branch is hidden in this implication. -/
theorem actual_neutral_limit_is_common_wake_root {d n : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {A B : ℝ} (hn : 0<n) (hAP : (phaseAngle A)^(d^n)=phaseAngle A)
    {r : ℂ} (hA : Tendsto (ParameterRaysCore.rayPt E (phaseAngle A)) (𝓝[>] 0) (𝓝 r))
    (hB : Tendsto (ParameterRaysCore.rayPt E (phaseAngle B)) (𝓝[>] 0) (𝓝 r))
    (hW : let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r
      let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
      U\parabolicReturnParameters d n⊆repellingColandingLocus d hd n (phaseAngle A) (phaseAngle B))
    {ι : Type*} {l : Filter ι} [l.NeBot] {c z : ι→ℂ} {c₀ μ₀ : ℂ}
    (hc₀M : c₀∈multibrotSet d) (hc : Tendsto c l (𝓝 c₀))
    (hcNe : ∀ᶠ i in l,c i≠c₀)
    (hcW : ∀ᶠ i in l,c i∈connectedComponentIn
      (actualClosedParameterRay E A r∪actualClosedParameterRay E B r)ᶜ
      (parameterStrip E (1,(A+B)/2)))
    (hLand : ∀ᶠ i in l,Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) (c i) (phaseAngle A) n)
      (𝓝[>] 0) (𝓝 (z i)))
    (hμ : Tendsto (fun i=>cycleMultiplier d (c i) (z i) n) l (𝓝 μ₀)) (hμ₀ : ‖μ₀‖≤1) : c₀=r := by
  let G := actualClosedParameterRay E A r∪actualClosedParameterRay E B r
  let U := connectedComponentIn Gᶜ (parameterStrip E (1,(A+B)/2))
  have hLine : CutTopology.Line (multibrotSet d) G r := by
    dsimp [G]
    rw [completed_parameterRay_eq hd E,completed_parameterRay_eq hd E,strip_zero_phaseAngle,strip_zero_phaseAngle]
    exact ParameterRaysCore.actual_ray_pair_line hd E (norm_phaseAngle A) (norm_phaseAngle B) hA hB
  have hUo : IsOpen U := hLine.1.isOpen_compl.connectedComponentIn
  have hcCl : c₀∈closure U := mem_closure_of_tendsto hc hcW
  have hcNo : c₀∉U := by
    intro hc₀U
    obtain ⟨δ,hδ,K,hK,hGap⟩ := actual_wake_uniform_repelling_gap hd E hE (norm_phaseAngle A) hn hAP hUo hW hc₀U
    have hev : ∀ᶠ i in l,K≤‖cycleMultiplier d (c i) (z i) n‖ := by
      filter_upwards [hc.eventually (ball_mem_nhds c₀ hδ),hcNe,hLand] with i hi hine hL
      exact (hGap (c i) hi hine (z i) hL).le
    have hContr := ge_of_tendsto hμ.norm hev
    linarith
  have hcG : c₀∈G := (CutTopology.closure_comp hLine.1 _ hcCl).resolve_left hcNo
  have hmem : c₀∈({r}:Set ℂ) := by rw [← hLine.2];exact ⟨hc₀M,hcG⟩
  exact hmem
end GeneralMultibrot.ActualWakeNeutralAttachment
