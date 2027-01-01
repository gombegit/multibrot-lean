/- Actual periodic mark continuation from a local multiplier cap into the true conformal disk. -/
module
public import GeneralMultibrot.UnboundedCenterOmission
public import GeneralMultibrot.ActualWakeHyperbolicSupport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualDiskMarkGlue
open UnboundedCenterOmission ActualWakeHyperbolicSupport
set_option maxHeartbeats 1600000

theorem actual_disk_mark_glued_to_cap {d n p : ℕ} (hd : 2≤d) {c : ℂ}
    (A : HyperbolicMultiplierChart d n c) {ε : ℝ} (hε : 0<ε)
    {ψ g : ℂ→ℂ} (hψ : ContinuousOn ψ (ball 0 1))
    (hImage : ψ '' ball (0:ℂ) 1⊆A.ψ '' ball 0 1)
    (hg : ContinuousOn g (ball (1:ℂ) ε∩ball 0 1))
    (hgP : ∀ μ∈ball (1:ℂ) ε∩ball (0:ℂ) 1,ExactPeriodicPoint d (ψ μ) (g μ) p)
    {μ₀ : ℂ} (hμ₀ : μ₀∈ball (1:ℂ) ε∩ball (0:ℂ) 1) :
    ∃ O : ℂ→ℂ,AnalyticOnNhd ℂ O (ball 0 1) ∧
      (∀ ζ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ ζ) (O ζ) p) ∧
      ∀ μ∈ball (1:ℂ) ε∩ball (0:ℂ) 1,O (A.χ (ψ μ))=g μ := by
  let U := ball (1:ℂ) ε∩ball (0:ℂ) 1
  letI : ConnectedSpace U := isConnected_iff_connectedSpace.1 (((convex_ball (1:ℂ) ε).inter (convex_ball 0 1)).isConnected ⟨μ₀,hμ₀⟩)
  have hH : ∀ μ∈ball (0:ℂ) 1,ψ μ∈connectedComponentIn (hyperbolicLocus d) c := by
    intro μ hμ
    obtain ⟨ζ,hζ,hEq⟩ := hImage (mem_image_of_mem ψ hμ)
    rw [←hEq]
    exact A.ψ_maps hζ
  let ζ₀ := A.χ (ψ μ₀)
  have hζ₀ : ζ₀∈ball (0:ℂ) 1 := A.χ_maps (hH _ hμ₀.2)
  have hζEq : A.ψ ζ₀=ψ μ₀ := A.right_inverse (hH _ hμ₀.2)
  have hmark : ExactPeriodicPoint d (A.ψ ζ₀) (g μ₀) p := by rw [hζEq];exact hgP _ hμ₀
  obtain ⟨O,hO,hO0,hOmark⟩ := actual_periodic_branch_on_component_chart hd A hζ₀ hmark
  let a : U→ℂ := fun μ=>ψ μ
  let b : U→ℂ := fun μ=>A.χ (a μ)
  let u : U→ℂ := fun μ=>O (b μ)
  let v : U→ℂ := fun μ=>g μ
  have ha : Continuous a := continuousOn_iff_continuous_domRestrict.1 (hψ.mono inter_subset_right)
  have hb : Continuous b := A.χ_analytic.continuousOn.comp_continuous ha (fun μ=>hH _ μ.2.2)
  have hu : Continuous u := hO.continuousOn.comp_continuous hb (fun μ=>A.χ_maps (hH _ μ.2.2))
  have hv : Continuous v := continuousOn_iff_continuous_domRestrict.1 hg
  have hUper : ∀ μ : U,ExactPeriodicPoint d (a μ) (u μ) p := by
    intro μ
    have hh := hOmark (b μ) (A.χ_maps (hH _ μ.2.2))
    change ExactPeriodicPoint d (A.ψ (A.χ (a μ))) (u μ) p at hh
    rw [A.right_inverse (hH _ μ.2.2)] at hh
    exact hh
  let μ₀' : U := ⟨μ₀,hμ₀⟩
  have hInit : u μ₀'=v μ₀' := hO0
  have hEq := continuous_mark_lifts_agree ha hu hv
    (fun μ=>(hUper μ).periodic.2) (fun μ=>(hgP μ μ.2).periodic.2)
    (fun μ he=>no_unit_multiplier_on_hyperbolic hd (connectedComponentIn_subset _ _ (hH _ μ.2.2)) (hUper μ).periodic (by rw [he,norm_one])) hInit
  exact ⟨O,hO,hOmark,fun μ hμ=>hEq ⟨μ,hμ⟩⟩

end GeneralMultibrot.UnboundedActualDiskMarkGlue
