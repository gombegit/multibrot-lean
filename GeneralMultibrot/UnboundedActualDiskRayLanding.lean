/- Actual periodic dynamical ray follows the same marked repelling phase throughout a hyperbolic disk. -/
module
public import GeneralMultibrot.ActualPeriodicParameterLanding
public import GeneralMultibrot.RepellingRayContinuation
public import GeneralMultibrot.UnboundedCenterOmission
public import GeneralMultibrot.ActualDynamicalRayOrder
public import GeneralMultibrot.ActualWakeHyperbolicSupport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualDiskRayLanding
open ActualDynamicalBoettcher UnboundedCenterOmission ParameterRaysCore ActualParameterBoettcher
open ActualPeriodicParameterLanding ActualDynamicalRayOrder RepellingRayContinuation RationalRayLanding DynamicalRays ActualWakeHyperbolicSupport
set_option maxHeartbeats 1500000

theorem actual_periodic_ray_follows_disk_mark {d p n : ℕ} (hd : 2≤d) (hn : 0<n)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c : ℂ} (A : HyperbolicMultiplierChart d p c) {O : ℂ→ℂ}
    (hO : ContinuousOn O (ball 0 1))
    (hFix : ∀ ζ∈ball (0:ℂ) 1,orbitPoint d (A.ψ ζ) (O ζ) n=O ζ)
    {u : ℂ} (hu : ‖u‖=1) (hPhase : u^(d^n)=u)
    (hLand0 : Tendsto (rayPt (fun p =>globalChi d hd p.1 p.2) (A.ψ 0) u) (𝓝[>] 0) (𝓝 (O 0))) :
    ∀ ζ∈ball (0:ℂ) 1,Tendsto (rayPt (fun p =>globalChi d hd p.1 p.2) (A.ψ ζ) u) (𝓝[>] 0) (𝓝 (O ζ)) := by
  let U := ball (0:ℂ) 1
  letI : ConnectedSpace U := isConnected_iff_connectedSpace.1 ((convex_ball (0:ℂ) 1).isConnected (nonempty_ball.2 one_pos))
  let a : U→ℂ := fun ζ=>A.ψ ζ
  have ha : Continuous a := continuousOn_iff_continuous_domRestrict.1 A.ψ_analytic.continuousOn
  have hHyp : ∀ ζ : U,a ζ∈hyperbolicLocus d := fun ζ=>connectedComponentIn_subset _ _ (A.ψ_maps ζ.2)
  have hM : ∀ ζ : U,a ζ∈multibrotSet d := fun ζ=>attracting_mem_multibrotSet hd (hHyp ζ)
  let W : U→ℂ := fun ζ=>O ζ
  have hWc : Continuous W := continuousOn_iff_continuous_domRestrict.1 hO
  let u₀ : U := ⟨0,mem_ball_self one_pos⟩
  have h := actual_periodic_ray_continues_along_hyperbolic_path hd E hE ha hWc
    hHyp (fun ζ=>hFix ζ ζ.2) hu hn hPhase (t₀:=u₀) hLand0
  exact fun ζ hζ=>h ⟨ζ,hζ⟩

end GeneralMultibrot.UnboundedActualDiskRayLanding
