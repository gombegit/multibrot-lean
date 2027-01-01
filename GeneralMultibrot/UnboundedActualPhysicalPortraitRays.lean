/- Genuine dual-coordinate portrait rays: local multiplier µ, global disk ζ. -/
module
public import GeneralMultibrot.ParamRayModel
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.UnboundedActualPhysicalPortraitRays
open UnboundedCuspTheory (CuspDegree)
open UnboundedNearRoot UnboundedNearRoot.Cyc
open ParamRays ActualDynamicalBoettcher ActualLogRayDepth ActualLogRayLocalAnalytic DynamicalBoettcherGlobal
variable [Deg : CuspDegree]
set_option maxHeartbeats 1400000

theorem actual_dual_coordinate_portrait_rays {K Λ : ℝ} (Y : Visits.Sat K Λ) (V : Vert Y.toCyc)
    {c : ℂ} (A : HyperbolicMultiplierChart Deg.d Y.n c)
    (hCont : ContinuousOn Y.ψ (ball 0 1)) (hImage : Y.ψ '' ball 0 1⊆A.ψ '' ball 0 1)
    (hZero : Y.ψ 0=A.ψ 0)
    (hRad : ∀ J : ℝ,0<J→(sJ J).re<Λ→Y.ψ (Real.exp (-1/J))=A.ψ (diskRad J))
    (θ : ℤ→ℝ) (hθP : ∀ j,θ (j+Y.n)=θ j)
    (hθD : ∀ j,∃ m : ℤ,(Deg.d:ℝ)*θ j=θ (j+1)+m)
    (hLand : ∀ j s,s.re<Λ→‖1+Complex.exp s‖<1→
      Tendsto (fun τ : ℝ=>logRay Deg.d Deg.hd (Y.c s) (dp (θ j) τ)) atTop (𝓝 (V.α j s))) :
    ∃ R : Rays Y.toCyc V,
      (∀ j τ μ,R.pt j τ μ=logRay Deg.d Deg.hd (Y.ψ μ) (dp (θ j) τ)) ∧
      ∀ j τ ζ,R.diskPt j τ ζ=logRay Deg.d Deg.hd (A.ψ ζ) (dp (θ j) τ) := by
  have hAm : ∀ ζ∈ball (0:ℂ) 1,A.ψ ζ∈multibrotSet Deg.d :=
    fun ζ hζ=>attracting_mem_multibrotSet Deg.hd (connectedComponentIn_subset _ _ (A.ψ_maps hζ))
  have hYm : ∀ μ∈ball (0:ℂ) 1,Y.ψ μ∈multibrotSet Deg.d := by
    intro μ hμ
    obtain ⟨ζ,hζ,hEq⟩ := hImage (mem_image_of_mem Y.ψ hμ)
    rw [←hEq]
    exact hAm ζ hζ
  have hpos : ∀ τ : ℝ,0<(Deg.d:ℝ)^(-τ) := fun τ=>Real.rpow_pos_of_pos (by exact_mod_cast (show 0<Deg.d from by have := Deg.hd;omega)) _
  let pt := fun j τ μ=>logRay Deg.d Deg.hd (Y.ψ μ) (dp (θ j) τ)
  let ptd := fun j τ ζ=>logRay Deg.d Deg.hd (A.ψ ζ) (dp (θ j) τ)
  let R : Rays Y.toCyc V :=
    { pt:=pt,per:=fun j=>by unfold pt;rw [hθP]
      dyn:=fun j τ s hs hs' =>by
        have hM := hYm _ (mem_ball_zero_iff.2 hs')
        have hEq := Y.c_eq s hs
        have hG : greenPotential Deg.d (Y.c s) 0<(dp (θ j) τ).re := by rw [hEq,greenPotential_zero_of_mem Deg.hd hM,dp_re];exact hpos τ
        change criticalIter Deg.d (Y.c s) (logRay Deg.d Deg.hd (Y.ψ (1+Complex.exp s)) (dp (θ j) τ))=_
        rw [←hEq]
        have h := (actual_bot (Y.c s)).sq _ hG
        rw [show (Deg.d:ℂ)*dp (θ j) τ=dp ((Deg.d:ℝ)*θ j) (τ-1) by simpa using dp_mul (θ j) τ 1] at h
        obtain ⟨m,hm⟩ := hθD j
        rw [hm,dp_add_int,(actual_bot (Y.c s)).per_int (by rw [hEq,greenPotential_zero_of_mem Deg.hd hM,dp_re];exact hpos _) ] at h
        simpa [pt,hEq] using h
      cont:=fun j=>by
        let Q : ℝ × ℂ → ℂ × ℂ := fun p =>(Y.ψ p.2,Complex.exp (dp (θ j) p.1))
        let U : Set (ℝ × ℂ) := {p | ‖p.2‖ < 1}
        have hQ : ContinuousOn Q U := (hCont.comp continuous_snd.continuousOn (fun p hp=>mem_ball_zero_iff.2 hp)).prodMk
          ((Complex.continuous_exp.comp ((dp_cont (θ j)).comp continuous_fst)).continuousOn)
        have hMap : MapsTo Q U (dynamicalRound Deg.d) := by
          intro p hp
          change Real.exp (greenPotential Deg.d (Y.ψ p.2) 0)<‖Complex.exp (dp (θ j) p.1)‖
          rw [greenPotential_zero_of_mem Deg.hd (hYm _ (mem_ball_zero_iff.2 hp)),Complex.norm_exp,Real.exp_lt_exp,dp_re]
          exact hpos _
        exact (globalChart Deg.d Deg.hd).chi_cont.comp hQ hMap
      diff:=fun j τ μ hμ hnear=>by
        have hψ := Y.ψ_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 hnear))
        have hG : greenPotential Deg.d (Y.ψ μ) 0<(dp (θ j) τ).re := by
          rw [greenPotential_zero_of_mem Deg.hd (hYm μ (mem_ball_zero_iff.2 hμ)),dp_re];exact hpos _
        exact (logRay_analyticAt_moving Deg.hd hψ hG).differentiableAt
      diskPt:=ptd
      disk_diff:=fun j τ ζ hζ=>by
        have hG : greenPotential Deg.d (A.ψ ζ) 0<(dp (θ j) τ).re := by
          rw [greenPotential_zero_of_mem Deg.hd (hAm ζ hζ),dp_re];exact hpos _
        exact (logRay_analyticAt_moving Deg.hd (A.ψ_analytic ζ hζ) hG).differentiableAt.differentiableWithinAt
      disk_center:=fun j τ=>by unfold ptd pt;rw [hZero]
      disk_radial:=fun j τ J hJ hs=>by unfold ptd pt;rw [hRad J hJ hs]
      green:=fun j τ s hs hs'=>by
        have hEq := Y.c_eq s hs
        have hM := hYm _ (mem_ball_zero_iff.2 hs')
        have hG : greenPotential Deg.d (Y.c s) 0<(dp (θ j) τ).re := by rw [hEq,greenPotential_zero_of_mem Deg.hd hM,dp_re];exact hpos _
        change HasGreen (Y.c s) (logRay Deg.d Deg.hd (Y.ψ (1+Complex.exp s)) (dp (θ j) τ)) ((Deg.d:ℝ)^(-τ))
        rw [←hEq,←dp_re (θ j) τ,←logRay_potential Deg.hd hG]
        exact (actual_bot (Y.c s)).lim _
      land:=fun j s hs hs'=>by simpa [pt,Y.c_eq s hs] using hLand j s hs hs'
      c_le:=fun s hs hs'=>by rw [Y.c_eq s hs];exact mem_closedBall_zero_iff.1 (multibrotSet_subset_closedBall Deg.hd (hYm _ (mem_ball_zero_iff.2 hs'))) }
  exact ⟨R,fun _ _ _=>rfl,fun _ _ _=>rfl⟩

end GeneralMultibrot.UnboundedActualPhysicalPortraitRays
