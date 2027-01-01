module

public import GeneralMultibrot.FiniteBoundaryExtension
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-! Actual normalized multiplier charts extend continuously to the closed
disk by the finite resultant fibers and compact parameter/periodic-point
relation. No MLC or injectivity on the boundary is assumed. -/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot
open FiniteBoundaryExtension

set_option maxHeartbeats 1000000

theorem HyperbolicMultiplierChart.continuous_closedDisk_extension {d p : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c) :
    ∃ F : ℂ→ℂ, ContinuousOn F (closedBall 0 1) ∧ EqOn F A.ψ (ball 0 1) ∧
      F '' closedBall 0 1 = closure (connectedComponentIn (hyperbolicLocus d) c) ∧
      F '' sphere 0 1 = frontier (connectedComponentIn (hyperbolicLocus d) c) ∧
      ∀ ζ∈closedBall (0:ℂ) 1,∃ z : ℂ,
        PeriodicPointOfPeriod d (F ζ) z p ∧ cycleMultiplier d (F ζ) z p=ζ^(d-1) := by
  let H := connectedComponentIn (hyperbolicLocus d) c
  let K := closure H
  let U := ball (0:ℂ) 1
  let D := closedBall (0:ℂ) 1
  have hK : IsCompact K := isCompact_hyperbolicComponent_closure hd c
  have hU : IsOpen U := isOpen_ball
  have hH : IsOpen H := isOpen_hyperbolicComponent d c
  have hcL : c∈hyperbolicLocus d := by
    obtain ⟨z,hz,hm⟩ := hc
    exact ⟨p,z,hz.periodic,hm⟩
  have hperiod : H⊆attractingPeriodLocus d p :=
    attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hcL) hc
  have hp : 0<p := by obtain ⟨z,hz,hm⟩ := hc; exact hz.1
  let Q : Set (ℂ × (ℂ × ℂ)) :=
    (D ×ˢ (K ×ˢ closedBall (0:ℂ) 2)) ∩
      {v | orbitPoint d v.2.1 v.2.2 p=v.2.2} ∩
      {v | cycleMultiplier d v.2.1 v.2.2 p=v.1^(d-1)}
  have hQ : IsCompact Q :=
    (((isCompact_closedBall (0:ℂ) (1:ℝ)).prod
       (hK.prod (isCompact_closedBall (0:ℂ) (2:ℝ)))).inter_right
      (isClosed_eq ((continuous_orbitPoint_joint d p).comp continuous_snd)
        (continuous_snd.comp continuous_snd))).inter_right
      (isClosed_eq ((continuous_cycleMultiplier_joint d p).comp continuous_snd)
        (continuous_fst.pow _))
  let R : Set (ℂ × ℂ) := (fun v : ℂ × (ℂ × ℂ)=>(v.1,v.2.1)) '' Q
  have hR : IsClosed R := (hQ.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).isClosed
  have hgraph : ∀ ζ∈U,(ζ,A.ψ ζ)∈R := by
    intro ζ hζ
    have hψH := A.ψ_maps hζ
    obtain ⟨z,hz,hm⟩ := hperiod hψH
    have hψK : A.ψ ζ∈K := subset_closure hψH
    have hzB : z∈closedBall (0:ℂ) 2 := mem_closedBall_zero_iff.2
      (norm_periodicPoint_over_hyperbolicComponent_closure hd hψK hz.periodic)
    have he : cycleMultiplier d (A.ψ ζ) z p=ζ^(d-1) :=
      (attractingMultiplier_eq_of_exact_attracting hd hz hm).symm.trans (A.normalize ζ hζ)
    exact ⟨(ζ,A.ψ ζ,z),⟨⟨⟨ball_subset_closedBall hζ,hψK,hzB⟩,hz.periodic.2⟩,he⟩,rfl⟩
  have hfin : ∀ ζ∈D,{y : ℂ | (ζ,y)∈R}.Finite := by
    intro ζ hζ
    refine (finite_parameters_of_period_multiplier hd hp (ζ^(d-1))).subset ?_
    intro y hy
    obtain ⟨⟨ζ',y',z⟩,hq,he⟩ := hy
    change (ζ',y')=(ζ,y) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨z,⟨hp,hq.1.2⟩,hq.2⟩
  obtain ⟨F,hF,hEq,hmap,hrel⟩ := exists_continuous_closedDisk_extension hK A.ψ_analytic.continuousOn
    (fun ζ hζ=>subset_closure (A.ψ_maps hζ)) hR hgraph hfin
  have himage : F '' D=K := by
    apply Subset.antisymm (image_subset_iff.2 hmap)
    have hclosed : IsClosed (F '' D) := ((isCompact_closedBall (0:ℂ) (1:ℝ)).image_of_continuousOn hF).isClosed
    apply closure_minimal (fun y hy=>?_) hclosed
    have hχ := A.χ_maps hy
    exact ⟨A.χ y,ball_subset_closedBall hχ,(hEq hχ).trans (A.right_inverse hy)⟩
  have hboundary : ∀ ζ∈sphere (0:ℂ) 1,F ζ∉H := by
    intro ζ hζ hmem
    have hζD : ζ∈D := sphere_subset_closedBall hζ
    have hζcl : ζ∈closure U := by rwa [closure_ball _ (by norm_num : (1:ℝ)≠0)]
    have : (𝓝[U] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hζcl
    have hlim : Tendsto F (𝓝[U] ζ) (𝓝 (F ζ)) :=
      ((hF ζ hζD).mono ball_subset_closedBall).tendsto
    have hχ := (A.χ_analytic (F ζ) hmem).continuousAt.tendsto
    have he : (fun w=>A.χ (F w)) =ᶠ[𝓝[U] ζ] id := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [hEq hw]
      exact A.left_inverse hw
    have hζeq : A.χ (F ζ)=ζ :=
      tendsto_nhds_unique ((hχ.comp hlim).congr' he)
        (show Tendsto (id:ℂ→ℂ) (𝓝[U] ζ) (𝓝 ζ) from nhdsWithin_le_nhds)
    have hχU := A.χ_maps hmem
    rw [hζeq] at hχU
    have h1 := mem_ball_zero_iff.1 hχU
    have h2 := mem_sphere.1 hζ
    rw [dist_zero_right] at h2
    linarith
  have hfront : F '' sphere (0:ℂ) 1=frontier H := by
    rw [hH.frontier_eq]
    apply Subset.antisymm
    · rintro _ ⟨ζ,hζ,rfl⟩
      exact ⟨hmap (sphere_subset_closedBall hζ),hboundary ζ hζ⟩
    · rintro y ⟨hyK,hyH⟩
      have hyImg : y∈F '' D := by rw [himage]; exact hyK
      obtain ⟨ζ,hζD,rfl⟩ := hyImg
      have hζn : ‖ζ‖≤1 := mem_closedBall_zero_iff.1 hζD
      have hζeq : ‖ζ‖=1 := by
        by_contra hn
        have hζU : ζ∈U := mem_ball_zero_iff.2 (lt_of_le_of_ne hζn hn)
        apply hyH
        rw [hEq hζU]
        exact A.ψ_maps hζU
      exact ⟨ζ,by rwa [mem_sphere,dist_zero_right],rfl⟩
  refine ⟨F,hF,hEq,himage,hfront,fun ζ hζ=>?_⟩
  obtain ⟨⟨ζ',a,z⟩,hq,he⟩ := hrel ζ hζ
  change (ζ',a)=(ζ,F ζ) at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨z,⟨hp,hq.1.2⟩,hq.2⟩

/-- The actual hyperbolic-component boundary is a continuous image of
a circle, hence connected, in every degree. -/
theorem HyperbolicMultiplierChart.connected_boundary {d p : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c) :
    IsConnected (frontier (connectedComponentIn (hyperbolicLocus d) c)) := by
  obtain ⟨F,hF,_,_,hfront,_⟩ := A.continuous_closedDisk_extension hd hc
  rw [← hfront]
  exact (isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0:ℂ) (by norm_num : 0≤(1:ℝ))).image _
    (hF.mono sphere_subset_closedBall)

end GeneralMultibrot
