module

public import GeneralMultibrot.CenterExponentialExpansion
public import GeneralMultibrot.ExteriorBoundarySegmentShrink
public import GeneralMultibrot.UniformDynamicalLanding
public import GeneralMultibrot.FiniteHullBoundary
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Basic
public import GeneralMultibrot.ActualPeriodicParameterLanding

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.CenterExponentialExpansion GeneralMultibrot.ExteriorBoundarySegmentShrink
open GeneralMultibrot.UniformDynamicalLanding GeneralMultibrot.ActualPeriodicParameterLanding

namespace GeneralMultibrot.CenterDynamicalLC

set_option maxHeartbeats 2000000

/-- A center has a genuinely finite critical orbit contained entirely
in the open attracting basin; this is derived from its critical
periodicity, not assumed in addition. -/
theorem center_finite_interiority {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) :
    (range fun j=>criticalOrbit d c j).Finite ∧
      (∀ j,criticalOrbit d c j∈interior (filledJuliaSet d c)) ∧ c∈multibrotSet d := by
  have hp := ExactPeriodicPoint.periodic hc
  have h0 : orbitPoint d c 0 p=0 := hp.2
  have hmult : cycleMultiplier d c 0 p=0 :=
    (cycleMultiplier_eq_zero_iff hd c 0 p).2 ⟨0,hp.1,by simp⟩
  have hInt := attracting_point_interior_filled hd hp (show ‖cycleMultiplier d c 0 p‖<1 by simp [hmult])
  have hAll : ∀ j,criticalOrbit d c j∈interior (filledJuliaSet d c) := by
    intro j
    exact (GeneralMultibrot.LittleCycleDensity.iterate_interior_iff hd c j 0).2 hInt
  have hFix : ∀ k : ℕ,orbitPoint d c 0 (p*k)=0 := by
    intro k
    unfold orbitPoint
    rw [iterate_mul]
    exact Function.iterate_fixed h0 k
  have hRed : ∀ j : ℕ,criticalOrbit d c j=criticalOrbit d c (j%p) := by
    intro j
    change orbitPoint d c 0 j=orbitPoint d c 0 (j%p)
    nth_rw 1 [← Nat.mod_add_div j p]
    rw [orbitPoint_add,hFix]
  have hFin : (range fun j=>criticalOrbit d c j).Finite := by
    apply ((Finset.range p).finite_toSet.image (fun j=>criticalOrbit d c j)).subset
    rintro _ ⟨j,rfl⟩
    exact ⟨j%p,Finset.mem_range.2 (Nat.mod_lt j hp.1),(hRed j).symm⟩
  exact ⟨hFin,hAll,(mem_multibrotSet_iff_zero_mem_filled d c).2 (interior_subset hInt)⟩

/-- Uniform landing maps onto the true Julia boundary without assuming empty filled interior. -/
theorem landing_map_onto_frontier {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    {L : sphere (0:ℂ) 1→ℂ} (hL : Continuous L)
    (hnear : ∀ ε>0,∃ δ>0,∀ u : sphere (0:ℂ) 1,∀ h∈Ioo (0:ℝ) δ,
        dist (rayPt χ c u h) (L u)<ε) :
    range L=frontier (filledJuliaSet d c) := by
  have hland : ∀ u : sphere (0:ℂ) 1,Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 (L u)) := by
    intro u
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hδnear⟩ := hnear ε hε
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds] with h hpos hδ'
    exact hδnear u h ⟨hpos,hδ'⟩
  have hLsub : range L⊆frontier (filledJuliaSet d c) := by
    rintro _ ⟨u,rfl⟩
    exact landing_mem_boundary hd C hc (mem_sphere_zero_iff_norm.1 u.property) (hland u)
  haveI : CompactSpace (sphere (0:ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hClosed : IsClosed (range L) := (isCompact_range hL).isClosed
  refine Subset.antisymm hLsub ?_
  intro z hz
  rw [← hClosed.closure_eq]
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨δ,hδ,hnear'⟩ := hnear (ε/2) (half_pos hε)
  have hG : Continuous (greenPotential d c) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hGz := (mem_filledJuliaSet_iff_green hd).1 ((isClosed_filledJuliaSet hd c).frontier_subset hz)
  have hδz : greenPotential d c z<δ := by rw [hGz]; exact hδ
  have hU : ball z (ε/2)∩{x : ℂ | greenPotential d c x<δ}∈𝓝 z :=
    inter_mem (ball_mem_nhds z (half_pos hε)) (hG.continuousAt.eventually (gt_mem_nhds hδz))
  obtain ⟨ρ,hρ,hρU⟩ := Metric.mem_nhds_iff.1 hU
  have hcl : z∈closure (filledJuliaSet d c)ᶜ := by
    rw [frontier_eq_closure_inter_closure] at hz
    exact hz.2
  obtain ⟨y,hy,hyρ⟩ := Metric.mem_closure_iff.1 hcl ρ hρ
  have hyU := hρU (mem_ball.2 (by rwa [dist_comm]))
  have hyG : 0<greenPotential d c y := by
    have h0 := greenPotential_nonneg d hd c y
    by_contra! h
    exact hy ((mem_filledJuliaSet_iff_green hd).2 (le_antisymm h h0))
  have hyDom : (c,y)∈dynamicalDomain d := by
    change greenPotential d c 0<greenPotential d c y
    rwa [greenPotential_zero_of_mem hd hc]
  let h := greenPotential d c y
  let w := φ (c,y)
  have hw : ‖w‖=Real.exp h := C.phi_norm (c,y) hyDom
  let u := w/(Real.exp h:ℂ)
  have hu : ‖u‖=1 := by
    dsimp [u]
    rw [norm_div,hw,norm_real,Real.norm_of_nonneg (Real.exp_pos h).le,div_self (Real.exp_pos h).ne']
  have hEq : rayPt χ c u h=y := by
    unfold rayPt
    rw [show (Real.exp h:ℂ)*u=w by dsimp [u]; field_simp]
    exact C.chi_phi (c,y) hyDom
  let U : sphere (0:ℂ) 1 := ⟨u,mem_sphere_zero_iff_norm.2 hu⟩
  have hDist := hnear' U h ⟨hyG,hyU.2⟩
  change dist (rayPt χ c u h) (L U)<ε/2 at hDist
  rw [hEq] at hDist
  refine ⟨L U,mem_range_self U,?_⟩
  have htri := dist_triangle z y (L U)
  have hyz := mem_ball.1 hyU.1
  rw [dist_comm z y] at htri
  exact htri.trans_lt (by linarith)

/-- Actual Julia local connectivity and continuous landing of every
exterior phase at all superattracting centers, in general degree. -/
theorem center_dynamical_local_connectivity {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : IsCenter d c p) :
    LocallyConnectedSpace (frontier (filledJuliaSet d c)) ∧
      ∃ L : sphere (0:ℂ) 1→ℂ,Continuous L ∧ range L=frontier (filledJuliaSet d c) ∧
        ∀ ε>0,∃ δ>0,∀ u : sphere (0:ℂ) 1,∀ h∈Ioo (0:ℝ) δ,
          dist (rayPt (fun p=>GeneralMultibrot.ActualDynamicalBoettcher.globalChi d hd p.1 p.2) c u h) (L u)<ε := by
  obtain ⟨hFin,hPO,hMc⟩ := center_finite_interiority hd hc
  obtain ⟨s,hs,R,hR,hcover,N,hN,D,hD,hshrink⟩ :=
    center_exponential_disk_components hd c hFin (fun j _=>hPO j)
  let C := GeneralMultibrot.ActualDynamicalBoettcher.globalChart d hd
  obtain ⟨t,ht,A,hA,hseg⟩ := actual_ray_boundary_segments_shrink hd hMc C hD hcover hshrink
  obtain ⟨L,hL,hnear⟩ := uniform_landing_of_segments hd hMc C ht hA hN hseg
  have heq := landing_map_onto_frontier hd hMc C hL hnear
  haveI : CompactSpace (sphere (0:ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hLC := GeneralMultibrot.FiniteHullBoundary.locallyConnected_range hL
  rw [heq] at hLC
  exact ⟨hLC,L,hL,heq,hnear⟩

end GeneralMultibrot.CenterDynamicalLC
