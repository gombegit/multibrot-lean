module

public import GeneralMultibrot.UniformDynamicalLanding
public import GeneralMultibrot.FiniteHullBoundary
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Basic

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.UniformDynamicalLanding GeneralMultibrot.FiniteCoverExponentialShrink
open GeneralMultibrot.ExternalRaySegmentShrink

namespace GeneralMultibrot.MisiurewiczDynamicalLC

set_option maxHeartbeats 2000000

/-- The continuous uniform ray landing map is onto the actual filled
Julia set at a parameter with empty filled interior, because every
exterior point is genuinely on a ray and the boundary is approachable
from the exterior. -/
theorem landing_map_onto_filled {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
    (hEmpty : interior (filledJuliaSet d c)=∅)
    {L : sphere (0:ℂ) 1→ℂ} (hL : Continuous L)
    (hnear : ∀ ε>0,∃ δ>0,∀ u : sphere (0:ℂ) 1,∀ h∈Ioo (0:ℝ) δ,
        dist (rayPt χ c u h) (L u)<ε) :
    range L=filledJuliaSet d c := by
  have hland : ∀ u : sphere (0:ℂ) 1,Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 (L u)) := by
    intro u
    apply Metric.tendsto_nhds.2
    intro ε hε
    obtain ⟨δ,hδ,hδnear⟩ := hnear ε hε
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hδ).filter_mono nhdsWithin_le_nhds] with h hpos hδ'
    exact hδnear u h ⟨hpos,hδ'⟩
  have hI : frontier (filledJuliaSet d c)=filledJuliaSet d c := by
    rw [frontier,(isClosed_filledJuliaSet hd c).closure_eq,hEmpty,diff_empty]
  have hLsub : range L⊆filledJuliaSet d c := by
    rintro _ ⟨u,rfl⟩
    rw [← hI]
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
  have hGz := (mem_filledJuliaSet_iff_green hd).1 hz
  have hδz : greenPotential d c z<δ := by rw [hGz]; exact hδ
  have hU : ball z (ε/2)∩{x : ℂ | greenPotential d c x<δ}∈𝓝 z :=
    inter_mem (ball_mem_nhds z (half_pos hε)) (hG.continuousAt.eventually (gt_mem_nhds hδz))
  obtain ⟨ρ,hρ,hρU⟩ := Metric.mem_nhds_iff.1 hU
  have hcl : z∈closure (filledJuliaSet d c)ᶜ := by
    rw [closure_compl,hEmpty]
    simp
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

/-- Actual all-degree local connectivity of the Julia set at every
Misiurewicz parameter, and the continuous surjective landing map.
This is a dynamical-plane theorem, not an assertion of MLC. -/
theorem misiurewicz_dynamical_local_connectivity {d m p : ℕ} (hd : 2≤d) (hp : 0<p)
    {c w : ℂ} (hc : c∈multibrotSet d) (hw : orbitPoint d c c m=w)
    (hfix : orbitPoint d c w p=w) (hrep : 1<‖cycleMultiplier d c w p‖) :
    LocallyConnectedSpace (filledJuliaSet d c) ∧
      ∃ L : sphere (0:ℂ) 1→ℂ,Continuous L ∧ range L=filledJuliaSet d c ∧
        ∀ ε>0,∃ δ>0,∀ u : sphere (0:ℂ) 1,∀ h∈Ioo (0:ℝ) δ,
          dist (rayPt (fun p=>GeneralMultibrot.ActualDynamicalBoettcher.globalChi d hd p.1 p.2) c u h) (L u)<ε := by
  obtain ⟨s,hs,R,hR,hcover,N,hN,D,hD,hshrink⟩ :=
    misiurewicz_exponential_preimage_shrink hd hp hc hw hfix hrep
  let C := GeneralMultibrot.ActualDynamicalBoettcher.globalChart d hd
  obtain ⟨t,ht,A,hA,hseg⟩ := actual_ray_segments_shrink hd hc C hD hcover hshrink
  obtain ⟨L,hL,hnear⟩ := uniform_landing_of_segments hd hc C ht hA hN hseg
  have hEmpty := GeneralMultibrot.FinitePostcriticalDynamics.misiurewicz_filled_interior_empty hd hp hw hfix hrep
  have heq := landing_map_onto_filled hd hc C hEmpty hL hnear
  haveI : CompactSpace (sphere (0:ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hLC := GeneralMultibrot.FiniteHullBoundary.locallyConnected_range hL
  rw [heq] at hLC
  exact ⟨hLC,L,hL,heq,hnear⟩

end GeneralMultibrot.MisiurewiczDynamicalLC
