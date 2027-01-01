/- On a genuine closed attracting-basin chart the actual critical
prefix is exactly the modeled marks. Hold for both sides of a root. -/
module
public import GeneralMultibrot.ActualRootPrefixSeparation
public import GeneralMultibrot.ActualNegativeStageC
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.SatelliteTwoCoords
open GeneralMultibrot.SatelliteNegativeMarkQuantitative
open GeneralMultibrot.SatelliteNormalizedHalfPlaneModel GeneralMultibrot.SatelliteComplexDiskNormalization
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2000000

lemma actual_hyperbolic_prefix_chart {d n k:ℕ}(hd:2≤d){c:ℂ}
    (hc:c∈attractingPeriodLocus d n)(A:HyperbolicMultiplierChart d n c)
    {μ:ℂ}(hμ:μ∈ball (0:ℂ) 1){ξ:ℂ}(hξ:‖ξ‖=1){q:ℝ}
    (hq:0<q)(hq1:q<1){Φ Ψ:ℂ→ℂ}
    (hΦ:Conf Φ (fatouComponent d (A.ψ μ) 0))(hΦ0:Φ I=0)
    (hConj:∀ z∈Hp,(criticalIter d (A.ψ μ))^[n] (Φ z)=Φ (normalizedReturn d ξ (radius q) z))
    (hΨ:JordanChart Ψ)(hAgr:EqOn Ψ (Φ∘toHalfPlane (radius q)) (ball 0 1)) :
    let p:=A.ψ μ
    (0:ℂ)∈interior (filledJuliaSet d p) ∧
      (∀ j:ℕ,Ψ (marks d ξ q j)=orbitPoint d p 0 (j*n)) ∧
      ∀ z∈closedBall (0:ℂ) 1,Ψ z∈criticalPrefixSet d p (k*n)→
        ‖z‖<1 ∧ ∃ j<k,z=marks d ξ q j:=by
  intro p
  have hn:=A.center_exact.1
  obtain ⟨hP,hPB,hFix,hMarks⟩:=physical_negative_open_chart (d:=d) (n:=n) hd hξ hq hq1 hΦ hΦ0 hConj
  obtain ⟨_,_,_,_,_,h0,hCycle,hDist,_⟩:=actual_hyperbolic_phase_geometry hd hc A μ hμ
  have hΨB:BijOn Ψ (ball 0 1) (criticalPhase d p 0):=hPB.congr hAgr.symm
  have hM(j:ℕ):‖marks d ξ q j‖<1:=(actual_marks_cont (by omega) hξ j).2 q ⟨hq,hq1⟩
  have hMark(j:ℕ):Ψ (marks d ξ q j)=orbitPoint d p 0 (j*n):=
    (hAgr (mem_ball_zero_iff.2 (hM j))).trans (hMarks j)
  refine ⟨h0,hMark,?_⟩
  intro z hz he
  have hzC:Ψ z∈closure (criticalPhase d p 0):=by
    have h1:z∈closure (ball (0:ℂ) 1):=by rwa [closure_ball _ one_ne_zero]
    have h2:=(hΨ.cont z hz).tendsto
    have h3:Tendsto Ψ (𝓝[ball (0:ℂ) 1] z) (𝓝 (Ψ z)):=h2.mono_left (nhdsWithin_mono _ ball_subset_closedBall)
    haveI : NeBot (𝓝[ball (0:ℂ) 1] z):=mem_closure_iff_nhdsWithin_neBot.1 h1
    exact isClosed_closure.mem_of_tendsto h3 (Filter.Eventually.mono (show ∀ᶠ v in 𝓝[ball (0:ℂ) 1] z,v∈ball (0:ℂ) 1 from self_mem_nhdsWithin) fun v hv=>subset_closure (hΨB.mapsTo hv))
  obtain ⟨i,hi⟩:=he
  change orbitPoint d p 0 (i:ℕ)=Ψ z at hi
  have hInt:Ψ z∈interior (filledJuliaSet d p):=by
    rw [←hi];exact criticalOrbit_interior_iter hd h0 i
  have hzU:Ψ z∈criticalPhase d p 0:=by
    have hcl:closure (criticalPhase d p 0)⊆criticalPhase d p 0 ∪ (interior (filledJuliaSet d p))ᶜ:=by
      simpa [criticalPhase_zero,fatouComponent] using CutTopology.closure_comp (X:=ℂ) isOpen_interior.isClosed_compl (0:ℂ)
    exact (hcl hzC).resolve_right (fun h=>h hInt)
  have hPhase:Ψ z∈criticalPhase d p (i.1 % n):=by
    rw [←hi]
    have hh:orbitPoint d p 0 i∈criticalPhase d p i:=mem_connectedComponentIn (criticalOrbit_interior_iter hd h0 i)
    have heq:criticalPhase d p i=criticalPhase d p (i.1%n):=by
      have heqN:(i.1/n)*n+i.1%n=i.1:=by
        calc _ = i.1%n+n*(i.1/n):=by ring
             _ = i.1:=Nat.mod_add_div i.1 n
      exact (congrArg (criticalPhase d p) heqN.symm).trans (criticalPhase_mul_add hd h0 hCycle _ _)
    exact heq ▸ hh
  have hmod:i.1%n=0:=by
    by_contra hne
    exact (disjoint_left.1 (critical_phase_disjoint hDist (Nat.mod_lt _ hn) hn hne)) hPhase hzU
  have hj:i.1/n<k:=(Nat.div_lt_iff_lt_mul hn).2 (by simpa [Nat.mul_comm] using i.isLt)
  have heq:(i.1/n)*n=i.1:=by
    have h:=Nat.mod_add_div i.1 n
    rwa [hmod,zero_add,Nat.mul_comm] at h
  have heqP:Ψ (marks d ξ q (i.1/n))=Ψ z:=by rw [hMark,heq,hi]
  have hzmark:z=marks d ξ q (i.1/n):=hΨ.inj hz (ball_subset_closedBall (mem_ball_zero_iff.2 (hM _))) heqP.symm
  exact ⟨hzmark.symm ▸ hM _,i.1/n,hj,hzmark⟩
end GeneralMultibrot.ActualMotionQuasisymmetry
