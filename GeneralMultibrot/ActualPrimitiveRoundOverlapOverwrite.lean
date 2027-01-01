/- Exact round disk overwrite where two global QC maps agree on
an OPEN seam collar. No exceptional seam theorem, no accumulation
of dilatation: each local germ is one of the original two. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualAKLSContactBoundaryBundle
public import GeneralMultibrot.ActualAKLSLocalNetworkGlobalQC
public import GeneralMultibrot.ActualAKLSLocalQCGlobal
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot TauCeti
open GeneralMultibrot.ActualAKLSClosedDiskSew
open GeneralMultibrot.ActualAKLSLocalNetworkGlobalQC
open GeneralMultibrot.ActualAKLSLocalQCGlobal
namespace GeneralMultibrot.ActualPrimitiveRoundOverlapOverwrite
set_option maxHeartbeats 5000000

theorem actual_round_overlap_QC_overwrite {R r s K:ℝ}(hR:0<R)(hr:r<R)(hs:R<s)(hK:1≤K)
    {L J:ℂ≃ₜℂ}{bL bJ:BeltramiCoeff}
    (hL:IsQCAnalytic L bL)(hJ:IsQCAnalytic J bJ)(hLK:bL.K≤K)(hJK:bJ.K≤K)
    (hMatch:∀z:ℂ,r<‖z‖→‖z‖<s→J z=L z):
    ∃G:ℂ≃ₜℂ,∃b:BeltramiCoeff,IsQCAnalytic G b∧b.K≤K∧
      EqOn G J (closedBall (0:ℂ) R)∧EqOn G L (ball (0:ℂ) R)ᶜ:=by
  let U:=ball (0:ℂ) R
  let V:=L ''U
  have hSphere:J ''sphere (0:ℂ) R=L ''sphere (0:ℂ) R:=by
    apply image_congr
    intro z hz
    have he:=mem_sphere_zero_iff_norm.1 hz
    exact hMatch _ (he.symm ▸ hr) (he.symm ▸ hs)
  have hClosed:J ''closedBall (0:ℂ) R=L ''closedBall (0:ℂ) R:=by
    rw[←TauCeti.filledHull_sphere _ hR.le,actual_homeomorph_image_filledHull,
      actual_homeomorph_image_filledHull,hSphere]
  have hOpen:J ''U=V:=by
    have he:=congrArg interior hClosed
    rwa[←J.image_interior,←L.image_interior,interior_closedBall _ hR.ne'] at he
  have hV:IsOpen V:=L.isOpenMap _ isOpen_ball
  have hCl:J ''closure U=closure V:=by rw[J.image_closure,hOpen]
  let D:closure U≃ₜclosure V:=(J.image (closure U)).trans (Homeomorph.setCongr hCl)
  have hDB:∀z:closure U,(z:ℂ)∉U→(D z:ℂ)=L z:=by
    intro z hz
    have hzCl:z.val∈closedBall (0:ℂ) R:=by
      rw[←closure_ball _ hR.ne'];exact z.2
    have hNorm:‖z.val‖=R:=le_antisymm (mem_closedBall_zero_iff.1 hzCl)
      (not_lt.mp (fun h=>hz (mem_ball_zero_iff.2 h)))
    change J z=L z
    exact hMatch _ (hNorm.symm ▸ hr) (hNorm.symm ▸ hs)
  obtain ⟨G,hGC,hGO,hGU⟩:=actual_closed_disk_replacement isOpen_ball hV L rfl D hDB
  have hGJ:EqOn G J (closedBall (0:ℂ) R):=by
    intro z hz
    have hz':z∈closure U:=by rw[closure_ball _ hR.ne'];exact hz
    exact hGC ⟨z,hz'⟩
  have hLocal:∀z:ℂ,∃g:ℂ→ℂ,∃b:BeltramiCoeff,
      IsQCAnalytic g b∧b.K≤K∧g=ᶠ[𝓝 z]G:=by
    intro z
    by_cases hz:‖z‖<R
    · exact ⟨J,bJ,hJ,hJK,Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz))
        (fun w hw=>(hGJ (ball_subset_closedBall hw)).symm)⟩
    · by_cases hz':R<‖z‖
      · exact ⟨L,bL,hL,hLK,Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz')
          (fun w hw=>(hGO (fun h=>not_lt_of_ge hw.le (mem_ball_zero_iff.1 h))).symm)⟩
      · have hEq:‖z‖=R:=le_antisymm (not_lt.mp hz') (not_lt.mp hz)
        have hBand:z∈{w:ℂ|r<‖w‖∧‖w‖<s}:=by rw[Set.mem_setOf_eq,hEq];exact ⟨hr,hs⟩
        have hBandO:IsOpen {w:ℂ|r<‖w‖∧‖w‖<s}:=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        refine ⟨L,bL,hL,hLK,Filter.eventually_of_mem (hBandO.mem_nhds hBand) ?_⟩
        intro w hw
        by_cases hwR:‖w‖≤R
        · exact (hMatch _ hw.1 hw.2).symm.trans (hGJ (mem_closedBall_zero_iff.2 hwR)).symm
        · exact (hGO (fun h=>hwR (mem_ball_zero_iff.1 h).le)).symm
  obtain ⟨b,hG,hb⟩:=actual_qc_of_local_global_comparisons G.isHomeomorph hK hLocal
  exact ⟨G,b,hG,hb,hGJ,hGO⟩
end GeneralMultibrot.ActualPrimitiveRoundOverlapOverwrite
