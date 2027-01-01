/- Genuine uniform QC lifting of a prescribed boundary comparison
through two actual normalized marked degree-d return maps.
The adjustment of the target collar is a single constant dth
root of unity, so no marked boundary information is lost. -/
module
public import GeneralMultibrot.ActualAKLSPhysicalTube

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot.ActualAKLSPhysicalTube GeneralMultibrot.ActualAKLSOneDiskLift
open GeneralMultibrot.ActualAKLSBlaschkeCollar GeneralMultibrot.ActualAKLSBlaschkeFamily
open GeneralMultibrot.ActualAKLSBlaschkeBoundaryLift GeneralMultibrot.ActualAKLSQCLocalDistortion
open GeneralMultibrot.ActualAKLSPowerQCLift
namespace GeneralMultibrot.ActualAKLSPrescribedDiskLift
set_option maxHeartbeats 3000000

/-- All actual normalized return pairs use the SAME cutoff and
outer tubing dilatation, and exact boundary lifts preserve the
disk-local bound K as soon as K ≥ Δ². -/
theorem actual_uniform_prescribed_disk_lift {d:ℕ}(hd:2 ≤ d){p:ℝ}(hp:0 ≤ p)(hp₁:p < 1):
    ∃r∈Ioo (0:ℝ) 1,∃Δ ≥ 1,∀K ≥ Δ^2,
    ∀i j:ReturnParams p,∀{H h:ℂ→ℂ}{b:NoWanderingDomains.BeltramiCoeff},
      NoWanderingDomains.IsQCAnalytic H b→
      BijOn H (ball (0:ℂ) 1) (ball 0 1)→
      (∀z:ℂ,‖z‖ ≤ r → H z=z) → DiskDistortion H K→
      ContinuousOn h (sphere (0:ℂ) 1) → MapsTo h (sphere (0:ℂ) 1) (sphere 0 1)→
      (∀z∈sphere (0:ℂ) 1,markedBlaschke d j.1.1 j.1.2 (h z)=H (markedBlaschke d i.1.1 i.1.2 z))→
      ∃G:ℂ→ℂ,∃bG:NoWanderingDomains.BeltramiCoeff,
        NoWanderingDomains.IsQCAnalytic G bG∧BijOn G (ball (0:ℂ) 1) (ball 0 1)∧
        (∀z:ℂ,‖z‖ ≤ r → G z=z)∧DiskDistortion G K∧EqOn G h (sphere (0:ℂ) 1):=by
  obtain ⟨s,hs,r,hr,Δ,hΔ,hTube⟩:=actual_uniform_physical_Blaschke_tubes hd hp hp₁
  have hs₀:0 < s:=hp.trans_lt hs.1
  have hr₀:0 < r:=(pow_pos hs₀ d).trans hr.1
  refine ⟨r,⟨hr₀,hr.2⟩,Δ,hΔ,?_⟩
  intro K hKΔ i j H h b hH hHD hHfix hHdist hh hhM hLift
  have hK:1 ≤ K:=by nlinarith [sq_nonneg (Δ-1)]
  obtain ⟨A,hAS,hAE,hAF⟩:=hTube i
  obtain ⟨B,hBS,hBE,hBG⟩:=hTube j
  obtain ⟨L,bL,hL,_,hPow,hLf,_⟩:=actual_power_qc_lift hd hH hr₀
    (fun z hz=>hHfix z (mem_ball_zero_iff.1 hz).le)
  let S:=sphere (0:ℂ) 1
  let Hh:=hH.1.1.homeomorph H
  have hHh:⇑Hh=H:=by funext z;exact IsHomeomorph.homeomorph_apply _ _ _
  have hHS:Hh '' S=S:=by
    change Hh '' sphere (0:ℂ) 1=sphere (0:ℂ) 1
    rw [←frontier_ball (0:ℂ) one_ne_zero,Hh.image_frontier,hHh,hHD.image_eq,frontier_ball (0:ℂ) one_ne_zero]
  have hLm:MapsTo L S S:=by
    intro w hw
    have hwN:=mem_sphere_zero_iff_norm.1 hw
    have hwP:w^d∈S:=mem_sphere_zero_iff_norm.2 (by rw [norm_pow,hwN,one_pow])
    have hHw:H (w^d)∈S:=by rw [←hHh,←hHS];exact mem_image_of_mem _ hwP
    have hLpow:‖L w‖^d=1:=by rw [←norm_pow,hPow,mem_sphere_zero_iff_norm.1 hHw]
    have hLn:‖L w‖=1:=by
      rcases lt_trichotomy ‖L w‖ 1 with h'|h'|h'
      · exact False.elim ((pow_lt_one₀ (norm_nonneg _) h' (by omega:d ≠ 0)).ne hLpow)
      · exact h'
      · exact False.elim ((one_lt_pow₀ h' (by omega:d ≠ 0)).ne' hLpow)
    exact mem_sphere_zero_iff_norm.2 hLn
  obtain ⟨ζ,hζ,hζEq⟩:=actual_boundary_lift_root_phase (show 0 < d by omega) hAS hBS hLm
    hL.1.1.continuous hAF hBG hPow hh hhM hLift
  have hζ0:ζ ≠ 0:=by intro he;rw [he,zero_pow (by omega:d ≠ 0)] at hζ;exact zero_ne_one hζ
  have hζNorm:‖ζ‖=1:=by
    have he:=congrArg norm hζ
    rw [norm_pow,norm_one] at he
    rcases lt_trichotomy ‖ζ‖ 1 with h'|h'|h'
    · exact False.elim ((pow_lt_one₀ (norm_nonneg _) h' (by omega:d ≠ 0)).ne he)
    · exact h'
    · exact False.elim ((one_lt_pow₀ h' (by omega:d ≠ 0)).ne' he)
  let j':ReturnParams p:=⟨(j.1.1,j.1.2/ζ),⟨j.2.1,mem_sphere_zero_iff_norm.2
    (by rw [norm_div,familyParam_unit p j,hζNorm,div_one])⟩⟩
  obtain ⟨B',hB'S,hB'E,hB'G⟩:=hTube j'
  obtain ⟨bN,hN,hND,hNfix,hNdist⟩:=actual_one_marked_disk_lift_of_power hd hs₀ hs.2 hr.1 hr.2 hΔ hK
    A B' hH hHD hHfix hHdist hL hPow hLf
  refine ⟨B'.A ∘ L ∘ A.A.symm,bN,hN,hND,hNfix,?_,?_⟩
  · simpa only [max_eq_left hKΔ] using hNdist
  · intro z hz
    obtain ⟨w,hw,he⟩:=show z∈A.A '' S from hAS ▸ hz
    subst z
    change B'.A (L (A.A.symm (A.A w)))=h (A.A w)
    rw [A.A.symm_apply_apply,hζEq w hw,hB'E _ (hLm hw)]
    have hζL:ζ*L w∈S:=mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul,hζNorm,mem_sphere_zero_iff_norm.1 (hLm hw),mul_one])
    rw [hBE _ hζL]
    change markedCollar d j.1.1 (j.1.2/ζ) (L w)=markedCollar d j.1.1 j.1.2 (ζ*L w)
    rw [actual_marked_collar_phase_adjust (norm_ne_zero_iff.1 ((familyParam_unit p j).trans_ne one_ne_zero)) hζ0,mul_comm]

end GeneralMultibrot.ActualAKLSPrescribedDiskLift
