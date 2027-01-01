/- Complete uniform collar data for the genuine normalized target
middle. A fixed smaller ordinary closed disk is chosen within every
real disjoint inner half-funnel, with quantitative metric margin.
The outer low-radius theorem puts both all those disks and the
entire projected Hull in one compact disk of radius <1. -/
module
public import GeneralMultibrot.ActualOuterHalfFunnelRadius
public import GeneralMultibrot.ActualBoundedFunnelFamily
public import GeneralMultibrot.ActualRoundNestedDiskInclusion
public import GeneralMultibrot.ActualPhysicalCenterPacking
public import GeneralMultibrot.ActualGlobalGeodesicMiddle
public import GeneralMultibrot.ActualClosedOrdinaryDiskFull
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPrimitiveFixedHeightCollar
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_normalized_target_middle_collars {q:ℕ}
    {B L r δ:ℝ}(hB:0<B)(hL0:0≤L)(hr:0<r)(hr1:r<1)(hδ:0<δ)
    (hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃R τ:ℝ,0<R∧R<1∧0<τ∧∀(Z:Fin q→Set ℂ)
      (hZc:∀i,IsCompact (Z i))(hZconn:∀i,IsPreconnected (Z i))
      (hZf:∀i,IsPreconnected (Z i)ᶜ)(hZn:∀i,(Z i).Nontrivial)
      (hZd:Pairwise (Disjoint on Z))(hZr:∀i,Z i⊆closedBall (0:ℂ) r)
      (hDiam:∀i,δ≤Metric.diam (Z i))
      {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
      (H:Sys (ball (0:ℂ) 1\⋃i,Z i) (physicalF (ball (0:ℂ) 1) Z) P h)
      {φ θ:Fin q→ℂ→ℂ}(E:∀i,ExteriorPair (Z i) (φ i) (θ i))
      (A:∀i,UniversalEnd (ball (0:ℂ) 1\⋃j,Z j) (𝓝ˢ (Z i)) (θ i) (P (some i)) (h (some i)))
      (hWidths:∀i,(h (some i))⁻¹≤B)
      (hOnto:∀t>0,∃ O∈outerF (ball (0:ℂ) 1),O∩(ball (0:ℂ) 1\⋃i,Z i)⊆P none '' S (min t (h none))),
      ∃ W C:Fin q→Set ℂ,
        (∀i,TauCeti.IsJordanDomain (W i)∧Z i⊆C i∧C i⊆W i∧
          IsCompact (C i)∧IsPreconnected (C i)ᶜ∧C i⊆closedBall (0:ℂ) R∧
          ∀z∈Z i,ball z τ⊆C i)∧Pairwise (Disjoint on W)∧Pairwise (Disjoint on C)∧
        ∀w∈actualPhysicalMiddle (Y:=ball (0:ℂ) 1\⋃i,Z i) P h,
          ‖w‖≤R∧∀i,w∉C i:=by
  let m:ℝ:=-Real.log r/(2*π)
  let ρ₀:=Real.exp (-(2*π*(m/2)))
  let R:=max r ρ₀
  have hm:0<m:=div_pos (neg_pos.2 (Real.log_neg hr hr1)) (by positivity)
  have hρ₀:ρ₀<1:=Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos Real.two_pi_pos (half_pos hm)))
  have hR:0<R:=hr.trans_le (le_max_left _ _)
  have hR1:R<1:=max_lt hr1 hρ₀
  let y:=1/(4*B)
  have hy:0<y:=by dsimp[y];positivity
  let e:=Real.exp (-(32*π*L^2/y+1))
  let ρ:=1+e/2
  have he:0<e:=Real.exp_pos _
  have hρ:1<ρ:=by dsimp[ρ];linarith
  let η:=Real.exp (-(2*π*roundEnergyBound ρ L+1))
  let τ:=η/2*δ
  have hη:0<η:=Real.exp_pos _
  have hτ:0<τ:=by dsimp[τ];positivity
  refine ⟨R,τ,hR,hR1,hτ,?_⟩
  intro Z hZc hZconn hZf hZn hZd hZr hDiam P h H φ θ E A hWidths hOnto
  let X:=ball (0:ℂ) 1\⋃i,Z i
  have hY:∀i,X⊆(Z i)ᶜ:=fun i z hz hh=>hz.2 (mem_iUnion.2 ⟨i,hh⟩)
  have hyh:∀i,y<h (some i)/2:=by
    intro i
    have hi:=H.pos (some i)
    have HH:1/(B:ℝ)≤h (some i):=by
      apply (div_le_iff₀ hB).2
      have H':(h (some i))⁻¹*h (some i)≤B*h (some i):=
        mul_le_mul_of_nonneg_right (hWidths i) hi.le
      rwa [inv_mul_cancel₀ hi.ne',mul_comm] at H'
    dsimp[y]
    have h1:1/(4*B)=(1/B)/4:=by ring
    rw [h1]
    linarith [one_div_pos.2 hB]
  obtain ⟨W,hW,hWdis⟩:=actual_sys_disjoint_uniform_collars H (some:Fin q→Option (Fin q))
    (Option.some_injective (Fin q)) hZc hZconn hZf hZn hZd hY E A hy hyh hL0 hL
  let C:=fun i:Fin q=>closedOrdinaryDisk (Z i) (θ i) ρ
  have hCZ(i:Fin q):IsCompact (C i)∧IsPreconnected (C i)∧Z i⊆C i:=
    actual_closed_ordinary_disk (hZc i) (hZconn i) (hZn i).nonempty (E i) hρ
  have hCF(i:Fin q):IsPreconnected (C i)ᶜ:=actual_closed_ordinary_disk_full (E i) hρ
  have hCW(i:Fin q):C i⊆W i:=by
    intro z hz
    have hSmall:roundInside (Z i) (θ i) (1+e)⊆W i:=by
      rw [actual_round_inside_eq (E i)]
      exact (hW i).2.2.1
    apply hSmall
    rw [ordinaryNorm_roundInside_eq (by linarith :1<1+e)]
    exact (show ordinaryNorm (Z i) (θ i) z≤ρ from hz).trans_lt (by dsimp[ρ];linarith)
  have hCdis:Pairwise (Disjoint on C):=fun i j hn=>(hWdis hn).mono (hCW i) (hCW j)
  have hUnion:⋃i,Z i⊆closedBall (0:ℂ) r:=iUnion_subset hZr
  have hOuter:∀w∈ball (0:ℂ) 1,ρ₀<‖w‖→w∈P none '' S (h none/2):=
    (actual_outer_half_funnel_radius hr hr1 hUnion (H.af none) hOnto).2
  have hWR(i:Fin q):W i⊆closedBall (0:ℂ) R:=by
    intro z hz
    rw [(hW i).2.1] at hz
    rcases hz with hz|⟨w,hw,rfl⟩
    · exact closedBall_subset_closedBall (le_max_left _ _) (hZr i hz)
    · have hwHalf:w∈S (h (some i)/2):=⟨hw.1,hw.2.trans (hyh i)⟩
      have hwD:(P (some i)) w∈ball (0:ℂ) 1:=((A i).af.maps
        (CanonicalIdeal.half_sub (H.pos (some i)) hwHalf)).1
      apply mem_closedBall_zero_iff.2
      by_contra! HH
      obtain ⟨v,hv,heq⟩:=hOuter _ hwD ((le_max_right r ρ₀).trans_lt HH)
      have Er:=actual_sys_half_distinct H hwHalf hv heq.symm
      cases Er
  have hBall(i:Fin q)(z:ℂ)(hz:z∈Z i):ball z τ⊆C i:=by
    intro w hw
    by_contra hn
    have hOut:w∉roundInside (Z i) (θ i) ρ:=fun H=>hn (by
      rw [ordinaryNorm_roundInside_eq hρ] at H
      exact (show ordinaryNorm (Z i) (θ i) w<ρ from H).le)
    have hSep:=actual_round_inside_metric_separation (hZc i) (hZconn i) (hZn i).nonempty (E i) hρ hL0 hL
    have H:=actual_collar_external_center_separation hη hSep hz hOut
    exact not_lt_of_ge ((mul_le_mul_of_nonneg_left (hDiam i) (by positivity :0≤η/2)).trans H)
      (by simpa [dist_comm] using mem_ball.1 hw)
  refine ⟨W,C,fun i=>⟨(hW i).1,(hCZ i).2.2,hCW i,(hCZ i).1,hCF i,(hCW i).trans (hWR i),hBall i⟩,
    hWdis,hCdis,?_⟩
  intro w hw
  constructor
  · by_contra! HH
    exact hw.2 (mem_iUnion.2 ⟨none,hOuter _ hw.1.1 ((le_max_right r ρ₀).trans_lt HH)⟩)
  · intro i hc
    have hWi:=hCW i hc
    rw [(hW i).2.1] at hWi
    rcases hWi with hz|⟨v,hv,he⟩
    · exact hw.1.2 (mem_iUnion.2 ⟨i,hz⟩)
    · exact hw.2 (mem_iUnion.2 ⟨some i,⟨v,⟨hv.1,hv.2.trans (hyh i)⟩,he⟩⟩)

end GeneralMultibrot.ActualNormalizedFilledEnd
