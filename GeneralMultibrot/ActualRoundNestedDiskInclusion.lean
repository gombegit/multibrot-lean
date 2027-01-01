/- A sufficiently small genuine descendant's whole ordinary exterior
disk lies in the parent's smaller ordinary disk, without assuming a
continuous exterior boundary map or a full Hausdorff limit. -/
module
public import GeneralMultibrot.ActualNestedSiblingShrink
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_round_inside_metric_separation {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nonempty)(E:ExteriorPair K φ θ)
    {R L:ℝ}(hR:1<R)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∀p∈K,∀t∈K,∀q∉roundInside K θ R,
      dist p t*Real.exp (-(2*π*roundEnergyBound R L+1))≤dist p q:=by
  let U:=roundInside K θ R
  let v:=roundPhysicalCut K θ R
  have hU:IsBounded U:=(ordinaryNorm_closed_sublevel_bounded hK E hKn.choose_spec hR.le).subset
    (fun z hz=>by
      change z∈roundInside K θ R at hz
      rw [ordinaryNorm_roundInside_eq hR] at hz
      change ordinaryNorm K θ z≤R
      exact (show ordinaryNorm K θ z<R from hz).le)
  have hFull:=actual_round_inside_full E hR
  have hv:=actual_round_physical_cut_contDiff hK E hR
  have h1:∀z∈K,v z=1:=fun z hz=>if_pos hz
  have h0:∀z∉U,v z=0:=fun z hz=>actual_round_physical_cut_zero hR hz
  exact fun p hp t ht q hq=>actual_smooth_metric_separation hKc hFull hU hv h1 h0
    (by unfold roundEnergyBound;positivity) (actual_round_physical_cut_energy hK E hR hL0 hL) hp ht hq

theorem actual_round_nested_disk_inclusion {A B:Set ℂ}{φA θA φB θB:ℂ→ℂ}
    (hA:IsCompact A)(hAc:IsPreconnected A)(hAn:A.Nontrivial)
    (hB:IsCompact B)(hBn:B.Nontrivial)(hBA:B⊆A)
    (EA:ExteriorPair A φA θA)(EB:ExteriorPair B φB θB)
    {R S L:ℝ}(hR:1<R)(hS:1<S)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    (hSmall:Metric.diam B*S<Metric.diam A*Real.exp (-(2*π*roundEnergyBound R L+1))/2):
    roundInside B θB S⊆roundInside A θA R:=by
  obtain ⟨p,hp⟩:=hBn.nonempty
  let d:=Metric.diam B
  have hd:0<d:=Metric.diam_pos hBn hB.isBounded
  have hBall:B⊆closedBall p d:=fun z hz=>mem_closedBall.2 (Metric.dist_le_diam_of_mem hB.isBounded hz hp)
  intro z hz
  by_contra h
  have hSep:=actual_round_inside_metric_separation hA hAc hAn.nonempty EA hR hL0 hL
  have hLower:=actual_collar_external_center_separation
    (show 0<Real.exp (-(2*π*roundEnergyBound R L+1)) from Real.exp_pos _)
    hSep (hBA hp) h
  have hu:dist z p≤d*S:=by
    rcases hz with H|⟨H,hN⟩
    · exact (mem_closedBall.1 (hBall H)).trans (le_mul_of_one_le_right hd.le hS.le)
    · have H₀:=actual_exterior_radius_upper hB EB hd hBall (EB.theta_maps H)
      rw [EB.right z H] at H₀
      exact H₀.trans (mul_le_mul_of_nonneg_left hN.le hd.le)
  rw [dist_comm] at hLower
  have H:=hLower.trans hu
  dsimp [d] at H
  nlinarith [hSmall,H]

end GeneralMultibrot.ActualCircleEnergySeparation
