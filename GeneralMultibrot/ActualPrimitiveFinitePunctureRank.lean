/- Actual full bounded open physical region with finite punctures.
Direct genuine Riemann map and checked plane generator theorem. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalExteriorRank
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.SimplyConnected
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Bornology
open GeneralMultibrot.RouteOrder GeneralMultibrot.RoutePunct
open GeneralMultibrot.ActualPrimitivePhysicalExteriorRank
namespace GeneralMultibrot.ActualPrimitiveFinitePunctureRank
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem actual_full_domain_plane {V:Set ℂ}(hVo:IsOpen V)(hVc:IsConnected V)
    (hVb:IsBounded V)(hVf:IsPreconnected Vᶜ):Nonempty (ℂ≃ₜ↥V):=by
  have hVH:TauCeti.filledHull V=V:=TauCeti.filledHull_eq_self hVf
    (fun hb=>NormedSpace.unbounded_univ ℝ ℂ (by simpa using hVb.union hb))
  have hVS:IsSimplyConnected V:=TauCeti.isSimplyConnected_of_filledHull_subset hVo hVc hVH.le
  have hProper:V≠univ:=fun he=>NormedSpace.unbounded_univ ℝ ℂ (he▸hVb)
  obtain ⟨Q,hQ,hQd,-⟩:=TauCeti.riemannMapping hVo hVS hProper
  exact ⟨Homeomorph.unitBall.trans (hQd.toHomeomorphOfBijOn hVo hQ).symm⟩

theorem actual_full_punctured_rank {V P:Set ℂ}(hVo:IsOpen V)(hVc:IsConnected V)
    (hVb:IsBounded V)(hVf:IsPreconnected Vᶜ){q:ℕ}(hP:(P∩V).encard≤q):
    Gen q ↥(V\P):=by
  obtain ⟨β⟩:=actual_full_domain_plane hVo hVc hVb hVf
  exact actual_punctured_rank β hP

theorem actual_full_remove_finite_pathconnected {V P:Set ℂ}(hVo:IsOpen V)(hVc:IsConnected V)
    (hVb:IsBounded V)(hVf:IsPreconnected Vᶜ)(hP:P.Finite):IsPathConnected (V\P):=by
  have hQ:(P∩V).encard≤(P.ncard:ℕ∞):=by
    rw[hP.cast_ncard_eq]
    exact encard_le_encard inter_subset_left
  exact isPathConnected_iff_pathConnectedSpace.2 (actual_full_punctured_rank hVo hVc hVb hVf hQ).1
end GeneralMultibrot.ActualPrimitiveFinitePunctureRank
