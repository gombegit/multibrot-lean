/- Fixed actual root low route at the one ray-anchored g0
selected before the entire metric provider. All root accesses
differ ONLY by a genuine high Böttcher connector. The auxiliary
reference ray can be one registered root angle for every access;
its E_step is unnecessary, since it is the metric E-tilde family.
The independently fixed true E retains its actual seed. -/
module
public import GeneralMultibrot.ActualB13RetainedRootRayAnchoredLift
public import GeneralMultibrot.ActualB13RetainedPrescribedRootOrdinaryPinProvider
public import GeneralMultibrot.ActualB13NativeOuterReferenceArm
public import GeneralMultibrot.ActualB13FullOrbitAvoidance
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 4200000

theorem actual_shared_root_native_reference
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B Hphys m H C:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}
    (V:RetainedB8Tower T hc Hphys m H C)(i:Fin (T.p 0))
    {A:ℝ}(hA:A∈landingAngles d hd c ((criticalIter d c)^[i.val] (T.cell 1).y))
    {g₀:ℂ→ℂ}
    (hG₀:OuterAccessLift (V.W 0 i).p (V.W 0 i).R.P (V.W 0 i).A.h
      ((V.W 0 i).D.ψ∘(V.W 0 i).A.H∘landedPhysicalRay hd c
        ((criticalIter d c)^[i.val] (T.cell 1).y) A) g₀)
    {θ s δ:ℝ}{L:ℂ→ℂ}(hL:MapsTo L (S θ) (S ((V.W 0 i).A.h)))
    (hs:0<s)(hsθ:s<θ)(hδ:0<δ):
    let W:=V.W 0 i
    let x:ℂ:=(criticalIter d c)^[i.val] (T.cell 1).y
    let a:=g₀ (L ((s:ℂ)*I))
    ∃Ω:ℝ→ℂ,
      FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (δ,0)) (W.Φ a) Ω∧
      ∀H':ℝ,δ≤H'→
        let high:=actualDirectHighAccessBridge hd c 0 0 H' δ
        let ω:=join high Ω
        FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (H',0)) (W.Φ a) ω∧
        ∀r:ℝ→ℂ,FullPath 𝔻 a 0 r→
          Lnd (positivePostcritical d c)ᶜ
            (join ω (W.Φ∘r)) (highPhysicalArm hd c x H' 0 A):=by
  intro W x a
  have hx:x∈T.K 0 i:=(actual_state_next_flowers hd (T.qBound 0).1 hc (T.yPeriod 0)
    (show (0:ℝ)<1 by norm_num) (T.L 0) (T.L 1) (T.G 0) (T.G 1)
    (T.cell 0) (T.cell 1) (T.nest 0) i).2.2.1
  have hBase:W.Φ 0=x:=by
    change W.A.Q (W.D.φ (W.p 0))=x
    rw[show W.p 0=W.D.ψ (W.A.H x) from (V.full 0 i).data.hp0,
      W.D.left _ (W.A.HV (mem_image_of_mem _ (W.A.KV hx)))]
    exact W.A.QH (W.A.KV hx)
  have hz:((s:ℂ)*I)∈S θ:=by simpa[S] using And.intro hs hsθ
  have hΦc:ContinuousOn W.Φ 𝔻:=((W.A.Qdiff.comp W.D.φd W.D.φb.mapsTo).comp W.cover.diff
    (fun z hz=>(W.cover.maps hz).1)).continuousOn
  have hΦm:MapsTo W.Φ 𝔻 (positivePostcritical d c)ᶜ:=actual_B8_projection_avoids_full_positive_orbit hc W
  obtain ⟨Ω,hΩ,hRef⟩:=actual_native_outer_reference_arm hd hc.1 W.A W.D hx hA hG₀
    (fun z hz=>(W.cover.maps hz).1) W.cover.diff.continuousOn hΦm hBase
    (A₀:=0) hδ (hL hz)
  refine ⟨Ω,hΩ,?_⟩
  intro H' hH high ω
  have hi:FullPath (positivePostcritical d c)ᶜ (directPhysicalStrip hd c (H',0))
      (directPhysicalStrip hd c (δ,0)) high:=
    (actual_high_join_path hd hc.1 hδ hH le_rfl).mono inter_subset_right
  have hω:=hi.cat hΩ
  refine ⟨hω,?_⟩
  intro r hr
  have hPath:=hr.compOn hΦc hΦm
  have hAssoc:=actual_landed_concat_assoc hi hΩ hPath.asLanded
  have hLoc:=hi.refl_class.cat (hRef r hr)
    (hi.2.2.2.trans ((join_zero _ _).trans hΩ.2.2.1).symm)
  exact hAssoc.trans (hLoc.trans (actual_high_arm_base_change hd hc.1 hδ (hδ.trans_le hH) hA))

end GeneralMultibrot.ActualNormalizedFilledEnd
