/- Actual normalized paired cap comparison at the independently
chosen physical B8 heights. The one-height original transport
is unchanged; honest radial homotopies connect the literal
model cap paths, staying within the actual finite punctures'
complement. -/
module
public import GeneralMultibrot.ActualB13PairedNormalizedSelectedCaps
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

theorem actual_normalized_paired_cap_heights {d M:ℕ}(hd:2≤d){a b x y x' y':ℂ}
    (ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    {A B A' B' s s':ℝ}(hs:0<s)(hs':0<s')
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a y)
    (hA':A'∈landingAngles d hd b x')(hB':B'∈landingAngles d hd b y')
    (hx:x∉positivePostcritical d a)(hy:y∉positivePostcritical d a)
    (hx':x'∉positivePostcritical d b)(hy':y'∉positivePostcritical d b)
    (G:ℂ→ℂ)(hGc:Continuous G)
    (hG:MapsTo G (finitePostcritical d a M)ᶜ (finitePostcritical d b M)ᶜ)
    (hClass:Lnd (finitePostcritical d b M)ᶜ
      (G∘directPhysicalRankCap hd a x y A B 1)
      (directPhysicalRankCap hd b x' y' A' B' 1)):
    Lnd (finitePostcritical d b M)ᶜ
      (G∘directPhysicalRankCap hd a x y A B s)
      (directPhysicalRankCap hd b x' y' A' B' s'):=by
  have hAa:=finitePostcritical_subset_positive d a M
  have hAb:=finitePostcritical_subset_positive d b M
  have hL:=actual_direct_rank_cap_height_class hd ha hA hB hs one_pos
    (hAa.trans (actual_positive_postcritical_in_filled hd ha))
    (fun e=>hx (hAa e)) (fun e=>hy (hAa e))
  have hR:=actual_direct_rank_cap_height_class hd hb hA' hB' one_pos hs'
    (hAb.trans (actual_positive_postcritical_in_filled hd hb))
    (fun e=>hx' (hAb e)) (fun e=>hy' (hAb e))
  exact (hL.comp hGc hG).trans (hClass.trans hR)

end GeneralMultibrot.ActualNormalizedFilledEnd
