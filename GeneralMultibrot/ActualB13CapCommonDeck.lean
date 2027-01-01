/- A common INTEGER shift of both marked real endpoints gives
literally the same physical cap, not a freely chosen rotation
or an unrelated deck translation at one endpoint. -/
module
public import GeneralMultibrot.ActualB13PhysicalCapFromRayPt
@[expose] public section
noncomputable section
open Set Complex Function
open GeneralMultibrot.ActualDynamicalRayOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd

theorem actual_direct_cap_common_deck {d:ℕ}(hd:2≤d)(c x y:ℂ)(A B h:ℝ)(k:ℤ):
    directPhysicalRankCap hd c x y (A+k) (B+k) h=directPhysicalRankCap hd c x y A B h:=by
  funext t
  by_cases h0:t=0
  · simp[directPhysicalRankCap,h0]
  by_cases h1:t=1
  · simp[directPhysicalRankCap,h1]
  have hE:directCapAngle (A+k) (B+k) t=directCapAngle A B t+k:=by
    simp only[directCapAngle]
    ring
  simp only[directPhysicalRankCap,h0,h1,ite_false,hE,directPhysicalStrip,phaseAngle_add_int]

end GeneralMultibrot.ActualNormalizedFilledEnd
