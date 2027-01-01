/- The physical target/source collars in the phase construction
are already jointly selected. Construct the based petal marks on
these literal prescribed rings, not on independently chosen
smaller reservoirs, and identify the old integer axis. -/
module
public import GeneralMultibrot.ActualBasedPetalMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.ActualJordanRingHeight
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1600000

theorem actual_based_petal_mark_on_prescribed_host
    {Q K Y W:Set ℂ}
    (hQ:IsCompact Q)(hQc:IsPreconnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hKQ:K⊆Q)(hWo:IsOpen W)(hWs:IsSimplyConnected W)(hWb:IsBounded W)
    (hQW:Q⊆W)(hWY:W\K⊆Y)
    {p P θ:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:UniversalEnd Y (𝓝ˢ K) θ P h)
    (ha:p 0∈Q\K)(M:BasedPetalMark Y Q K p P h):
    ∃M':BasedPetalMark Y Q K p P h,M'.W=W∧
      ∃j:ℤ,∀z∈S h,M.L.T' z=M'.L.T' (z+j):=by
  obtain ⟨A⟩:=actual_ring_coordinates_exists hWo hWs hWb hK hKc hKf hKn (hKQ.trans hQW)
  obtain ⟨R,L,a,haS,hA,hPin,_⟩:=actual_petal_ring_based_lift A hWY E hp ⟨hQW ha.1,ha.2⟩
  let M':BasedPetalMark Y Q K p P h:=⟨W,hWo,hQW,hWY,A,R,L,a,haS,hA,hPin⟩
  exact ⟨M',rfl,actual_based_petal_marks_translate hQ hQc hQf hQn hK hKc hKf hKn hKQ hp E.af ha M M'⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
