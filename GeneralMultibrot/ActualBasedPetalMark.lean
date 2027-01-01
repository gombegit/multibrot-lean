/- An actual based marked peripheral strip selected using a whole
physical petal, not an arbitrary global covering sheet. The mark
is constructed in any open physical reservoir which contains the
petal and misses the other compact child holes. -/
module
public import GeneralMultibrot.ActualPetalCanonicalLine
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.LittleCycleFullness
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1800000

structure BasedPetalMark (Y Q K:Set ℂ)(p P:ℂ→ℂ)(h:ℝ) where
  W:Set ℂ
  openW:IsOpen W
  petal:Q⊆W
  free:W\K⊆Y
  A:RingCoordinates W K
  R:EndTransport A.P P id A.h h
  L:ActualLiftedEnd p P h
  a:ℂ
  ma:a∈S A.h
  pa:A.P a=p 0
  pin:L.T' (R.T a)=0

theorem actual_based_petal_mark_exists {Q K Y V:Set ℂ}
    (hQ:IsCompact Q)(hQc:IsPreconnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)(hKQ:K⊆Q)
    (hV:IsOpen V)(hQV:Q⊆V)(hFree:V\K⊆Y)
    {p P θ:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:UniversalEnd Y (𝓝ˢ K) θ P h)
    (ha:p 0∈Q\K):
    Nonempty (BasedPetalMark Y Q K p P h):=by
  obtain ⟨W,hWo,hWc,hWb,hWf,hQW,hWV⟩:=actual_connected_full_neighborhood hQ hQc hQf hQn hV hQV
  have hWs:IsSimplyConnected W:=TauCeti.isSimplyConnected_of_filledHull_subset hWo
    ⟨hQn.nonempty.mono hQW,hWc⟩ (TauCeti.filledHull_eq_self hWf (unbounded_compl_of_bounded hWb)).le
  obtain ⟨A⟩:=actual_ring_coordinates_exists hWo hWs hWb hK hKc hKf hKn (hKQ.trans hQW)
  have hWY:W\K⊆Y:=fun z hz=>hFree ⟨hWV hz.1,hz.2⟩
  obtain ⟨R,L,a,haS,hA,hPin,_⟩:=actual_petal_ring_based_lift A hWY E hp ⟨hQW ha.1,ha.2⟩
  exact ⟨⟨W,hWo,hQW,hWY,A,R,L,a,haS,hA,hPin⟩⟩

theorem actual_based_petal_marks_translate {Q K Y:Set ℂ}
    (hQ:IsCompact Q)(hQc:IsPreconnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)(hKQ:K⊆Q)
    {p P:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:AF Y (𝓝ˢ K) P h)
    (ha:p 0∈Q\K)(M M':BasedPetalMark Y Q K p P h):
    ∃n:ℤ,∀z∈S h,M.L.T' z=M'.L.T' (z+n):=by
  obtain ⟨n,h,_⟩:=actual_petal_canonical_line hQ hQc hQf hQn hK hKc hKf hKn hKQ
    M.openW M'.openW M.petal M'.petal M.A M'.A hp E ha M.R M'.R M.L M'.L
    M.ma M'.ma M.pa M'.pa M.pin M'.pin
  exact ⟨n,h⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
