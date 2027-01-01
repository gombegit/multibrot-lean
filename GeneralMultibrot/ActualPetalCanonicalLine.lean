/- A compact full physical petal fixes a single genuine based
peripheral line independent of the small simply connected
neighborhood used. The common smaller neighborhood is constructed
around the entire petal, retaining its base divider and child,
and its true one-hole ring pins both integer translations. -/
module
public import GeneralMultibrot.ActualPetalNestedMarkCalibration
public import GeneralMultibrot.ActualFineIslandLocalDegree
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.LittleCycleFullness
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2000000

theorem actual_petal_canonical_line {Q K W₁ W₂ Y:Set ℂ}
    (hQ:IsCompact Q)(hQc:IsPreconnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)(hKQ:K⊆Q)
    (hW₁:IsOpen W₁)(hW₂:IsOpen W₂)(hQW₁:Q⊆W₁)(hQW₂:Q⊆W₂)
    (A₁:RingCoordinates W₁ K)(A₂:RingCoordinates W₂ K)
    {p P:ℂ→ℂ}{h:ℝ}(hp:Univ Y p)(E:AF Y (𝓝ˢ K) P h)
    (ha:p 0∈Q\K)
    (R₁:EndTransport A₁.P P id A₁.h h)(R₂:EndTransport A₂.P P id A₂.h h)
    (L₁ L₂:ActualLiftedEnd p P h)
    {a₁ a₂:ℂ}(ha₁:a₁∈S A₁.h)(ha₂:a₂∈S A₂.h)
    (hA₁:A₁.P a₁=p 0)(hA₂:A₂.P a₂=p 0)
    (hPin₁:L₁.T' (R₁.T a₁)=0)(hPin₂:L₂.T' (R₂.T a₂)=0):
    ∃n:ℤ,(∀z∈S h,L₁.T' z=L₂.T' (z+n))∧
      L₁.T' '' {z∈S h|z.im=h/2}=L₂.T' '' {z∈S h|z.im=h/2}:=by
  obtain ⟨W,hWo,hWc,hWb,hWf,hQW,hWW⟩:=actual_connected_full_neighborhood hQ hQc hQf hQn
    (hW₁.inter hW₂) (subset_inter hQW₁ hQW₂)
  have hWs:IsSimplyConnected W:=TauCeti.isSimplyConnected_of_filledHull_subset hWo
    ⟨hQn.nonempty.mono hQW,hWc⟩ (TauCeti.filledHull_eq_self hWf (unbounded_compl_of_bounded hWb)).le
  obtain ⟨A⟩:=actual_ring_coordinates_exists hWo hWs hWb hK hKc hKf hKn (hKQ.trans hQW)
  have haW:p 0∈W\K:=⟨hQW ha.1,ha.2⟩
  obtain ⟨a,haS,hA⟩:=A.chart.af.surj _ haW
  have hSub₁:W\K⊆W₁\K:=fun z hz=>⟨(hWW hz.1).1,hz.2⟩
  have hSub₂:W\K⊆W₂\K:=fun z hz=>⟨(hWW hz.1).2,hz.2⟩
  obtain ⟨U,hUc,hUm,hUeq,hU0,x,hUL⟩:=actual_petal_nested_mark_calibration A A₁ hSub₁ R₁ L₁
    haS ha₁ (hA.trans hA₁.symm) hPin₁
  obtain ⟨V,hVc,hVm,hVeq,hV0,y,hVL⟩:=actual_petal_nested_mark_calibration A A₂ hSub₂ R₂ L₂
    haS ha₂ (hA.trans hA₂.symm) hPin₂
  have hNear:=actual_petal_two_lower_limits A.chart.af.h_pos hUL hVL
  exact actual_petal_based_line_uniqueness hp E L₁ L₂ hUc hVc hUm hVm
    (fun z hz=>(hUeq _ hz).trans (hVeq _ hz).symm) hNear haS hU0 hV0

end GeneralMultibrot.ActualNormalizedFilledEnd
