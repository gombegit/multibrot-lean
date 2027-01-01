/- The zero integer inverse marker lies on the SAME physical base
outside attachment sector, with its exact old sole contact. This
uses the actual beta chain and true normalized divided ray, not
an independent choice of integer representative in H4. The
selected physical lift itself can be anchored by the resulting
actual component certificate. -/
module
public import GeneralMultibrot.ActualDLBetaWindowSequence
public import GeneralMultibrot.ActualDLPhysicalFatWindowContacts
public import GeneralMultibrot.ActualDLClipAttachment
public import GeneralMultibrot.ActualDLNormalizedThinBush
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLPhysicalMarkerPairs
open GeneralMultibrot.ActualDLPhysicalFatWindowContacts GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLNormalizedThinBush GeneralMultibrot.ActualDLClipAttachment
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLPhysicalWindowGeometry
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualDLPhysicalWindowFromModel
open GeneralMultibrot.ActualDLFatThinEndpointGeometry
namespace GeneralMultibrot.ActualDLZeroMarkerAttachment
set_option maxHeartbeats 1700000

/-- Normalized zero-bin actual inverse marker really equals the
specified beta-chain physical contact H^[s+1]a, and lies inside
the first true outside sector, not merely its circular closure. -/
theorem actual_normalized_zero_marker_inside_base {d s:ℕ}{hd:2≤d}{a:ℂ}(ha:a∈multibrotSet d)(hs:0<s)
    (V:ℕ→RaySector hd a){A:ℝ}(hAL:∀t,(V t).A=A/(d:ℝ)^t)
    (hF:∀t,criticalIter d a (V (t+1)).x=(V t).x)
    (hFix:criticalIter d a (V 0).x=(V 0).x)(hne:(V 0).x≠(V 1).x)
    (hNest:∀t,filledJuliaSet d a∩closure (V (t+1)).reg⊆filledJuliaSet d a∩closure (V t).reg)
    (Q:RaySector hd a)(hQ:(Q.A=(V 1).A/(d:ℝ)^s)):
    Q.x=(V (s+1)).x∧Q.x∈(V 1).reg:=by
  let f:=criticalIter d a
  have hF':∀t,f (V (t+1)).x=(V t).x:=hF
  have hV1:(V 1).A=A/(d:ℝ):=by rw[hAL,pow_one]
  have hAngle:Q.A=(V (s+1)).A:=by rw[hQ,hV1,hAL,div_div,pow_succ,mul_comm]
  have hEq:Q.x=(V (s+1)).x:=tendsto_nhds_unique (hAngle ▸ Q.Al) (V (s+1)).Al
  have hR:∀t,f^[t] (V (t+1)).x=(V 1).x:=by
    intro t;induction t with
    | zero=>rfl
    | succ t ih=>rw[iterate_succ_apply,hF'];exact ih
  have hNot:Q.x≠(V 1).x:=by
    intro he
    have hV:(f^[s]) Q.x=(V 1).x:=hEq.symm ▸ hR s
    have hFix1:f^[s] (V 1).x=(V 0).x:=by
      rw[←Nat.sub_add_cancel (by omega:1≤s),iterate_add_apply,iterate_one,hF']
      exact Function.iterate_fixed hFix _
    exact hne (hFix1.symm.trans (he ▸ hV))
  have hStart:(V (s+1)).x∈closure (V (s+1)).reg∩filledJuliaSet d a:=( (V (s+1)).closed_filled ha).symm ▸ Or.inr (mem_singleton _)
  have hNest':∀k l,k≤l→filledJuliaSet d a∩closure (V l).reg⊆filledJuliaSet d a∩closure (V k).reg:=by
    intro k l hk;induction l,hk using Nat.le_induction with
    | base=>exact subset_rfl
    | succ l hk ih=>exact (hNest l).trans ih
  have hIn:Q.x∈filledJuliaSet d a∩closure (V 1).reg:=hNest' 1 (s+1) (by omega) (hEq.symm ▸ ⟨hStart.2,hStart.1⟩)
  rw[inter_comm,(V 1).closed_filled ha] at hIn
  exact ⟨hEq,(hIn.resolve_right (fun h=>hNot (mem_singleton_iff.1 h))).1⟩

/-- Exact actual old attachment of the physical zero-bin source
marker. The whole new source tree is compact connected and
contains the selected old bush. The true new marker lies in the
base outside sector; any clipped attachment certificate chosen
there has the SAME actual old sole contact Base.x. -/
theorem actual_physical_zero_marker_attachment {d p q m:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)
    (B:RaySector hd a)(P:MarkedSector C m B)
    {E:Set ℂ}(hEG:E⊆filledJuliaSet d a)(hBE:B.x∈E)(hDis:Disjoint E B.reg)
    {W U:Set ℂ}(hW:IsCompact W)(hWc:IsPreconnected W)(hWG:W⊆filledJuliaSet d c)
    (hU:IsOpen U)(hUb:IsBounded U)(hUf:IsPreconnected Uᶜ)(hWU:W⊆U)
    (hEW:(C.K∩C.H⁻¹'E)⊆W)(hE:IsCompact (C.K∩C.H⁻¹'E))
    {z:ℂ}(hzW:z∈W)(hzK:z∈C.K)(hzReg:C.H z∈B.reg):
    let K:=C.K∩C.H⁻¹'E
    z∈W\K∧z∈P.S.reg∧P.S.x∈K∧Disjoint K P.S.reg∧closure P.S.reg∩K={P.S.x}∧
      ∃D:PhysicalAttachment W K (U\K),z∈D.B∧D.p=P.S.x:=by
  let K:=C.K∩C.H⁻¹'E
  have hZ:z∈P.S.reg:=by
    obtain ⟨v,hv,hV⟩:=P.regEq.symm ▸ (show C.H z∈filledJuliaSet d a∩B.reg from ⟨C.Himg ▸ mem_image_of_mem _ hzK,hzReg⟩)
    exact C.H.injective hV ▸ hv.2
  have hNo:z∉K:=fun h=>disjoint_left.1 hDis h.2 hzReg
  have hxK:P.S.x∈K:=⟨P.xMem,by change C.H P.S.x∈E;rw[P.xImage];exact hBE⟩
  have hKD:Disjoint K P.S.reg:=by
    refine disjoint_left.2 ?_
    intro v hv hV
    have hImg:C.H v∈E∩B.reg:=actual_chart_pulled_material C.H.injective C.Himg hEG P.regEq ▸ mem_image_of_mem _ (show v∈K∩P.S.reg from ⟨hv,hV⟩)
    exact disjoint_left.1 hDis hImg.1 hImg.2
  -- the true material image supplies exact old-sector exclusion
  have hKG:K⊆filledJuliaSet d c:=inter_subset_left.trans C.Kgeom.2
  have hCl:=actual_disjoint_sector_sole_contact C.hc hKG P.S hxK hKD
  obtain ⟨D,hD⟩:=actual_clipped_physical_attachment C.hc P.S.AB P.S.B1 P.S.Al P.S.Bl
    hW hWc hWG hE hEW hU hUb hUf hWU hxK hKD hCl ⟨hzW,hNo⟩ hZ
  let C₀:=connectedComponentIn (W\K) z
  have hC:C₀⊆P.S.reg:=actual_connected_material_in_sector C.hc P.S isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans (sdiff_subset.trans hWG))
    (fun h=>((connectedComponentIn_subset _ _) h).2 hxK) (mem_connectedComponentIn ⟨hzW,hNo⟩) hZ
  have hp:D.p∈closure C₀:=(D.components z ⟨hD,hzW,hNo⟩).2
  have he:D.p=P.S.x:=mem_singleton_iff.1 (hCl ▸ (show D.p∈closure P.S.reg∩K from ⟨closure_mono hC hp,D.contact⟩))
  exact ⟨⟨hzW,hNo⟩,hZ,hxK,hKD,hCl,D,hD,he⟩

end GeneralMultibrot.ActualDLZeroMarkerAttachment
