/-
Actual compact sector slices and exact obstacle endpoint contacts.
Earlier chain pieces and later fan window pieces are connected
through true one-point boundaries; no LC, path-connected Julia,
or identification of distinct accesses at the same point is used.
-/
module
public import GeneralMultibrot.ActualDLClipAttachment
public import GeneralMultibrot.ActualDLMaximalPruning
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLClipAttachment GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualDLCompactInverseChain GeneralMultibrot.ActualFixedSectorComplements
namespace GeneralMultibrot.ActualDLObstacleContacts
set_option maxHeartbeats 1400000

/-- Clipping a true compact connected filled continuum by a closed
marked external ray sector at a contained vertex keeps it connected.
A genuine collapse map on the two closed sides proves this directly. -/
theorem actual_closed_sector_slice_connected {d:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)(R:RaySector hd c){T:Set ℂ}
    (hT:IsCompact T)(hTc:IsPreconnected T)(hTG:T⊆filledJuliaSet d c)(hx:R.x∈T):
    IsPreconnected (T∩closure R.reg):=by
  classical
  let A:=T∩closure R.reg
  let B:=T∩closure R.opp.reg
  have hAC:IsClosed A:=hT.isClosed.inter isClosed_closure
  have hBC:IsClosed B:=hT.isClosed.inter isClosed_closure
  have hX:R.x∈A:=by
    have he:R.x∈closure R.reg∩filledJuliaSet d c:=(R.closed_filled hc).symm ▸ Or.inr (mem_singleton _)
    exact ⟨hx,he.1⟩
  have hAB:A∩B⊆{R.x}:=by
    intro z hz
    have h1:z∈closure R.reg∩filledJuliaSet d c:=⟨hz.1.2,hTG hz.1.1⟩
    have h2:z∈closure R.opp.reg∩filledJuliaSet d c:=⟨hz.2.2,hTG hz.2.1⟩
    rw[R.closed_filled hc] at h1
    rw[R.opp.closed_filled hc] at h2
    exact h1.elim (fun h=>h2.elim (fun h'=>((show z∈(closure R.reg)ᶜ from R.opp_eq hc ▸ h'.1) (subset_closure h.1)).elim) id) id
  have hCov:T=A∪B:=by
    ext z;constructor
    · intro hz
      by_cases h:z∈closure R.reg
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,subset_closure (R.opp_eq hc |>.symm ▸ (show z∈(closure R.reg)ᶜ from h))⟩
    · rintro (h|h);exact h.1;exact h.1
  let f:ℂ→ℂ:=fun z=>if z∈closure R.reg then z else R.x
  have hFA:EqOn f id A:=fun z hz=>if_pos hz.2
  have hFB:EqOn f (fun _=>R.x) B:=by
    intro z hz
    by_cases h:z∈closure R.reg
    · exact (if_pos h).trans (mem_singleton_iff.1 (hAB ⟨⟨hz.1,h⟩,hz⟩))
    · exact if_neg h
  have hFc:ContinuousOn f T:=by
    rw[hCov]
    exact (continuous_id.continuousOn.congr hFA).union_of_isClosed (continuous_const.continuousOn.congr hFB) hAC hBC
  have hImg:f ''T=A:=by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z,hz,rfl⟩
      rcases hCov ▸ hz with h|h
      · rwa[hFA h]
      · rw[hFB h];exact hX
    · intro z hz;exact ⟨z,hz.1,hFA hz⟩
  change IsPreconnected A
  rw[←hImg]
  exact hTc.image _ hFc

/-- A true compact connected preceding/following subcontinuum
meeting an obstacle at just one mark determines the exact contact
of its component in the larger obstacle-complement. This holds even
if removing the mark disconnects the smaller continuum. -/
theorem actual_subcontinuum_attachment_contact {d:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d){T K C:Set ℂ}(hTG:T⊆filledJuliaSet d c)
    (hC:IsCompact C)(hCc:IsPreconnected C)(hCT:C⊆T)(hKT:K⊆T)
    {x z:ℂ}(hx:x∈C∩K)(hContact:C∩K={x})(hz:z∈C\K)
    (hAtt:Attached hd c K):
    ∃R:RaySector hd c,R.x=x∧z∈R.reg∧Disjoint K R.reg∧closure R.reg∩K={x}:=by
  have hzT:z∈T\K:=⟨hCT hz.1,hz.2⟩
  obtain ⟨R,hR,hzR,hDis,hCl⟩:=hAtt z ⟨hTG hzT.1,hzT.2⟩
  let D:=connectedComponentIn (C\({x}:Set ℂ)) z
  have hzD:z∈C\({x}:Set ℂ):=⟨hz.1,fun h=>hz.2 ((mem_singleton_iff.1 h).symm ▸ hx.2)⟩
  obtain ⟨w,hwD,hwX⟩:=actual_compact_component_bumps hC hCc (isCompact_singleton (x:=x)) ⟨x,mem_singleton _⟩
    (singleton_subset_iff.2 hx.1) hzD
  have hxD:x∈closure D:=(mem_singleton_iff.1 hwX) ▸ hwD
  have hDC:D⊆T\K:=by
    intro w hw
    have h':w∈C\({x}:Set ℂ):=connectedComponentIn_subset _ _ hw
    exact ⟨hCT h'.1,fun h=>h'.2 (hContact ▸ (show w∈C∩K from ⟨h'.1,h⟩))⟩
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Bl
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hOff:D⊆(cut hd c R.x R.A R.B)ᶜ:=by
    intro y hy hh
    have he:y=R.x:=mem_singleton_iff.1 (hLine.2 ▸ (show y∈filledJuliaSet d c∩cut hd c R.x R.A R.B from ⟨hTG (hDC hy).1,hh⟩))
    exact (hDC hy).2 (he.symm ▸ hR)
  have hDR:D⊆R.reg:=by
    rw[show R.reg=connectedComponentIn (cut hd c R.x R.A R.B)ᶜ z from connectedComponentIn_eq hzR]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hzD) hOff
  have he:x=R.x:=mem_singleton_iff.1 (hCl ▸ (show x∈closure R.reg∩K from ⟨closure_mono hDR hxD,hx.2⟩))
  exact ⟨R,he.symm,hzR,hDis,by rw[he];exact hCl⟩

/-- Literal fan window intersection with the actual compact large
obstacle is connected, so every terminal point behind the marked
window has the exact following contact, unless it hits the obstacle. -/
theorem actual_behind_window_endpoint_contact {d:ℕ}{hd:2≤d}{c:ℂ}
    (hc:c∈multibrotSet d)(W:RaySector hd c){T K:Set ℂ}
    (hT:IsCompact T)(hTc:IsPreconnected T)(hTG:T⊆filledJuliaSet d c)(hKT:K⊆T)
    (hWx:W.x∈K)(hCl:K∩closure W.reg={W.x})(hAtt:Attached hd c K)
    {z:ℂ}(hz:z∈T\K)(hzW:z∈closure W.reg):
    ∃R:RaySector hd c,R.x=W.x∧z∈R.reg∧Disjoint K R.reg∧closure R.reg∩K={W.x}:=by
  let C:=T∩closure W.reg
  have hC:IsCompact C:=hT.inter_right isClosed_closure
  have hCc:=actual_closed_sector_slice_connected hc W hT hTc hTG (hKT hWx)
  have hxCl:W.x∈closure W.reg:=((W.closed_filled hc).symm ▸ (show W.x∈(W.reg∩filledJuliaSet d c)∪{W.x} from Or.inr (mem_singleton _))).1
  have he:C∩K={W.x}:=by
    ext w;constructor
    · intro h;exact hCl ▸ (show w∈K∩closure W.reg from ⟨h.2,h.1.2⟩)
    · intro h;have he:w=W.x:=mem_singleton_iff.1 h;subst w;exact ⟨⟨hKT hWx,hxCl⟩,hWx⟩
  exact actual_subcontinuum_attachment_contact hc hTG hC hCc inter_subset_left hKT
    ⟨⟨hKT hWx,hxCl⟩,hWx⟩ he ⟨⟨hz.1,hzW⟩,hz.2⟩ hAtt

end GeneralMultibrot.ActualDLObstacleContacts
