/- Every missed actual fat petal has genuinely distinct start and
terminal attachment sectors. The prefix may hit an obstacle at
either endpoint; only the missed case needs sector witnesses. -/
module
public import GeneralMultibrot.ActualDLFatThinEndpointGeometry
public import GeneralMultibrot.ActualDLObstacleContacts
@[expose] public section
noncomputable section
open Set Filter Topology Function
open GeneralMultibrot.ActualDLFatThinEndpointGeometry GeneralMultibrot.ActualDLObstacleContacts
open GeneralMultibrot.ActualDLMaximalPruning
namespace GeneralMultibrot.ActualDLFatPrefixMissedContacts
set_option maxHeartbeats 1200000

theorem actual_missed_fat_pair_contacts {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {T B:Set ℂ}(hT:IsCompact T)(hTc:IsPreconnected T)(hTG:T⊆filledJuliaSet d c)
    (hB:IsCompact B)(hBc:IsPreconnected B)(hBT:B⊆T)
    (P:ℕ→Set ℂ)(w:ℕ→ℂ)(hP0:P 0⊆B)
    (hP:∀t,IsCompact (P t)∧IsPreconnected (P t))(hPT:∀t,P t⊆T)
    (hTouch:∀t,P t∩P (t+1)={w t})(hDis:∀s t,s+2≤t→Disjoint (P s) (P t))
    (hBP:∀t,0<t→B∩P t⊆{w (t-1)})
    (t:ℕ)(ht:0<t)(W:RaySector hd c)(hW:W.x=w t)
    (hWin:P t∩closure W.reg={w t})(hne:w (t-1)≠w t)
    (hAtt:Attached hd c (P t)){x y:ℂ}(hx:x∈B\P t)(hy:y∈T\P t)
    (hyW:y∈closure W.reg):
    ∃R S:RaySector hd c,R.x=w (t-1)∧S.x=w t∧R.x≠S.x∧
      x∈R.reg∧y∈S.reg∧R.x∈P t∧S.x∈P t∧Disjoint (P t) R.reg∧Disjoint (P t) S.reg∧
      closure R.reg∩P t={R.x}∧closure S.reg∩P t={S.x}:=by
  obtain ⟨C,hC⟩:=actual_fat_preceding_chain P w hB hBc hP0 hP hTouch hDis hBP
  obtain ⟨hCC,hCc,hBC,hPrev,hEq,hCcontact⟩:=hC t
  have hCT:C t⊆T:=by
    rw[hEq]
    exact union_subset hBT (iUnion₂_subset fun s _=>hPT s)
  have hw₁:w (t-1)∈C t∩P t:=(hCcontact ht).symm ▸ mem_singleton _
  obtain ⟨R,hR,hxR,hRdis,hRcl⟩:=actual_subcontinuum_attachment_contact hc hTG hCC hCc hCT (hPT t)
    hw₁ (hCcontact ht) ⟨hBC hx.1,hx.2⟩ hAtt
  have hw₂:w t∈P t:=(hTouch t |>.symm ▸ mem_singleton _).1
  obtain ⟨S,hS,hyS,hSdis,hScl⟩:=actual_behind_window_endpoint_contact hc W hT hTc hTG (hPT t)
    (hW.symm ▸ hw₂) (hW.symm ▸ hWin) hAtt hy hyW
  have hS':S.x=w t:=hS.trans hW
  exact ⟨R,S,hR,hS',fun he=>hne (hR.symm.trans (he.trans hS')),hxR,hyS,hR.symm ▸ hw₁.2,hS'.symm ▸ hw₂,
    hRdis,hSdis,by rw[hR];exact hRcl,by rw[hS',←hW];exact hScl⟩

end GeneralMultibrot.ActualDLFatPrefixMissedContacts
