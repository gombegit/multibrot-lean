/- Both actual reference near paths belong to one real earlier
physical attachment, built from the chosen fixed Fat context and
the exact periodic fine inflated E. The newer reference marker
is genuinely inside the first fat sector (not just its closure). -/
module
public import GeneralMultibrot.ActualDLH4NativeSewnWindowAttachment
public import GeneralMultibrot.ActualDLH4FatModelFullInverse
public import GeneralMultibrot.ActualDLContextFatBundle
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex unitInterval
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualALMeasuredSelection (OriginalFatStagePacket)
open GeneralMultibrot.ActualGRLocalReturnShrink (MarkedReturnData)
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false

theorem actual_H4_fixed_fat_reference_attachment
    {d p q s:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)
    (hq:2≤q)(hs:0<s)
    {Y K E:Set ℂ}(A:FilledEnd Y K)
    {z:ℂ}(hE:E=connectedComponentIn (((criticalIter d c)^[p*s])⁻¹'actualFlower N.L k) z)
    (hBase:actualFlower N.L k⊆E)(hEK:E⊆K)
    (hBc:IsCompact (actualFlower N.L k))(hBp:IsPreconnected (actualFlower N.L k))(hBn:(actualFlower N.L k).Nonempty)
    (hEc:IsCompact E)(hEp:IsPreconnected E)
    (Γ:Path ((F.C k).H.symm ((F.fat k).V (s+1)).x) ((F.C k).H.symm F.β))
    (Λ:Path ((F.C k).H.symm ((F.fat k).V 1).x) ((F.C k).H.symm F.β))
    (hΓ:∀t:I,0<t→Γ t∈(F.C k).H.symm '' ((F.fat k).V 1).reg∩A.V)
    (hΛ:∀t:I,0<t→Λ t∈(F.C k).H.symm '' ((F.fat k).V 1).reg∩A.V):
    ∃W:PhysicalAttachment (A.H ''E) (A.H ''actualFlower N.L k) (A.D\A.H ''actualFlower N.L k),
      W.p=A.H ((F.C k).H.symm ((F.fat k).V 1).x)∧
      A.H ((F.C k).H.symm ((F.fat k).V (s+1)).x)∈W.B∩((A.H ''E)\(A.H ''actualFlower N.L k))∧
      (∀t:I,A.H (Γ t)∈W.B)∧(∀t:I,0<t→A.H (Λ t)∈W.B)∧
      (∀t:I,A.Q (A.H (Γ t))=Γ t)∧(∀t:I,0<t→A.Q (A.H (Λ t))=Λ t):=by
  let C:=F.C k
  let Fat:=F.fat k
  let B:=actualFlower N.L k
  have hImg:C.H ''B=⋃r:Fin q,(criticalIter d F.a)^[r.val] ''littleFill F.L.L:=by
    simpa only [(F.ctx k).2.2.2] using Fat.bushImage
  have hDis:Disjoint (C.H ''B) (Fat.V 1).reg:=hImg.symm ▸ Fat.firstDisjoint
  have hOld:C.H.symm (Fat.V 1).x∈B:=by
    obtain ⟨w,hw,he⟩:=(hImg.symm ▸ Fat.firstMem)
    rw [←he,C.H.symm_apply_apply]
    exact hw
  obtain ⟨hEP,hBP,hImgE,hInv,hConj⟩:=GeneralMultibrot.ActualALMeasuredSelection.actual_H4_fat_model_full_inverse F k hq hE hBase hBc hBp hBn
  have hNewM:((criticalIter d F.a)^[s]) (Fat.V (s+1)).x∈C.H ''B:=by
    rw [hImg]
    exact connectedComponentIn_subset (((criticalIter d F.a)^[s])⁻¹'(⋃r:Fin q,(criticalIter d F.a)^[r.val] ''littleFill F.L.L)) Fat.α (Fat.noncut s).1
  have hNew:C.H.symm (Fat.V (s+1)).x∈E:=by
    obtain ⟨w,hw,he⟩:=(hImgE.symm ▸ hNewM : (Fat.V (s+1)).x∈C.H ''E)
    rw [←he,C.H.symm_apply_apply]
    exact hw
  have hRmem:(Fat.V (s+1)).x∈Fat.R s:=((Fat.Rtouch s).symm ▸ mem_singleton _).1
  have hNewOut:C.H.symm (Fat.V (s+1)).x∉B:=by
    intro h
    have hM:C.H (C.H.symm (Fat.V (s+1)).x)∈C.H ''B:=mem_image_of_mem _ h
    rw [C.H.apply_symm_apply,hImg] at hM
    exact Fat.different s (mem_singleton_iff.1 (Fat.Rbush s hs ⟨hM,hRmem⟩)).symm
  have hClosed:(Fat.V (s+1)).x∈closure (Fat.V 1).reg∩filledJuliaSet d F.a:=Fat.Rwin s 1 (by omega) hRmem
  have hDistinct:(Fat.V (s+1)).x≠(Fat.V 1).x:=by
    intro h
    exact hNewOut (h.symm ▸ hOld)
  have hReg:(Fat.V (s+1)).x∈(Fat.V 1).reg:=by
    rw [(Fat.V 1).closed_filled C.ha] at hClosed
    rcases hClosed with h|h
    · exact h.1
    · exact False.elim (hDistinct (mem_singleton_iff.1 h))
  exact actual_H4_native_sewn_window_attachment C Fat.V s A hEc hEp hEP hEK hBc hBase
    hOld hDis ⟨hNew,hNewOut⟩ hReg Γ Λ hΓ hΛ

end GeneralMultibrot.ActualDLRealAttachment
