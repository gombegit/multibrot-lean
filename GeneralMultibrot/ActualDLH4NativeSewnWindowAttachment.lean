/- The whole inflated physical compact E and earlier obstacle B belong to
the exact earlier filled cap. A genuine normalized sector in the fixed
Fat context, clipped to the earlier cap's own Jordan embedding, gives
one PhysicalAttachment; its source marker and both halves use the SAME
embedded physical homeomorphism. No assumption of global injectivity
of the earlier projection outside the compact neighborhood. -/
module
public import GeneralMultibrot.ActualDLReferenceSewnAttachment
public import GeneralMultibrot.ActualDLH4ContextJordanHalfPair
public import GeneralMultibrot.ActualDLH4PhysicalRingTransports
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualFilledEndData
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_native_sewn_window_attachment {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(V:ℕ→RaySector hd a)(s:ℕ)
    {Y K₀ E B:Set ℂ}(A:FilledEnd Y K₀)
    (hEc:IsCompact E)(hEp:IsPreconnected E)(hEC:E⊆C.K)(hEK:E⊆K₀)
    (hBc:IsCompact B)(hBE:B⊆E)
    (hOld:C.H.symm (V 1).x∈B)(hDis:Disjoint (C.H ''B) (V 1).reg)
    (hNew:C.H.symm (V (s+1)).x∈E\B)(hNewReg:(V (s+1)).x∈(V 1).reg)
    {β:ℂ}
    (Γ:Path (C.H.symm (V (s+1)).x) (C.H.symm β))
    (Λ:Path (C.H.symm (V 1).x) (C.H.symm β))
    (hΓ:∀t:I,0<t→Γ t∈(C.H.symm ''(V 1).reg)∩A.V)
    (hΛ:∀t:I,0<t→Λ t∈(C.H.symm ''(V 1).reg)∩A.V):
    ∃W:PhysicalAttachment (A.H ''E) (A.H ''B) (A.D\A.H ''B),
      W.p=A.H (C.H.symm (V 1).x)∧
      A.H (C.H.symm (V (s+1)).x)∈W.B∩((A.H ''E)\A.H ''B)∧
      (∀t:I,A.H (Γ t)∈W.B)∧(∀t:I,0<t→A.H (Λ t)∈W.B)∧
      (∀t:I,A.Q (A.H (Γ t))=Γ t)∧(∀t:I,0<t→A.Q (A.H (Λ t))=Λ t):=by
  have hVfull:IsPreconnected A.Vᶜ:=TauCeti.isPreconnected_compl_of_isPreconnected_frontier
    A.Vjordan.isOpen A.Vjordan.isJordanCurve_frontier.isConnected.isPreconnected
  have hNewV:C.H.symm (V (s+1)).x∈A.V:=A.KV (hEK hNew.1)
  have hΓ':∀t:I,Γ t∈(C.H.symm ''(V 1).reg)∩A.V:=by
    intro t
    by_cases ht:0<t
    · exact hΓ t ht
    · have ht0:t=0:=le_antisymm (le_of_not_gt ht) (show (0:I)≤t from t.2.1)
      rw [ht0,Γ.source]
      exact ⟨mem_image_of_mem _ hNewReg,hNewV⟩
  obtain ⟨W,hp,hNew',hΛ',hΓ'',hQΛ,hQΓ⟩:=actual_H4_sewn_reference_attachment
    C.ha (V 1) C.H C.Himg hEc hEp hEC hBc hBE
    A.Vjordan.isOpen A.Vjordan.isBounded hVfull (hEK.trans A.KV)
    A (subset_refl _) hDis hNew (by simpa using hNewReg) hOld Λ Γ hΛ hΓ'
  exact ⟨W,hp,hNew',hΓ'',hΛ',hQΓ,hQΛ⟩

end GeneralMultibrot.ActualDLRealAttachment
