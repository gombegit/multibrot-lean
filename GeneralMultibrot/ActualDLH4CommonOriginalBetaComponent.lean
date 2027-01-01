/- The common physical target attachment for the short and long
depth references is the clipped fixed original normalized beta
sector on the WHOLE parent phase, not either inflated source
obstacle. Both positive target halves are in the component
containing the genuine beta point. -/
module
public import GeneralMultibrot.ActualDLReferenceHybridAttachment
public import GeneralMultibrot.ActualDLContextPeriodicPhaseData
public import GeneralMultibrot.ActualDLH4CommonTargetBetaMark
@[expose] public section
open Set Filter Topology Function Complex Bornology unitInterval
open GeneralMultibrot
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLMaximalPruning
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_common_original_beta_component {d p q:ℕ}{hd:2≤d}{c a:ℂ}
    (C:Context d p q hd c a)(R:RaySector hd a)
    {B U:Set ℂ}(hBc:IsCompact B)(hBC:B⊆C.K)
    (hU:IsOpen U)(hUb:IsBounded U)(hUf:IsPreconnected Uᶜ)(hCU:C.K⊆U)
    (hOld:C.H.symm R.x∈B)(hDis:Disjoint (C.H ''B) R.reg)
    {β:ℂ}(hβK:β∈filledJuliaSet d a)(hβR:β∈R.reg)
    (Λ₀ Λ₁:Path (C.H.symm R.x) (C.H.symm β))
    (hΛ₀:∀t:I,0<t→Λ₀ t∈(C.H.symm ''R.reg)∩U)
    (hΛ₁:∀t:I,0<t→Λ₁ t∈(C.H.symm ''R.reg)∩U):
    ∃D:PhysicalAttachment C.K B (U\B),D.p=C.H.symm R.x∧
      C.H.symm β∈D.B∩(C.K\B)∧
      (∀t:I,0<t→Λ₀ t∈D.B)∧(∀t:I,0<t→Λ₁ t∈D.B):=by
  obtain ⟨hKc,_⟩:=C.Kgeom
  obtain ⟨_,hPp,_,_⟩:=GeneralMultibrot.ActualLittleFillProperties.actual_little_fill_geometry hd C.hp C.P.L C.P.component C.P.bounded C.P.full C.P.skip C.P.zero
  have hKp:IsPreconnected C.K:=hPp.image _ (LittleReturnGeometry.return_continuous d c (C.i.val+1)).continuousOn
  have hβC:C.H.symm β∈C.K:=by
    obtain ⟨z,hz,he⟩:=(C.Himg.symm ▸ hβK : β∈C.H ''C.K)
    rw [←he,C.H.symm_apply_apply]
    exact hz
  have hβB:C.H.symm β∉B:=by
    intro h
    exact disjoint_left.1 hDis ⟨_,h,C.H.apply_symm_apply _⟩ hβR
  have hβE:C.H.symm β∈C.K\B:=⟨hβC,hβB⟩
  obtain ⟨D,hD,hp,hβD⟩:=actual_H4_hybrid_model_attachment C.ha R C.H C.Himg
    hKc hKp (subset_refl _) hBc hBC hU hUb hUf hCU hOld hDis hβE
    (by simpa using hβR)
  have hOne (Λ:Path (C.H.symm R.x) (C.H.symm β))
      (hΛ:∀t:I,0<t→Λ t∈(C.H.symm ''R.reg)∩U):
      ∀t:I,0<t→Λ t∈D.B:=by
    have hConn:IsPreconnected (Λ '' Ioc (0:I) 1):=isPreconnected_Ioc.image _ Λ.continuous.continuousOn
    have hSub:Λ '' Ioc (0:I) 1⊆(C.H.symm ''R.reg)∩U:=by
      rintro _ ⟨t,ht,rfl⟩;exact hΛ t ht.1
    have hPoint:C.H.symm β∈Λ '' Ioc (0:I) 1:=⟨1,⟨by norm_num,le_rfl⟩,Λ.target⟩
    intro t ht
    rw [hD]
    exact hConn.subset_connectedComponentIn hPoint hSub ⟨t,⟨ht,t.2.2⟩,rfl⟩
  exact ⟨D,hp,⟨hβD,hβE⟩,hOne Λ₀ hΛ₀,hOne Λ₁ hΛ₁⟩

end GeneralMultibrot.ActualDLRealAttachment
