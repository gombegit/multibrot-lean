/- The literal normalized fat chain, physical marked window
transfer and actual whole inverse source tree give the entire
sewn fat registry endpoint geometry. No assumed original-side
sector labels or physical endpoint choices. -/
module
public import GeneralMultibrot.ActualDLSewnFatPrefixGeometry
public import GeneralMultibrot.ActualDLPhysicalFatWindowContacts
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualDLSewnFatPrefixGeometry GeneralMultibrot.ActualDLPhysicalFatWindowContacts
open GeneralMultibrot.ActualDLPhysicalMarkContext GeneralMultibrot.ActualDLModelWindowChain
open GeneralMultibrot.ActualDLPhysicalMarkerPairs
open GeneralMultibrot.ActualDLMaximalPruning
namespace GeneralMultibrot.ActualDLPhysicalFatPrefixGeometry
set_option maxHeartbeats 1700000

/-- All genuine physical fat test sets and terminal windows from
a single normalized beta-side chain and its actual global phase
chart. Containment in the selected pruned inverse tree is supplied
by actual component membership, not assumed equality of whole
global bouquets with their normalized residue. -/
theorem actual_fat_prefix_geometry_from_model {d p q:ℕ}{hd:2≤d}{c a:ℂ}(C:Context d p q hd c a)
    {T B:Set ℂ}(hB:IsCompact B)(hBc:IsPreconnected B)
    (hBT:C.H.symm ''B⊆T)
    (R:ℕ→Set ℂ)(V:ℕ→RaySector hd a)(W:(t:ℕ)→MarkedSector C t (V t))
    (hR0:R 0⊆B)(hR:∀t,IsCompact (R t)∧IsConnected (R t)∧IsPreconnected (R t)ᶜ∧(R t).Nontrivial)
    (hRT:∀t,C.H.symm ''R t⊆T)(hRG:∀t,R t⊆filledJuliaSet d a)
    (hTouch:∀t,R t∩R (t+1)={(V (t+1)).x})
    (hDis:∀s t,s+2≤t→Disjoint (R s) (R t))
    (hBP:∀t,0<t→B∩R t⊆{(V t).x})
    (hWin:∀t,R t∩(filledJuliaSet d a∩closure (V (t+1)).reg)={(V (t+1)).x})
    (hNe:∀t,(V t).x≠(V (t+1)).x)
    (hAtt:∀t,Attached hd c (C.H.symm ''R t))
    (t:Fin 4→ℕ)(ht:∀i,0<t i):
    ∃G:FatPrefixGeometry hd c T (C.H.symm ''B),
      G.C=(fun t=>C.H.symm ''R t)∧G.w=(fun t=>(W (t+1)).S.x)∧G.t=t∧
      ∀i,G.V i=(W (t i+1)).S:=by
  let P:ℕ→Set ℂ:=fun t=>C.H.symm ''R t
  let w:ℕ→ℂ:=fun t=>(W (t+1)).S.x
  have hw(t:ℕ):C.H.symm (V (t+1)).x=w t:=by dsimp[w];rw[←(W (t+1)).xImage];simp
  have hTouch₀(t:ℕ):P t∩P (t+1)={w t}:=by
    dsimp[P];rw[←image_inter C.H.symm.injective,hTouch,image_singleton,hw]
  have hDis₀:∀s t,s+2≤t→Disjoint (P s) (P t):=fun s t h=>Set.disjoint_image_of_injective C.H.symm.injective (hDis s t h)
  have hBP₀:∀t,0<t→(C.H.symm ''B)∩P t⊆{w (t-1)}:=by
    intro t ht
    dsimp[P]
    rw[←image_inter C.H.symm.injective]
    rintro z ⟨v,hv,rfl⟩
    have he:v=(V t).x:=mem_singleton_iff.1 (hBP t ht hv)
    rw[he]
    have ht':t-1+1=t:=by omega
    exact mem_singleton_iff.2 (ht' ▸ hw (t-1))
  have hPwin(t:ℕ):P t∩closure (W (t+1)).S.reg={w t}:=by
    ext z;constructor
    · rintro ⟨hzP,hzW⟩
      have hz:z∈C.K∩C.H⁻¹'R t:=actual_context_model_subset C (hRG t) ▸ hzP
      have hh:C.H z∈filledJuliaSet d a∩closure (V (t+1)).reg:=MarkedSector.closed_material (W (t+1)) ▸ mem_image_of_mem _ ⟨hz.1,hzW⟩
      have he:C.H z=(V (t+1)).x:=mem_singleton_iff.1 (hWin t ▸ (show C.H z∈R t∩_ from ⟨hz.2,hh⟩))
      exact mem_singleton_iff.2 (C.H.injective (he.trans (W (t+1)).xImage.symm))
    · intro hz
      have he:z=w t:=mem_singleton_iff.1 hz
      subst z
      refine ⟨(hTouch₀ t |>.symm ▸ mem_singleton _).1,?_⟩
      have hh:(W (t+1)).S.x∈closure (W (t+1)).S.reg∩filledJuliaSet d c:=((W (t+1)).S.closed_filled C.hc).symm ▸ Or.inr (mem_singleton _)
      exact hh.1
  have hne₀(i:Fin 4):w (t i-1)≠w (t i):=by
    have he:t i-1+1=t i:=by have:=ht i;omega
    dsimp[w];rw[he]
    intro he'
    exact hNe (t i) ((W (t i)).xImage.symm.trans ((congrArg C.H he').trans (W (t i+1)).xImage))
  have hP(t:ℕ):IsCompact (P t)∧IsConnected (P t)∧IsPreconnected (P t)ᶜ∧(P t).Nontrivial:=by
    obtain ⟨hRc,hRp,hRf,hRn⟩:=hR t
    refine ⟨hRc.image C.H.symm.continuous,C.H.symm.isConnected_image.mpr hRp,?_,hRn.image C.H.symm.injective⟩
    dsimp[P];rw[←Set.image_compl_eq C.H.symm.bijective];exact C.H.symm.isPreconnected_image.mpr hRf
  exact ⟨⟨P,w,fun i=>(W (t i+1)).S,t,ht,hB.image C.H.symm.continuous,
    C.H.symm.isPreconnected_image.mpr hBc,hBT,image_mono hR0,hP,hRT,hTouch₀,hDis₀,hBP₀,fun _=>rfl,
    fun i=>hPwin _,hne₀,fun i=>hAtt _⟩,rfl,rfl,rfl,fun _=>rfl⟩

end GeneralMultibrot.ActualDLPhysicalFatPrefixGeometry
