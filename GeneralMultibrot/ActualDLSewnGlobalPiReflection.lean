/- The actual sewn-to-original refined immersion reflects based
homotopies. Forget the younger holes lying in other old bushes,
then use the genuine common physical cap compression, which
does not assume a locally connected physical compact continuum. -/
module
public import GeneralMultibrot.ActualDLSewnFiberSeparator
public import GeneralMultibrot.ActualFilledInclusionPiReflection
@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function Bornology
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLSewnFiberSeparator GeneralMultibrot.ActualFilledInclusionPiReflection
namespace GeneralMultibrot.ActualDLSewnGlobalPiReflection
set_option maxHeartbeats 2200000

theorem actual_sewn_global_pi_reflection {p:ℕ}{V L:Set ℂ}{K:Fin p→Set ℂ}(i:Fin p)
    (hV:IsOpen V)(hVs:IsSimplyConnected V)(hVb:IsBounded V)
    (hKV:∀j,K j⊆V)(hL:L⊆⋃j,K j)
    (hK:IsCompact (K i))(hKc:IsPreconnected (K i))(hKf:IsPreconnected (K i)ᶜ)(hKn:(K i).Nontrivial)
    (A:FilledEnd (V\⋃j,K j) (K i)):
    let X:=A.D\A.H ''(K i∩L)
    let Y:=V\L
    let J:X→Y:=fun z=>⟨A.Q z,actual_sewn_refined_projection i hKV hL A z.2⟩
    ∀ (hJ:Continuous J)(x:X)(α β:Path x x),
      (α.map hJ).Homotopic (β.map hJ)→α.Homotopic β:=by
  dsimp only
  let X:=A.D\A.H ''(K i∩L)
  let Y:=V\L
  let C:=K i∩L
  let U:=A.H ⁻¹' A.D
  let Uc:=U\C
  let Vc:=V\C
  let O:=A.V∩V
  have hQm:MapsTo A.Q X Y:=actual_sewn_refined_projection i hKV hL A
  let J:X→Y:=fun z=>⟨A.Q z,hQm z.2⟩
  obtain ⟨hU,hUb,hUs⟩:=actual_filled_pullback_disk A
  have hKU:K i⊆U:=fun z hz=>A.CD (A.HC ▸ mem_image_of_mem A.H hz)
  have hOO:IsOpen O:=A.Vjordan.isOpen.inter hV
  have hKO:K i⊆O:=subset_inter A.KV (hKV i)
  have hOU:O⊆U:=fun z hz=>A.HV (mem_image_of_mem A.H hz.1)
  have hIm:A.H ''Uc=X:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨hw.1,?_⟩
      rintro ⟨v,hv,he⟩
      exact hw.2 (A.H.injective he ▸ hv)
    · intro hz
      refine ⟨A.H.symm z,⟨?_,?_⟩,A.H.apply_symm_apply z⟩
      · change A.H (A.H.symm z)∈A.D;rw[A.H.apply_symm_apply];exact hz.1
      · exact fun h=>hz.2 ⟨_,h,A.H.apply_symm_apply z⟩
  let e:Uc≃ₜX:=(A.H.image Uc).trans (Homeomorph.setCongr hIm)
  have he(z:Uc):(e z:ℂ)=A.H z:=rfl
  let r:Y→Vc:=fun z=>⟨z,⟨z.2.1,fun h=>z.2.2 h.2⟩⟩
  have hrc:Continuous r:=continuous_subtype_val.subtype_mk _
  let j:ℂ→ℂ:=A.Q∘A.H
  have hjm:MapsTo j Uc Vc:=by
    intro z hz
    exact (r (J (e ⟨z,hz⟩))).2
  have hjc:ContinuousOn j Uc:=A.Qdiff.continuousOn.comp A.H.continuous.continuousOn (fun z hz=>hz.1)
  have hjid:EqOn j id O:=fun z hz=>A.QH hz.1
  have hRefl:=actual_common_bush_pi_one_reflection hU hUs hUb hV hVs hVb hK hKc hKf hKn
    hKU (hKV i) (show C⊆K i from inter_subset_left) hOO hKO hOU inter_subset_right hjm hjc hjid
  let j₀:Uc→Vc:=hjm.restrict
  have hj₀c:Continuous j₀:=(continuousOn_iff_continuous_domRestrict.mp hjc).subtype_mk _
  have hComm(z:X):j₀ (e.symm z)=r (J z):=by
    apply Subtype.ext
    change A.Q (A.H (e.symm z:ℂ))=A.Q z
    rw[←he,e.apply_symm_apply]
  intro hJ x α β hHom
  change Continuous J at hJ
  have hMap:=hHom.map (⟨r,hrc⟩ : C(Y,Vc))
  have hα:((α.map e.symm.continuous).map hj₀c)=((α.map hJ).map hrc).cast (hComm x) (hComm x):=by
    ext t;exact congrArg Subtype.val (hComm (α t))
  have hβ:((β.map e.symm.continuous).map hj₀c)=((β.map hJ).map hrc).cast (hComm x) (hComm x):=by
    ext t;exact congrArg Subtype.val (hComm (β t))
  have hNew:((α.map e.symm.continuous).map hj₀c).Homotopic ((β.map e.symm.continuous).map hj₀c):=by
    rw[hα,hβ];exact hMap.pathCast (hComm x) (hComm x)
  have hS:=hRefl hj₀c (e.symm x) (α.map e.symm.continuous) (β.map e.symm.continuous) hNew
  have hR:=hS.map (⟨e,e.continuous⟩ : C(Uc,X))
  have hα':((α.map e.symm.continuous).map e.continuous).cast (e.apply_symm_apply x).symm (e.apply_symm_apply x).symm=α:=by
    ext t;exact congrArg Subtype.val (e.apply_symm_apply (α t))
  have hβ':((β.map e.symm.continuous).map e.continuous).cast (e.apply_symm_apply x).symm (e.apply_symm_apply x).symm=β:=by
    ext t;exact congrArg Subtype.val (e.apply_symm_apply (β t))
  rw[←hα',←hβ']
  exact hR.pathCast (e.apply_symm_apply x).symm (e.apply_symm_apply x).symm

end GeneralMultibrot.ActualDLSewnGlobalPiReflection
