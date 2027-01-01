/-
Private general-degree Multibrot AL5.1.3. Topological pi₁ reflection
for the actual sewn NONPROPER inclusion of two filled disks with
different holomorphic cap coordinates. The global ambient cap
homeomorphisms are used ONLY topologically. The analytic width
comparison uses the original filled holomorphic map, not their global
conjugate. This avoids assuming the cap homeomorphisms conformal
outside their common marked neighborhoods.
-/
module
public import GeneralMultibrot.ActualFilledEndDataCore
public import GeneralMultibrot.CanonicalActualPiOne

@[expose] public section
open Set Filter Topology Function Complex Metric Bornology unitInterval
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualFilledInclusionPiReflection
set_option maxHeartbeats 1800000

/-- Pulling a true bounded filled disk back by a full ambient
topological homeomorphism preserves boundedness and simple connectivity.
No conformality assertion is made. -/
theorem actual_filled_pullback_disk {Y K:Set ℂ}(A:FilledEnd Y K):
    let U:=A.H ⁻¹' A.D
    IsOpen U∧IsBounded U∧IsSimplyConnected U:=by
  let U:=A.H ⁻¹' A.D
  have hImage:A.H '' U=A.D:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩;exact hw
    · intro hz;exact ⟨A.H.symm z,by change A.H (A.H.symm z)∈A.D;rw [A.H.apply_symm_apply];exact hz,A.H.apply_symm_apply z⟩
  let e:U≃ₜA.D:=(A.H.image U).trans (Homeomorph.setCongr hImage)
  have hUb:IsBounded U:=by
    have hC:IsCompact (closure A.D):=Metric.isCompact_of_isClosed_isBounded isClosed_closure A.Dbounded.closure
    exact (hC.image A.H.symm.continuous).isBounded.subset (fun z hz=>⟨A.H z,subset_closure hz,A.H.symm_apply_apply z⟩)
  exact ⟨A.Dopen.preimage A.H.continuous,hUb,e.toHomotopyEquiv.simplyConnectedSpace_iff.mpr A.Dsimply⟩

/-- The actual source/target punctured filled disks carry copies of
the SAME physical full enclosing compact continuum K. Topological
conjugation near K converts the sewn physical inclusion to the actual
near-identity disk-compression theorem, then transports based-loop
reflection back to the original analytic filled charts. -/
theorem actual_filled_inclusion_pi_one_reflection {Y Y' K₀ K₀' K C O:Set ℂ}
    (A:FilledEnd Y K₀)(B:FilledEnd Y' K₀')
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)(hC:C⊆K)
    (hO:IsOpen O)(hKO:K⊆O)(hAO:A.H '' O⊆A.D)(hBO:B.H '' O⊆B.D)
    {J:ℂ→ℂ}(Jm:MapsTo J (A.D\A.H '' C) (B.D\B.H '' C))
    (Jc:ContinuousOn J (A.D\A.H '' C))(Jid:∀z∈O,J (A.H z)=B.H z):
    ∀ (hJ:Continuous Jm.restrict) (x:↥(A.D\A.H '' C)) (α β:Path x x),
      (α.map hJ).Homotopic (β.map hJ)→α.Homotopic β:=by
  let U:=A.H ⁻¹' A.D;let V:=B.H ⁻¹' B.D
  let X:=A.D\A.H '' C;let Yt:=B.D\B.H '' C
  let Uc:=U\C;let Vc:=V\C
  obtain ⟨hU,hUb,hUs⟩:=actual_filled_pullback_disk A
  obtain ⟨hV,hVb,hVs⟩:=actual_filled_pullback_disk B
  have hOU:O⊆U:=fun z hz=>hAO (mem_image_of_mem _ hz)
  have hOV:O⊆V:=fun z hz=>hBO (mem_image_of_mem _ hz)
  have hImU:A.H '' Uc=X:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨hw.1,?_⟩
      rintro ⟨v,hv,he⟩;exact hw.2 (A.H.injective he ▸ hv)
    · intro hz
      refine ⟨A.H.symm z,⟨?_,?_⟩,A.H.apply_symm_apply z⟩
      · change A.H (A.H.symm z)∈A.D;rw [A.H.apply_symm_apply];exact hz.1
      · intro hc;exact hz.2 ⟨A.H.symm z,hc,A.H.apply_symm_apply z⟩
  have hImV:B.H '' Vc=Yt:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨hw.1,?_⟩
      rintro ⟨v,hv,he⟩;exact hw.2 (B.H.injective he ▸ hv)
    · intro hz
      refine ⟨B.H.symm z,⟨?_,?_⟩,B.H.apply_symm_apply z⟩
      · change B.H (B.H.symm z)∈B.D;rw [B.H.apply_symm_apply];exact hz.1
      · intro hc;exact hz.2 ⟨B.H.symm z,hc,B.H.apply_symm_apply z⟩
  let e:Uc≃ₜX:=(A.H.image Uc).trans (Homeomorph.setCongr hImU)
  let f:Vc≃ₜYt:=(B.H.image Vc).trans (Homeomorph.setCongr hImV)
  have he(z:Uc):(e z:ℂ)=A.H z:=rfl
  have hf(z:Vc):(f z:ℂ)=B.H z:=rfl
  have heInv(z:X):(e.symm z:ℂ)=A.H.symm z:=by
    apply A.H.injective
    rw [←he (e.symm z),e.apply_symm_apply,A.H.apply_symm_apply]
  have hfInv(z:Yt):(f.symm z:ℂ)=B.H.symm z:=by
    apply B.H.injective
    rw [←hf (f.symm z),f.apply_symm_apply,B.H.apply_symm_apply]
  let J₀:X→Yt:=Jm.restrict
  let L:=B.H.symm∘J∘A.H
  have hLm:MapsTo L Uc Vc:=by
    intro z hz
    let z':Uc:=⟨z,hz⟩
    have hV':(f.symm (J₀ (e z')):ℂ)∈Vc:=(f.symm (J₀ (e z'))).2
    simpa [L,J₀,hfInv,he] using hV'
  have hLc:ContinuousOn L Uc:=B.H.symm.continuous.comp_continuousOn (Jc.comp A.H.continuous.continuousOn
    (fun z hz=>by
      change A.H z∈X
      rw [←hImU]
      exact mem_image_of_mem A.H hz))
  have hLid:EqOn L id O:=by intro z hz;dsimp [L];rw [Jid z hz,B.H.symm_apply_apply]
  let L₀:Uc→Vc:=hLm.restrict
  have hL0c:Continuous L₀:=(continuousOn_iff_continuous_domRestrict.mp hLc).subtype_mk _
  have hComm:∀z:Uc,f (L₀ z)=J₀ (e z):=by
    intro z;apply Subtype.ext
    change B.H (B.H.symm (J (A.H z)))=J (e z)
    rw [B.H.apply_symm_apply,he]
  have hCommInv:∀z:X,L₀ (e.symm z)=f.symm (J₀ z):=by
    intro z;apply f.injective;rw [hComm,e.apply_symm_apply,f.apply_symm_apply]
  have hReflection:=actual_common_bush_pi_one_reflection hU hUs hUb hV hVs hVb hK hKc hKf hKn
    (hKO.trans hOU) (hKO.trans hOV) hC hO hKO hOU hOV hLm hLc hLid
  intro hJ x α β hAB
  have hMapped:=hAB.map (⟨f.symm,f.symm.continuous⟩ : C(Yt,Vc))
  have hα:((α.map e.symm.continuous).map hL0c)=((α.map hJ).map f.symm.continuous).cast
      (hCommInv x) (hCommInv x):=by
    ext t
    exact congrArg Subtype.val (hCommInv (α t))
  have hβ:((β.map e.symm.continuous).map hL0c)=((β.map hJ).map f.symm.continuous).cast
      (hCommInv x) (hCommInv x):=by
    ext t
    exact congrArg Subtype.val (hCommInv (β t))
  have hAB':((α.map e.symm.continuous).map hL0c).Homotopic ((β.map e.symm.continuous).map hL0c):=by
    rw [hα,hβ]
    exact hMapped.pathCast (hCommInv x) (hCommInv x)
  have hSource:=hReflection hL0c (e.symm x) (α.map e.symm.continuous) (β.map e.symm.continuous) hAB'
  have hResult:=hSource.map (⟨e,e.continuous⟩ : C(Uc,X))
  have hα' : ((α.map e.symm.continuous).map e.continuous).cast (e.apply_symm_apply x).symm (e.apply_symm_apply x).symm=α:=by
    ext t;exact congrArg Subtype.val (e.apply_symm_apply (α t))
  have hβ' : ((β.map e.symm.continuous).map e.continuous).cast (e.apply_symm_apply x).symm (e.apply_symm_apply x).symm=β:=by
    ext t;exact congrArg Subtype.val (e.apply_symm_apply (β t))
  rw [←hα',←hβ']
  exact hResult.pathCast (e.apply_symm_apply x).symm (e.apply_symm_apply x).symm

end GeneralMultibrot.ActualFilledInclusionPiReflection
