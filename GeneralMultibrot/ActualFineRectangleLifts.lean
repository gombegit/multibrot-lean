/-
Private general-degree Multibrot AL(S3). The exact number of holomorphic
lifts of a genuine embedded canonical rectangle, no omitted sheets or
spurious overlap. The covering is the actual filled fine-complement
map of ActualFilledFineCover; this lemma does not assert the still
separate star/homotopy assignment of each sheet.
-/
module
public import GeneralMultibrot.CanonicalActualCoverEquivalence

@[expose] public section
open Set Filter Topology Complex Function
noncomputable section
namespace GeneralMultibrot.ActualFineRectangleLifts
set_option maxHeartbeats 1800000

/-- Analyticity of a true continuous lift through a regular
holomorphic covering follows locally from its actual derivative inverse. -/
theorem actual_regular_analytic_lift {A X:Set ℂ}{G k L:ℂ→ℂ}
    (hA:IsOpen A)(hX:IsOpen X)(hG:DifferentiableOn ℂ G X)
    (hGn:∀x∈X,deriv G x≠0)(hk:DifferentiableOn ℂ k A)
    (hL:ContinuousOn L A)(hLm:MapsTo L A X)
    (hRel:∀z∈A,G (L z)=k z):DifferentiableOn ℂ L A:=by
  intro z hz
  have hStrict:HasStrictDerivAt G (deriv G (L z)) (L z):=(hG.analyticAt (hX.mem_nhds (hLm hz))).hasStrictDerivAt
  have hne:=hGn _ (hLm hz)
  let inv:=hStrict.localInverse G (deriv G (L z)) (L z) hne
  have hInv:HasStrictDerivAt inv (deriv G (L z))⁻¹ (k z):=by
    rw [←hRel z hz]
    exact hStrict.to_localInverse _
  have hD:=hInv.hasDerivAt.differentiableAt.comp z (hk.differentiableAt (hA.mem_nhds hz))
  have hLeft:∀ᶠu in nhds (L z),inv (G u)=u:=hStrict.eventually_left_inverse _
  have hEq:L=ᶠ[nhds z]inv∘k:=by
    filter_upwards [(hL.continuousAt (hA.mem_nhds hz)).tendsto.eventually hLeft,hA.mem_nhds hz] with u hu hua
    change L u=inv (k u)
    rw [←hRel u hua];exact hu.symm
  exact (hD.congr_of_eventuallyEq hEq).differentiableWithinAt

/-- Exactly all holomorphic sheets over one actual simply connected
embedded rectangle, indexed by its complete true regular fiber. -/
theorem actual_complete_rectangle_sheet_family {A X Y:Set ℂ}{G k:ℂ→ℂ}
    (hAo:IsOpen A)(hAc:Convex ℝ A)(hX:IsOpen X)(hG:DifferentiableOn ℂ G X)
    (hGn:∀x∈X,deriv G x≠0)(hGM:MapsTo G X Y)
    (hCov:IsCoveringMap hGM.restrict)
    (hk:DifferentiableOn ℂ k A)(hkm:MapsTo k A Y)(hkI:InjOn k A)
    {z₀:ℂ}(hz₀:z₀∈A){e:ℕ}(hFin:{x:ℂ|x∈X∧G x=k z₀}.Finite)
    (hCard:{x:ℂ|x∈X∧G x=k z₀}.ncard=e):
    ∃ L:Fin e→ℂ→ℂ,
      (∀j,DifferentiableOn ℂ (L j) A∧MapsTo (L j) A X∧InjOn (L j) A∧∀z∈A,G (L j z)=k z)∧
      (∀i j,i≠j→Disjoint ((L i) '' A) ((L j) '' A))∧
      (⋃i,L i '' A)=X∩G ⁻¹'(k '' A):=by
  classical
  let g:X→Y:=hGM.restrict
  let k':C(A,Y):=⟨fun z=>⟨k z.1,hkm z.2⟩,(hk.continuousOn.comp_continuous continuous_subtype_val (fun z=>z.2)).subtype_mk _⟩
  letI:ContractibleSpace A:=hAc.contractibleSpace ⟨z₀,hz₀⟩
  letI:LocallyPathConnectedSpace A:=hAo.locallyPathConnectedSpace
  let I:={x:ℂ|x∈X∧G x=k z₀}
  letI:Fintype I:=hFin.fintype
  have hCard':Fintype.card I=e:=by rw [←Nat.card_eq_fintype_card,←Set.ncard_ofPred];exact hCard
  let E:Fin e≃I:=(finCongr hCard'.symm).trans (Fintype.equivFin I).symm
  let x₀:Fin e→X:=fun j=>⟨(E j).1,(E j).2.1⟩
  have hAnchor:∀j,g (x₀ j)=k' ⟨z₀,hz₀⟩:=fun j=>Subtype.ext (E j).2.2
  have hExists(j:Fin e):∃ l:C(A,X),l ⟨z₀,hz₀⟩=x₀ j∧g∘l=k':=by
    obtain ⟨l,⟨hl₀,hl⟩,_⟩:=hCov.existsUnique_continuousMap_lifts k' ⟨z₀,hz₀⟩ (x₀ j) (hAnchor j)
    exact ⟨l,hl₀,hl⟩
  choose l hL₀ hRel using hExists
  let L:Fin e→ℂ→ℂ:=fun j z=>if hz:z∈A then (l j ⟨z,hz⟩).1 else 0
  have hLC(j:Fin e):ContinuousOn (L j) A:=by
    rw [continuousOn_iff_continuous_domRestrict]
    have hh:Continuous (fun z:A=>(l j z).1):=continuous_subtype_val.comp (l j).continuous
    convert hh using 1
    funext z
    simp [L,Set.domRestrict_apply]
  have hLM(j:Fin e):MapsTo (L j) A X:=by
    intro z hz
    simpa [L,hz] using (l j ⟨z,hz⟩).2
  have hGL(j:Fin e):∀z∈A,G (L j z)=k z:=by
    intro z hz
    have h:=congrArg Subtype.val (congrFun (hRel j) ⟨z,hz⟩)
    simpa [L,g,k',hz,Function.comp_apply,ContinuousMap.comp_apply] using h
  have hInj(j:Fin e):InjOn (L j) A:=fun z hz w hw he=>hkI hz hw ((hGL j z hz).symm.trans ((congrArg G he).trans (hGL j w hw)))
  refine ⟨L,fun j=>⟨actual_regular_analytic_lift hAo hX hG hGn hk (hLC j) (hLM j) (hGL j),hLM j,hInj j,hGL j⟩,?_,?_⟩
  · intro i j hij
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    have hzw:z=w:=hkI hz hw ((hGL i z hz).symm.trans ((congrArg G he.symm).trans (hGL j w hw)))
    subst w
    have hSame: l i=l j:=by
      ext u
      exact congrArg (fun x:X=>x.1) (congrFun (hCov.eq_of_comp_eq (l i).continuous (l j).continuous ((hRel i).trans (hRel j).symm)
        ⟨z,hz⟩ (Subtype.ext (by simpa [L,hz] using he.symm))) u)
    have hE:x₀ i=x₀ j:=(hL₀ i).symm.trans (congrArg (fun l:C(A,X)=>l ⟨z₀,hz₀⟩) hSame |>.trans (hL₀ j))
    exact hij (E.injective (Subtype.ext (congrArg (fun x:X=>x.1) hE)))
  · ext w;constructor
    · intro hw
      obtain ⟨j,z,hz,rfl⟩:=mem_iUnion.mp hw
      exact ⟨hLM j hz,z,hz,(hGL j z hz).symm⟩
    · rintro ⟨hw,z,hz,he⟩
      let w':X:=⟨w,hw⟩
      obtain ⟨b,⟨hb₀,hb⟩,_⟩:=hCov.existsUnique_continuousMap_lifts k' ⟨z,hz⟩ w' (Subtype.ext he.symm)
      let v:=b ⟨z₀,hz₀⟩
      have hv:G v.1=k z₀:=congrArg Subtype.val (congrFun hb ⟨z₀,hz₀⟩)
      let j:=E.symm ⟨v.1,v.2,hv⟩
      have hBase:x₀ j=v:=Subtype.ext (congrArg (fun x:I=>x.1) (E.apply_symm_apply ⟨v.1,v.2,hv⟩))
      have hSame: l j=b:=by
        ext u
        exact congrArg (fun x:X=>x.1) (congrFun (hCov.eq_of_comp_eq (l j).continuous b.continuous ((hRel j).trans hb.symm)
          ⟨z₀,hz₀⟩ ((hL₀ j).trans hBase)) u)
      exact mem_iUnion.mpr ⟨j,z,hz,by simp [L,hz,hSame,hb₀,w']⟩

end GeneralMultibrot.ActualFineRectangleLifts
