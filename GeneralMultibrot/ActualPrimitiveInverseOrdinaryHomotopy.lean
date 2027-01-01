/- The exact adjacent forward global homotopy of the coherent marked
tower gives an ordinary inverse homotopy on the finer tested complement
inside the older center complement. This is NOT claimed proper: the
peripheral correction is dealt with separately. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveMarkedRootStage
namespace GeneralMultibrot.ActualPrimitiveInverseOrdinaryHomotopy
set_option maxHeartbeats 1500000

theorem totalHomeo_continuousOn {X Y:Set ℂ}(H:↥X≃ₜ↥Y):
    ContinuousOn (totalHomeo H) X:=by
  rw [continuousOn_iff_continuous_domRestrict]
  have h:X.domRestrict (totalHomeo H)=fun z:↥X=>(H z:ℂ):=by
    funext z;exact totalHomeo_apply H z.property
  rw [h]
  exact continuous_subtype_val.comp H.continuous

theorem totalHomeo_maps {X Y:Set ℂ}(H:↥X≃ₜ↥Y):MapsTo (totalHomeo H) X Y:=by
  intro z hz;rw [totalHomeo_apply H hz];exact (H ⟨z,hz⟩).property

theorem totalHomeo_left {X Y:Set ℂ}(H:↥X≃ₜ↥Y){z:ℂ}(hz:z∈X):
    totalHomeo H.symm (totalHomeo H z)=z:=by
  have hm:=totalHomeo_maps H hz
  rw [totalHomeo_apply H.symm hm]
  have he:(⟨totalHomeo H z,hm⟩:Y)=H ⟨z,hz⟩:=Subtype.ext (totalHomeo_apply H hz)
  rw [he,H.symm_apply_apply]

/-- Literal ordinary inverse adjacent homotopy, constructed from
the actual global forward homotopy and the two exact homeomorphisms. -/
theorem actual_inverse_ordinary_homotopy {X₀ X₁ Y₀ Y₁:Set ℂ}
    (hX:X₁⊆X₀)(hY:Y₁⊆Y₀)(H₀:↥X₀≃ₜ↥Y₀)(H₁:↥X₁≃ₜ↥Y₁)
    (hA:Htp X₁ Y₀ (totalHomeo H₀) (totalHomeo H₁)):
    Htp Y₁ X₀ (totalHomeo H₀.symm) (totalHomeo H₁.symm):=by
  obtain ⟨A,hAc,h0,h1,hMap⟩:=hA
  let R:ℝ × ℂ→ℝ × ℂ:=fun z=>(1-z.1,totalHomeo H₁.symm z.2)
  have hRc:ContinuousOn R (Icc 0 1 ×ˢY₁):=
    (continuousOn_const.sub continuousOn_fst).prodMk
      ((totalHomeo_continuousOn H₁.symm).comp continuousOn_snd (fun z hz=>hz.2))
  have hRm:MapsTo R (Icc 0 1 ×ˢY₁) (Icc 0 1 ×ˢX₁):=fun z hz=>
    ⟨⟨sub_nonneg.2 hz.1.2,sub_le_self _ hz.1.1⟩,totalHomeo_maps H₁.symm hz.2⟩
  let B:ℝ × ℂ→ℂ:=fun z=>totalHomeo H₀.symm (A (R z))
  refine ⟨B,(totalHomeo_continuousOn H₀.symm).comp (hAc.comp hRc hRm) (hMap.comp hRm),?_,?_,?_⟩
  · intro z hz
    have hz':totalHomeo H₁.symm z∈X₁:=totalHomeo_maps H₁.symm hz
    change totalHomeo H₀.symm (A (1-0,totalHomeo H₁.symm z))=_
    rw [sub_zero,h1 _ hz']
    have he:totalHomeo H₁ (totalHomeo H₁.symm z)=z:=by
      simpa only [Homeomorph.symm_symm] using totalHomeo_left H₁.symm hz
    rw [he]
  · intro z hz
    have hz':totalHomeo H₁.symm z∈X₀:=hX (totalHomeo_maps H₁.symm hz)
    change totalHomeo H₀.symm (A (1-1,totalHomeo H₁.symm z))=_
    rw [sub_self,h0 _ (totalHomeo_maps H₁.symm hz),totalHomeo_left H₀ hz']
  · exact (totalHomeo_maps H₀.symm).comp (hMap.comp hRm)
end GeneralMultibrot.ActualPrimitiveInverseOrdinaryHomotopy
#print axioms GeneralMultibrot.ActualPrimitiveInverseOrdinaryHomotopy.actual_inverse_ordinary_homotopy
