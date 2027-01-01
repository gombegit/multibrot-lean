/- Actual AL3.0 physical inverse of the compressed embedded sewn
restriction. This does not invert the possibly noninjective sewn
projection on its whole domain. The complete compressed path,
the marked cap contacts, and both true one-step maps are retained
by the same genuine small physical inverse. -/
module
public import GeneralMultibrot.ActualALPLRestrictionEmbedding
public import GeneralMultibrot.CanonicalActualALCompressedRealization
@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.CanonicalActualALRealizationStep
noncomputable section
namespace GeneralMultibrot.ActualALCompressedPhysicalPath
set_option maxHeartbeats 1800000

/-- The genuine compact-cap marking under one actual injective
embedded physical disk. The new inverse is ONLY on that disk. -/
theorem actual_embedded_physical_inverse {Y K O V:Set ℂ}
    (A:FilledEnd Y K)(hO:IsOpen O)(hOD:O⊆A.D)
    (hCap:A.C⊆O)(hQ:BijOn A.Q O V):
    ∃e:OpenPartialHomeomorph ℂ ℂ,e.source=V∧e.target=O∧
      DifferentiableOn ℂ e V∧(∀z∈O,e (A.Q z)=z)∧
      (∀z∈V,A.Q (e z)=z)∧
      ∀T⊆K,∀z∈V,e z∈A.H '' T↔z∈T:=by
  let D:=A.Qdiff.mono hOD
  let f:=D.toOpenPartialHomeomorph hO hQ.injOn
  have hfs:f.source=O:=D.toOpenPartialHomeomorph_source hO hQ.injOn
  have hft:f.target=V:=(D.toOpenPartialHomeomorph_target hO hQ.injOn).trans hQ.image_eq
  have hf:∀z:ℂ,f z=A.Q z:=D.toOpenPartialHomeomorph_apply hO hQ.injOn
  have hd:DifferentiableOn ℂ f.symm V:=by
    rw[←hQ.image_eq];exact D.differentiableOn_toOpenPartialHomeomorph_symm hO hQ.injOn
  refine ⟨f.symm,hft,hfs,hd,?_,?_,?_⟩
  · intro z hz
    rw[←hf]
    exact f.left_inv (hfs.symm▸hz)
  · intro z hz
    rw[←hf]
    exact f.right_inv (hft.symm▸hz)
  · intro T hTK z hz
    constructor
    · rintro ⟨w,hw,hEq⟩
      have he:A.Q (A.H w)=w:=A.QH (A.KV (hTK hw))
      have hzQ:A.Q (f.symm z)=z:=by rw[←hf];exact f.right_inv (hft.symm▸hz)
      rw[hEq,hzQ] at he
      exact he.symm▸hw
    · intro hzT
      have hzO:A.H z∈O:=hCap (A.HC▸mem_image_of_mem A.H (hTK hzT))
      have hzQ:A.Q (A.H z)=z:=A.QH (A.KV (hTK hzT))
      have he:=f.left_inv (hfs.symm▸hzO)
      rw[hf,hzQ] at he
      exact ⟨z,hzT,he.symm⟩

/-- Both true physical inverse charts realize the compressed
literal path and its two one-step images. All contact predicates
are simultaneously exact for EVERY subset of the appropriate
physical compact cap, not just a selected endpoint. -/
theorem actual_AL_compressed_physical_path
    {V₀ V₁ Y₀ Y₁ K₀ K₁:Set ℂ}
    (E₀:FilledEnd (V₀\K₀) K₀)(E₁:FilledEnd (V₁\K₁) K₁)
    (A₀:FilledEnd Y₀ K₀)(A₁:FilledEnd Y₁ K₁)
    (W:NestedInclusion A₁ A₀){F:ℂ→ℂ}{d e:ℕ}(S:MarkedReturn A₁ A₀ F d)
    (W₀:NestedInclusion E₁ E₀)(R:MarkedReturn E₁ E₀ F e)
    (J₀:NestedInclusion E₀ A₀)(J₁:NestedInclusion E₁ A₁)
    (hQ₀:BijOn A₀.Q (J₀.G '' E₀.D) V₀)(hQ₁:BijOn A₁.Q (J₁.G '' E₁.D) V₁)
    (hCap₀:A₀.C⊆J₀.G '' E₀.D)(hCap₁:A₁.C⊆J₁.G '' E₁.D)
    (hOpen₀:IsOpen (J₀.G '' E₀.D))(hOpen₁:IsOpen (J₁.G '' E₁.D))
    (hW:EqOn (W.G∘J₁.G) (J₀.G∘W₀.G) E₁.D)(hS:EqOn (S.G∘J₁.G) (J₀.G∘R.G) E₁.D):
    ∃B₀ B₁:OpenPartialHomeomorph ℂ ℂ,
      B₀.source=V₀∧B₀.target=J₀.G '' E₀.D∧DifferentiableOn ℂ B₀ V₀∧
      B₁.source=V₁∧B₁.target=J₁.G '' E₁.D∧DifferentiableOn ℂ B₁ V₁∧
      (∀z∈V₀,A₀.Q (B₀ z)=z)∧(∀z∈V₁,A₁.Q (B₁ z)=z)∧
      ∀δ:C(I,ℂ), (∀t,δ t∈J₁.G '' E₁.D)→
      ∃γ:C(I,ℂ),(∀t,γ t∈V₁∧δ t=B₁ (γ t)∧W.G (δ t)=B₀ (γ t)∧S.G (δ t)=B₀ (F (γ t)))∧
        (∀T⊆K₁,δ ⁻¹'(A₁.H '' T)=γ ⁻¹'T)∧
        (∀T⊆K₀,(W.G∘δ) ⁻¹'(A₀.H '' T)=γ ⁻¹'T)∧
        ∀T⊆K₀,(S.G∘δ) ⁻¹'(A₀.H '' T)=(F∘γ)⁻¹'T:=by
  have hO₀:J₀.G '' E₀.D⊆A₀.D:=J₀.maps.image_subset
  have hO₁:J₁.G '' E₁.D⊆A₁.D:=J₁.maps.image_subset
  obtain ⟨B₀,hB₀s,hB₀t,hB₀d,hB₀inv,hB₀Q,hB₀cap⟩:=actual_embedded_physical_inverse A₀ hOpen₀ hO₀ hCap₀ hQ₀
  obtain ⟨B₁,hB₁s,hB₁t,hB₁d,hB₁inv,hB₁Q,hB₁cap⟩:=actual_embedded_physical_inverse A₁ hOpen₁ hO₁ hCap₁ hQ₁
  refine ⟨B₀,B₁,hB₀s,hB₀t,hB₀d,hB₁s,hB₁t,hB₁d,hB₀Q,hB₁Q,?_⟩
  intro δ hδ
  have hδD(t:I):δ t∈A₁.D:=hO₁ (hδ t)
  let γ:C(I,ℂ):=⟨A₁.Q∘δ,A₁.Qdiff.continuousOn.comp_continuous δ.continuous hδD⟩
  have hWδ(t:I):W.G (δ t)∈J₀.G '' E₀.D:=by
    obtain ⟨z,hz,he⟩:=hδ t
    rw[←he,show W.G (J₁.G z)=J₀.G (W₀.G z) from hW hz]
    exact mem_image_of_mem _ (W₀.maps hz)
  have hSδ(t:I):S.G (δ t)∈J₀.G '' E₀.D:=by
    obtain ⟨z,hz,he⟩:=hδ t
    rw[←he,show S.G (J₁.G z)=J₀.G (R.G z) from hS hz]
    exact mem_image_of_mem _ (R.maps hz)
  have hγ(t:I):γ t∈V₁:=hQ₁.mapsTo (hδ t)
  have hγ₀(t:I):γ t∈V₀:=by
    change A₁.Q (δ t)∈V₀
    rw[←W.rel _ (hδD t)]
    exact hQ₀.mapsTo (hWδ t)
  have hFγ(t:I):F (γ t)∈V₀:=by
    change F (A₁.Q (δ t))∈V₀
    rw[←S.rel _ (hδD t)]
    exact hQ₀.mapsTo (hSδ t)
  have hp(t:I):δ t=B₁ (γ t):=(hB₁inv _ (hδ t)).symm
  have hq(t:I):W.G (δ t)=B₀ (γ t):=by
    change W.G (δ t)=B₀ (A₁.Q (δ t))
    rw[←W.rel _ (hδD t)]
    exact (hB₀inv _ (hWδ t)).symm
  have hr(t:I):S.G (δ t)=B₀ (F (γ t)):=by
    change S.G (δ t)=B₀ (F (A₁.Q (δ t)))
    rw[←S.rel _ (hδD t)]
    exact (hB₀inv _ (hSδ t)).symm
  refine ⟨γ,fun t=>⟨hγ t,hp t,hq t,hr t⟩,?_,?_,?_⟩
  · intro T hT
    ext t
    change δ t∈A₁.H '' T↔γ t∈T
    rw[hp];exact hB₁cap T hT _ (hγ t)
  · intro T hT
    ext t
    change W.G (δ t)∈A₀.H '' T↔γ t∈T
    rw[hq];exact hB₀cap T hT _ (hγ₀ t)
  · intro T hT
    ext t
    change S.G (δ t)∈A₀.H '' T↔F (γ t)∈T
    rw[hr];exact hB₀cap T hT _ (hFγ t)

end GeneralMultibrot.ActualALCompressedPhysicalPath
