/- Exact original affine contact gaps of a genuine augmented
fine obstacle: compact extra material supplies all internal
contact times, with the original periodic endpoints included.
No finiteness of the extraneous contact set is necessary. -/
module
public import GeneralMultibrot.ActualALContactDecomposition
public import GeneralMultibrot.CanonicalActualALRealizationStep

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.ActualALContactDecomposition
open GeneralMultibrot.CanonicalActualALRealizationStep
noncomputable section
namespace GeneralMultibrot.ActualALContactGapTiming
set_option maxHeartbeats 1000000

theorem actual_AL_augmented_contact_gaps {C G Z Cusp:Set ℂ}(hZ:Z=C∪G)
    (hCG:C∩G⊆Cusp)(γ:C(I,ℂ))(h0:γ 0∈C)(h1:γ 1∈C)
    (hOut:∀t∈Ioo (0:I) 1,γ t∉C)(hNo:∀t:I,γ t∉Cusp):
    (∀s:I,s∈Ioo (0:I) 1→γ s∈G→(∀v∈Ioo (0:I) s,γ v∉G)→(0,s)∈actualContactGaps (γ ⁻¹' Z))∧
    (∀t:I,t∈Ioo (0:I) 1→γ t∈G→(∀v∈Ioo t (1:I),γ v∉G)→(t,1)∈actualContactGaps (γ ⁻¹' Z))∧
    (∀s t:I,s∈Ioo (0:I) 1→t∈Ioo (0:I) 1→s<t→γ s∈G→γ t∈G→
      (∀v∈Ioo s t,γ v∉G)→(s,t)∈actualContactGaps (γ ⁻¹' Z))∧
    ((∀v:I,γ v∉G)→(0,1)∈actualContactGaps (γ ⁻¹' Z)):=by
  have hEndpoints:=actual_AL_contact_times_extra_material hZ hCG γ h0 h1 hOut hNo
  have h0Z:γ 0∈Z:=hZ.symm ▸ Or.inl h0
  have h1Z:γ 1∈Z:=hZ.symm ▸ Or.inl h1
  have hInterior(v:I)(hv:v∈Ioo (0:I) 1)(hg:γ v∉G):γ v∉Z:=by
    rw[hZ]
    exact fun h=>h.elim (hOut v hv) hg
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs hsG hgap
    exact ⟨h0Z,hZ.symm ▸ Or.inr hsG,hs.1,
      fun v hv=>hInterior v ⟨hv.1,hv.2.trans hs.2⟩ (hgap v hv)⟩
  · intro t ht htG hgap
    exact ⟨hZ.symm ▸ Or.inr htG,h1Z,ht.2,
      fun v hv=>hInterior v ⟨ht.1.trans hv.1,hv.2⟩ (hgap v hv)⟩
  · intro s t hs ht hst hsG htG hgap
    exact ⟨hZ.symm ▸ Or.inr hsG,hZ.symm ▸ Or.inr htG,hst,
      fun v hv=>hInterior v ⟨hs.1.trans hv.1,hv.2.trans ht.2⟩ (hgap v hv)⟩
  · intro hG
    exact ⟨h0Z,h1Z,by simp,fun v hv=>hInterior v hv (hG v)⟩

theorem actual_AL_contact_gap_interior {γ:C(I,ℂ)}{C Z Cusp:Set ℂ}
    (hOut:∀v∈Ioo (0:I) 1,γ v∉C)(hNo:∀v:I,γ v∉Cusp)
    {s t:I}(hGap:(s,t)∈actualContactGaps (γ ⁻¹' Z)):
    (literalGap γ (s,t) 0=γ s)∧(literalGap γ (s,t) 1=γ t)∧
    (∀v:I,literalGap γ (s,t) v∉Cusp)∧(∀v∈Ioo (0:I) 1,literalGap γ (s,t) v∉Z)∧
    (s∈Ioo (0:I) 1→literalGap γ (s,t) 0∉C)∧
    (t∈Ioo (0:I) 1→literalGap γ (s,t) 1∉C):=by
  have h0:literalGap γ (s,t) 0=γ s:=by exact (actualContactSubpath γ (s,t)).source
  have h1:literalGap γ (s,t) 1=γ t:=by exact (actualContactSubpath γ (s,t)).target
  refine ⟨h0,h1,fun v=>hNo _,?_,fun hs=>h0.symm ▸ hOut s hs,fun ht=>h1.symm ▸ hOut t ht⟩
  intro v hv
  change γ (Icc.convexComb s t v)∉Z
  have hst:s<t:=hGap.2.2.1
  exact hGap.2.2.2 _ (actual_contact_affine_mem_open hst hv)

end GeneralMultibrot.ActualALContactGapTiming
