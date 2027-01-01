/-
A continuous completed family on a compact parameter space and the
closed unit interval is jointly proper on the literal open gap, if
each endpoint is outside the target and every open point inside.
Mathlib-only compact-preimage proof; target need not be closed.
-/
module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
@[expose] public section
noncomputable section
open Set Function Topology
open scoped unitInterval
namespace GeneralMultibrot.ActualCompactCompletedGapProper
set_option maxHeartbeats 400000
set_option Elab.async false
local notation "J" => {t : ℝ // t ∈ Ioo (0 : ℝ) 1}

def gapIncl:J→unitInterval:=Set.inclusion Ioo_subset_Icc_self

theorem gapIncl_embedding:IsEmbedding gapIncl:=
  IsEmbedding.inclusion Ioo_subset_Icc_self

/-- Arbitrary compact label parameter space is allowed. The actual
open target D is the genuine forbidden-set complement, not a
truncated middle chart. No extension/landing assumption is needed
beyond the supplied continuous completed family. -/
theorem actual_compact_completed_gap_proper
    {A:Type*}[TopologicalSpace A][CompactSpace A]
    (F:A×unitInterval→ℂ)(hF:Continuous F)(D:Set ℂ)
    (h0:∀a,F (a,0)∉D)(h1:∀a,F (a,1)∉D)
    (hOpen:∀a,∀u:J,F (a,gapIncl u)∈D):
    ∃G:A×J→↥D,IsProperMap G∧
      ∀a u,(G (a,u):ℂ)=F (a,gapIncl u):=by
  let E:A×J→A×unitInterval:=Prod.map id gapIncl
  have hE:IsEmbedding E:=IsEmbedding.id.prodMap gapIncl_embedding
  let G:A×J→↥D:=fun p=>⟨F (E p),hOpen p.1 p.2⟩
  have hGc:Continuous G:=(hF.comp hE.continuous).subtype_mk _
  refine ⟨G,isProperMap_iff_isCompact_preimage.2 ⟨hGc,?_⟩,fun _ _=>rfl⟩
  intro K hK
  let L:Set ℂ:=Subtype.val ''K
  have hL:IsClosed L:=(hK.image continuous_subtype_val).isClosed
  have hFL:IsCompact (F ⁻¹'L):=(hL.preimage hF).isCompact
  apply hE.isCompact_iff.2
  have hEq:E ''(G ⁻¹'K)=F ⁻¹'L:=by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨G q,hq,rfl⟩
    · intro hp
      obtain ⟨w,hw,he⟩:=hp
      have hpD:F p∈D:=he ▸ w.property
      have hu₀:p.2≠0:=by
        intro h
        exact h0 p.1 (by rw [← h]; exact hpD)
      have hu₁:p.2≠1:=by
        intro h
        exact h1 p.1 (by rw [← h]; exact hpD)
      let u:J:=⟨p.2.val,
        lt_of_le_of_ne p.2.property.1 (fun h=>hu₀ (Subtype.ext h.symm)),
        lt_of_le_of_ne p.2.property.2 (fun h=>hu₁ (Subtype.ext h))⟩
      have hEp:E (p.1,u)=p:=by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          rfl
      have hg:G (p.1,u)=w:=by
        apply Subtype.ext
        change F (E (p.1,u))=w.val
        rw [hEp]
        exact he.symm
      exact ⟨(p.1,u),by change G (p.1,u)∈K;rw [hg];exact hw,hEp⟩
  rw [hEq]
  exact hFL

end GeneralMultibrot.ActualCompactCompletedGapProper
