/-
SPDX-License-Identifier: Apache-2.0
The exterior chart's actual canonical finite boundary rays are proper base
lines in the complement of the physical phase disks. Their full lifted
family is the exact actual locally finite collection in the universal plane.
-/
module
public import GeneralMultibrot.PrimitiveLiftedLines
public import GeneralMultibrot.PrimitiveFiniteCutSystem
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Classical
open GeneralMultibrot.PrimitiveHullExterior GeneralMultibrot.PrimitiveFiniteCutSystem
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveLiftedLines
open GeneralMultibrot.PrimitiveLineSimultaneous

namespace GeneralMultibrot.PrimitiveCanonicalLiftedCuts
noncomputable section
set_option maxHeartbeats 5000000

variable {T D : Set ℂ} (X : ActualHullExterior T) (hDT : D⊆T)

def baseCut (a : canonicalAngles X.Ψ D) : ℝ→↥(Dᶜ) := fun t=>
  ⟨X.Ψ (Real.exp t,a.val),fun h=>X.strip.out _ _ (Real.exp_pos t) (hDT h)⟩

/-- The true canonical positive ray is a closed embedded real line in the
open complement of the physical disk set. The two proper ends follow
from its genuine landing on D and actual escape to infinity. -/
theorem baseCut_closedEmbedding (hD : IsClosed D) (a : canonicalAngles X.Ψ D) :
    IsClosedEmbedding (baseCut X hDT a) := by
  let g : ℝ→ℂ := fun t=>X.Ψ (Real.exp t,a.val)
  let L := X.strip.absolute_height_continuous
  have hg : Continuous g := (L.comp (Real.continuous_exp.prodMk continuous_const)).congr fun t=>by
    change X.Ψ (|Real.exp t|,a.val)=X.Ψ (Real.exp t,a.val)
    rw [abs_of_pos (Real.exp_pos t)]
  have hC : Continuous (baseCut X hDT a) := hg.subtype_mk _
  have hI : Injective (baseCut X hDT a) := by
    intro t u h
    have he : g t=g u := congrArg Subtype.val h
    exact Real.exp_injective ((X.fibers a.val a.val _ _ (Real.exp_pos t) (Real.exp_pos u)).1 he).1
  have hFoot : X.Ψ (0,a.val)∈D := (X.strip.boundaryAngles_closed hD).frontier_subset a.property.1
  have hLower : Tendsto g atBot (𝓝 (X.Ψ (0,a.val))) := by
    have hProd : Tendsto (fun t : ℝ=>(Real.exp t,a.val)) atBot (𝓝 (0,a.val)) := by
      rw [nhds_prod_eq]
      exact Real.tendsto_exp_atBot.prodMk tendsto_const_nhds
    have hT := (L.tendsto (0,a.val)).comp hProd
    simpa only [abs_zero] using hT.congr (fun t=>by change X.Ψ (|Real.exp t|,a.val)=g t;rw [abs_of_pos (Real.exp_pos t)])
  have hPr : IsProperMap (baseCut X hDT a) := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hC,?_⟩
    intro K hK
    let K' := Subtype.val '' K
    have hK' : IsCompact K' := hK.image continuous_subtype_val
    have hNot : X.Ψ (0,a.val)∉K' := by
      rintro ⟨z,hz,he⟩
      exact z.property (he.symm ▸ hFoot)
    have hL := hLower.eventually (hK'.isClosed.isOpen_compl.mem_nhds hNot)
    obtain ⟨lo,hlo⟩ := eventually_atBot.1 hL
    obtain ⟨R,hR⟩ := hK'.exists_bound_of_continuousOn (f:=id) continuousOn_id
    obtain ⟨B,hB⟩ := X.strip.top R
    obtain ⟨hi,hhi⟩ := eventually_atTop.1 (Real.tendsto_exp_atTop.eventually_gt_atTop B)
    refine (isCompact_Icc (a:=lo) (b:=hi)).of_isClosed_subset (hK.isClosed.preimage hC) ?_
    intro t ht
    have ht' : g t∈K' := ⟨baseCut X hDT a t,ht,rfl⟩
    refine ⟨?_,?_⟩
    · by_contra! hh
      exact hlo t hh.le ht'
    · by_contra! hh
      exact (not_lt_of_ge (hR _ ht')) (hB _ _ (hhi t hh.le))
  exact .of_continuous_injective_isClosedMap hC hI hPr.isClosedMap

theorem baseCut_range (a : canonicalAngles X.Ψ D) :
    range (baseCut X hDT a)=Subtype.val ⁻¹' positiveRay X.Ψ a.val := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨Real.exp t,Real.exp_pos t,rfl⟩
  · rintro ⟨t,ht,he⟩
    exact ⟨Real.log t,Subtype.ext (by change X.Ψ (Real.exp (Real.log t),a.val)=z.val;rw [Real.exp_log ht];exact he)⟩

/-- Exact physical line family over all genuinely canonical exterior rays. -/
theorem actual_canonical_lifted_cuts (hD : IsClosed D) (hFin : (canonicalAngles X.Ψ D).Finite)
    (P : ℂ→↥(Dᶜ)) (hP : IsCoveringMap P) :
    ∃ e : LiftIndex P (baseCut X hDT)→(ℂ≃ₜℂ),
      (∀ (a : LiftIndex P (baseCut X hDT)) (t : ℝ),P (e a (t:ℂ))=baseCut X hDT a.1 t) ∧
      (∀ a,e a 0=a.2.val) ∧
      (∀ a b,a≠b→Disjoint (line e a) (line e b)) ∧ LocallyFinite (line e) ∧
      (⋃ a,line e a)=(fun z=>(P z:ℂ)) ⁻¹' (⋃ θ : canonicalAngles X.Ψ D,positiveRay X.Ψ θ.val) := by
  letI : Finite (canonicalAngles X.Ψ D) := hFin.to_subtype
  have hDisj (a b : canonicalAngles X.Ψ D) (h : a≠b) : Disjoint (range (baseCut X hDT a)) (range (baseCut X hDT b)) := by
    rw [baseCut_range,baseCut_range]
    exact (canonical_angle_cut_disjoint X a.property b.property (fun he=>h (Subtype.ext he))).preimage _
  obtain ⟨e,hLift,h0,hLDisj,hLF,hU⟩ := actual_lifted_line_system P (baseCut X hDT) hP
    (baseCut_closedEmbedding X hDT hD) hDisj
  refine ⟨e,hLift,h0,hLDisj,hLF,?_⟩
  rw [hU]
  ext z
  simp [baseCut_range,mem_iUnion]

end
end GeneralMultibrot.PrimitiveCanonicalLiftedCuts
