/-
Private general-degree Multibrot S1. For any true polynomial
iterate, a GIVEN continuous inverse path on open times has
actual continuously landed endpoints even if those endpoints
are critical preimages. Properness and finite actual fibers
suffice; no choice of a new inverse branch or LC is required.
-/
module
public import GeneralMultibrot.CanonicalActualInversePhysicalCompletion
public import GeneralMultibrot.PrimitiveActualMarkedTower
public import GeneralMultibrot.PullbackTailPersistence

@[expose] public section
open Set Filter Topology Metric Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CenterPrimitiveSphereLift (ext_lift loc_seg cl_seg)
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PullbackTailPersistence
noncomputable section
namespace GeneralMultibrot.CanonicalActualIteratePhysicalCompletion
set_option maxHeartbeats 1400000

/-- Physical completion of the original literal full iterate lift. -/
theorem actual_complete_given_iterated_inverse_gap {d:ℕ}(hd:2≤d)(c:ℂ)(n:ℕ)
    {p q:ℂ}(γ:Path p q){ζ:ℝ→ℂ}(hζ:ContinuousOn ζ (Ioo 0 1))
    (hLift:∀t∈Ioo (0:ℝ) 1,(criticalIter d c)^[n] (ζ t)=γ.extend t):
    ∃x y:ℂ,∃η:Path x y,(criticalIter d c)^[n] x=p∧(criticalIter d c)^[n] y=q∧
      (∀t∈Ioo (0:I) 1,η t=ζ t)∧∀t:I,(criticalIter d c)^[n] (η t)=γ t:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  have Fp:IsProperMap F:=Marked.iterate_proper (c:=c) hd n
  have hFin(w:ℂ):(F⁻¹'{w}).Finite:=by
    change {z:ℂ|F z=w}.Finite
    exact finite_actual_iterate_fiber hd c w n
  obtain ⟨L,hL,hL₀,hL₁⟩:=ext_lift Fp.continuous Fp.isClosedMap hFin
    (Ioo_subset_Icc_self:Set.Ioo (0:ℝ) 1⊆Set.Icc 0 1) cl_seg loc_seg γ.continuous_extend.continuousOn hζ hLift
  let η:Path (L 0) (L 1):=⟨⟨fun t=>L t,hL.comp_continuous continuous_subtype_val (fun t=>t.2)⟩,rfl,rfl⟩
  refine ⟨L 0,L 1,η,?_,?_,fun t ht=>hL₀ t ht,fun t=>?_⟩
  · simpa using hL₁ 0 (show (0:ℝ)∈Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
  · simpa using hL₁ 1 (show (1:ℝ)∈Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  · have he:=hL₁ t t.2
    rw [Path.extend_apply _ t.2] at he
    exact he

end GeneralMultibrot.CanonicalActualIteratePhysicalCompletion
