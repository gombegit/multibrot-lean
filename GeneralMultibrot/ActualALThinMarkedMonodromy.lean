/- Recovery reconstruction: the orbit estimate is derived from one
actual compact inverse island for each genuine local regular component.
No total-degree bound and no global injectivity of physical projection. -/
module
public import GeneralMultibrot.ActualALSewnSimultaneousMarks
@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnSimultaneousMarks GeneralMultibrot.ActualMonodromyQA
open GeneralMultibrot.PrimitiveActualLocalMonodromy
namespace GeneralMultibrot.ActualALThinMarkedMonodromy
set_option maxHeartbeats 2600000
variable {d t e τ:ℕ}{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}
variable (D:RegularData R)(w:target R)

theorem actual_thin_marked_monodromy_lt {Q V W:Set ℂ}(C:IslandData (τ:=τ) D Q)
    (hVo:IsOpen V)(hVW:V⊆W)
    (hBuf:∀S:Set ℂ,IsPreconnected S→S.Nonempty→S⊆A.D∩R.G⁻¹'W→
      ∃j,S∩R.G⁻¹'Q⊆C.C j)
    (x:localRegion R V)(γ:Path.Homotopic.Quotient w (x:target R))
    (hx:(x:target R).val∈Q)(a:Sheet w):
    (MulAction.orbit (commonLocal D.cover x γ) a).ncard≤d^τ:=by
  letI:LocallyPathConnectedSpace (source R):=D.sourceOpen.locallyPathConnectedSpace
  let L:=localRegion R V
  let tr:=fiberTransport D.cover γ.symm
  let S:=commonDisk D.cover x γ a
  have hS:IsPreconnected S:=isPreconnected_connectedComponentIn
  have ha:((tr.symm a):source R)∈S:=mem_connectedComponentIn (by
    change proj R ((tr.symm a):source R)∈L
    rw[(tr.symm a).property]
    exact x.property)
  let I:source R→ℂ:=Subtype.val
  let U:=I '' S
  have hUc:IsPreconnected U:=hS.image I continuous_subtypeVal.continuousOn
  have hUn:U.Nonempty:=⟨_,mem_image_of_mem I ha⟩
  have hUS:U⊆A.D∩R.G⁻¹'W:=by
    rintro _ ⟨z,hz,rfl⟩
    have hR:z∈(proj R)⁻¹'L:=connectedComponentIn_subset _ _ hz
    exact ⟨z.property.1,hVW hR⟩
  obtain ⟨j,hJ⟩:=hBuf U hUc hUn hUS
  let f:Sheet w→ℂ:=fun b=>((tr.symm b:((proj R)⁻¹'{(x:target R)})):source R).val
  have hf:Injective f:=Subtype.val_injective.comp (Subtype.val_injective.comp tr.symm.injective)
  let Z:={z:ℂ|z∈C.C j∧R.G z=(x:target R).val}
  have hSub:f '' (MulAction.orbit (commonLocal D.cover x γ) a)⊆Z:=by
    rintro _ ⟨b,hb,rfl⟩
    have hbS:((tr.symm b):source R)∈S:=
      (commonLocal_orbit_iff_component D.cover (hVo.preimage continuous_subtypeVal) x γ a b).1 hb
    have hbF:R.G (f b)=(x:target R).val:=congrArg Subtype.val (tr.symm b).property
    exact ⟨hJ ⟨mem_image_of_mem I hbS,by rw [mem_preimage,hbF]; exact hx⟩,hbF⟩
  rw[←Set.ncard_image_of_injective _ hf]
  exact (Set.ncard_le_ncard hSub (C.fin _ ⟨hx,(x:target R).property.2⟩ j)).trans
    (C.degree _ ⟨hx,(x:target R).property.2⟩ j)

end GeneralMultibrot.ActualALThinMarkedMonodromy
