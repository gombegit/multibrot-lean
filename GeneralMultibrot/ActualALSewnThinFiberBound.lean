/- Recovery reconstruction: exact physical regular sheet budget on
a selected complete thin disk, from actual local monodromy and genuine
cover path transport (not the absolute return degree). -/
module
public import GeneralMultibrot.ActualALSewnPhysicalDiskFamily
public import GeneralMultibrot.ActualALSewnEnlargedIslandRank
public import GeneralMultibrot.ActualALSewnLocalMonodromy
public import GeneralMultibrot.ActualALLocalPeripheralDegree
public import GeneralMultibrot.PrimitiveCoverIslandRank
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnPhysicalDiskLabels GeneralMultibrot.ActualALSewnPhysicalDiskFamily GeneralMultibrot.ActualALProperThinComponents
open GeneralMultibrot.ActualALSewnEnlargedIslandRank GeneralMultibrot.PrimitiveActualLocalMonodromy
open GeneralMultibrot.ActualMonodromyQA GeneralMultibrot.PolynomialCovering GeneralMultibrot.RouteOrder
namespace GeneralMultibrot.ActualALSewnThinFiberBound
set_option maxHeartbeats 2600000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)

theorem actual_degree_at_mark (i:ZMod p)(a:Sheet w):
    deg D w M (dk D w M i a)=(MulAction.orbit (commonLocal D.cover (M.x i) (M.γ i)) a).ncard:=by
  let b:=diskRep D w M (dk D w M i a)
  have he:dk D w M i b=dk D w M i a:=diskRep_spec D w M (dk D w M i a)
  have hb:a∈MulAction.orbit (commonLocal D.cover (M.x i) (M.γ i)) b:=(dk_eq D w M i b a).1 he
  have heq:MulAction.orbit (commonLocal D.cover (M.x i) (M.γ i)) a=
      MulAction.orbit (commonLocal D.cover (M.x i) (M.γ i)) b:=MulAction.orbit_eq_iff.mpr hb
  change (MulAction.orbit (commonLocal D.cover (M.x i) (M.γ i)) b).ncard=_
  rw[heq]

theorem actual_regular_disk_member(i:ZMod p)(a:Sheet w)(z:source R):
    z∈diskSet D w M i a↔z.val∈openDisk D w M (dk D w M i a):=by
  let x:=sheetAt D w M i a
  let V:=region A.D (M.V i) R.G
  have hx:x.val∈V:=actual_mark_in_region D w M i a
  have hV:IsOpen V:=GeneralMultibrot.ActualALProperThinComponents.actual_region_open A.Dopen (M.openV i) R.diff.continuousOn
  rw[actual_openDisk_dk D w M]
  constructor
  · intro hz
    have hm:MapsTo (fun z:source R=>z.val) ((proj R)⁻¹'localRegion R (M.V i)) V:=
      fun z hz=>⟨z.property.1,hz⟩
    exact (connectedComponentIn_mono x.val (mapsTo_iff_image_subset.1 hm))
      ((continuous_subtype_val.continuousOn.mapsTo_connectedComponentIn (show x∈(proj R)⁻¹'localRegion R (M.V i) from hx.2)) hz)
  · intro hz
    exact actual_regular_preimage_connected D w M i (V:=connectedComponentIn V x.val)
      hV.connectedComponentIn isPreconnected_connectedComponentIn (connectedComponentIn_subset V x.val)
      (mem_connectedComponentIn hx) hz

theorem actual_marked_component_fiber_budget (i:ZMod p)(a:Sheet w):
    (diskSet D w M i a∩(proj R)⁻¹'{(M.x i:target R)}).encard≤deg D w M (dk D w M i a):=by
  let L:=diskSet D w M i a
  let H:=commonLocal D.cover (M.x i) (M.γ i)
  let tr:=fiberTransport D.cover (M.γ i).symm
  let O:=MulAction.orbit H a
  let Z:=L∩(proj R)⁻¹'{(M.x i:target R)}
  letI:LocallyPathConnectedSpace (source R):=D.sourceOpen.locallyPathConnectedSpace
  let f:Z→O:=fun z=>⟨tr ⟨z.val,z.property.2⟩,
    (commonLocal_orbit_iff_component D.cover (actual_localRegion_open D w M i) (M.x i) (M.γ i) a _).2
      (by dsimp only [tr];rw [Equiv.symm_apply_apply];exact z.property.1)⟩
  have hf:Injective f:=by
    intro x y he
    apply Subtype.ext
    have hx := tr.injective (congrArg Subtype.val he)
    have hxy := congrArg Subtype.val hx
    exact hxy
  have hLe:Z.encard≤O.encard:=ENat.card_le_card_of_injective hf
  letI:Finite (Sheet w):=(D.fiberFinite w).to_subtype
  have hFin:O.Finite:=Set.toFinite O
  have hEq:O.ncard=deg D w M (dk D w M i a):=(actual_degree_at_mark D w M i a).symm
  rw[←hEq]
  exact hLe.trans_eq hFin.cast_ncard_eq.symm

theorem actual_thin_disk_fiber_budget (i:ZMod p)(a:Sheet w)
    (hRank:Gen τ (small D w M i)) (_hd:2≤d)
    (_hJ:∀i,TauCeti.IsJordanDomain (M.V i))(_hJV:∀i,closure (M.V i)⊆B.D)
    (_hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)
    {X:Set ℂ}(hX:X⊆source R)(y:target R):
    {z:ℂ|z∈X∩openDisk D w M (dk D w M i a)∧R.G z=y.val}.encard≤deg D w M (dk D w M i a):=by
  letI:PathConnectedSpace (small D w M i):=hRank.1
  have hBase:=actual_marked_component_fiber_budget D w M i a
  have hBound:=GeneralMultibrot.PrimitiveCoverIslandRank.component_fiber_bound D.cover
    (large:=small D w M i) (M.x i).property hBase y
  let Z:={z:ℂ|z∈X∩openDisk D w M (dk D w M i a)∧R.G z=y.val}
  let U:=diskSet D w M i a∩(proj R)⁻¹'{y}
  let f:Z→U:=fun z=>⟨⟨z.val,hX z.property.1.1⟩,
    (actual_regular_disk_member D w M i a _).2 z.property.1.2,Subtype.ext z.property.2⟩
  have hf:Injective f:=fun x y he=>Subtype.ext (congrArg (fun u:U=>u.val.val) he)
  exact (ENat.card_le_card_of_injective hf).trans hBound

end GeneralMultibrot.ActualALSewnThinFiberBound
