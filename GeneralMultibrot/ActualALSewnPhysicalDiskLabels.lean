/- Recovery reconstruction of full physical disk labels from the
actual local regular connected components. Only finite deleted point
sets are removed, and their removal does not split an open true
physical component. -/
module
public import GeneralMultibrot.ActualALSewnDiscreteBase
public import GeneralMultibrot.ActualALProperThinComponents
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.PrimitiveActualLocalMonodromy
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnPhysicalDiskLabels
set_option maxHeartbeats 3000000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)

def diskRep (I:Disk D w M):Sheet w:=Classical.choose (dk_surj D w M I)
theorem diskRep_spec (I:Disk D w M):dk D w M (ov D w M I) (diskRep D w M I)=I:=
  Classical.choose_spec (dk_surj D w M I)
def openDisk (I:Disk D w M):Set ℂ:=
  connectedComponentIn (region A.D (M.V (ov D w M I)) R.G)
    ((sheetAt D w M (ov D w M I) (diskRep D w M I)):ℂ)
def closedDisk (I:Disk D w M):Set ℂ:=closure (openDisk D w M I)

theorem actual_mark_in_region(i:ZMod p)(a:Sheet w):
    (sheetAt D w M i a:ℂ)∈region A.D (M.V i) R.G:=by
  refine ⟨(sheetAt D w M i a).property.1,?_⟩
  change R.G (sheetAt D w M i a:ℂ) ∈ M.V i
  have he : R.G (sheetAt D w M i a:ℂ) = ((M.x i:target R):ℂ) :=
    congrArg Subtype.val (actual_sheetAt_proj D w M i a)
  rw [he]
  exact (M.x i).property

theorem actual_regular_preimage_connected (i:ZMod p){V:Set ℂ}(hVo:IsOpen V)(hVc:IsPreconnected V)
    (hV:V⊆region A.D (M.V i) R.G){x y:source R}(hx:x.val∈V)(hy:y.val∈V):
    y∈connectedComponentIn ((proj R)⁻¹'localRegion R (M.V i)) x:=by
  classical
  let W:=V\(A.D∩R.G⁻¹'punctures R)
  have hFin:=D.sourcePunctureFinite
  have hW:IsPreconnected W:=TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E:=ℂ)
    (by simp[Complex.rank_real_complex]) hVo hVc hFin.isClosed hFin.isDiscrete
  have hWsub:W⊆source R:=fun z hz=>⟨(hV hz.1).1,R.maps (hV hz.1).1,fun h=>hz.2 ⟨(hV hz.1).1,h⟩⟩
  let f:W→source R:=fun z=>⟨z.val,hWsub z.property⟩
  have hf:Continuous f:=continuous_subtype_val.subtype_mk _
  have hRange:IsPreconnected (range f):=by
    letI:PreconnectedSpace W:=isPreconnected_iff_preconnectedSpace.1 hW
    exact isPreconnected_range hf
  have hSub:range f⊆(proj R)⁻¹'localRegion R (M.V i):=by
    rintro _ ⟨z,rfl⟩
    exact (hV z.property.1).2
  have hxW:x.val∈W:=⟨hx,fun h=>x.property.2.2 h.2⟩
  have hyW:y.val∈W:=⟨hy,fun h=>y.property.2.2 h.2⟩
  exact hRange.subset_connectedComponentIn ⟨⟨x.val,hxW⟩,rfl⟩ hSub ⟨⟨y.val,hyW⟩,rfl⟩

theorem actual_regular_disk_component_iff(i:ZMod p)(a b:Sheet w):
    sheetAt D w M i b ∈diskSet D w M i a↔
      (sheetAt D w M i b:ℂ)∈connectedComponentIn (region A.D (M.V i) R.G) (sheetAt D w M i a:ℂ):=by
  let V:=region A.D (M.V i) R.G
  let x:=sheetAt D w M i a
  let y:=sheetAt D w M i b
  have hx:x.val∈V:=actual_mark_in_region D w M i a
  have hV:IsOpen V:=actual_region_open A.Dopen (M.openV i) R.diff.continuousOn
  constructor
  · intro h
    have hm:MapsTo (fun z:source R=>z.val) ((proj R)⁻¹'localRegion R (M.V i)) V:=
      fun z hz=>⟨z.property.1,hz⟩
    exact (connectedComponentIn_mono x.val (mapsTo_iff_image_subset.1 hm))
      ((continuous_subtype_val.continuousOn.mapsTo_connectedComponentIn (show x∈(proj R)⁻¹'localRegion R (M.V i) from hx.2)) h)
  · intro h
    exact actual_regular_preimage_connected D w M i hV.connectedComponentIn isPreconnected_connectedComponentIn
      (connectedComponentIn_subset V x.val) (mem_connectedComponentIn hx) h

theorem actual_openDisk_dk(i:ZMod p)(a:Sheet w):
    openDisk D w M (dk D w M i a)=connectedComponentIn (region A.D (M.V i) R.G) (sheetAt D w M i a:ℂ):=by
  let b:=diskRep D w M (dk D w M i a)
  have hOv:ov D w M (dk D w M i a)=i:=over_dk D w M i a
  have he:dk D w M i b=dk D w M i a:=by
    simpa only[hOv,b] using (diskRep_spec D w M (dk D w M i a))
  have hs:diskSet D w M i b=diskSet D w M i a:=congrArg (fun z:Disk D w M=>z.2.val) he
  have hb:sheetAt D w M i b∈diskSet D w M i b:=mem_connectedComponentIn (actual_mark_in_region D w M i b).2
  have h:=(actual_regular_disk_component_iff D w M i a b).1 (hs ▸ hb)
  unfold openDisk
  rw [hOv]
  exact (connectedComponentIn_eq h).symm

theorem actual_openDisk_open (I:Disk D w M):IsOpen (openDisk D w M I):=
  (actual_region_open A.Dopen (M.openV (ov D w M I)) R.diff.continuousOn).connectedComponentIn

theorem actual_openDisk_nonempty (I:Disk D w M):(openDisk D w M I).Nonempty:=
  ⟨_,mem_connectedComponentIn (actual_mark_in_region D w M (ov D w M I) (diskRep D w M I))⟩

end GeneralMultibrot.ActualALSewnPhysicalDiskLabels
