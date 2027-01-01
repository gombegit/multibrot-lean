/- Recovery reconstruction: actual factor sends the full enlarged
upper island into its true original regular component, and its fine
closed/open pieces to the exact physical lower disk. -/
module
public import GeneralMultibrot.ActualALSewnUpperFrameLabels
public import GeneralMultibrot.ActualALSewnThinFiberBound
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnEnlargedIslandRank GeneralMultibrot.ActualALSewnUpperCollarGeometry
open GeneralMultibrot.ActualALSewnUpperArch GeneralMultibrot.ActualALSewnUpperFrameLabels
open GeneralMultibrot.ActualALSewnPhysicalDiskLabels GeneralMultibrot.ActualALSewnThinFiberBound
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualMonodromyQA GeneralMultibrot.ActualPrimitiveNestedIslandCover
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnUpperFrameDownGeometry
set_option maxHeartbeats 2300000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}{D:RegularData R}{w:target R}
variable {M:LocalMarks (p:=p) (τ:=τ) D w}
variable (Q:UpperCollars D w M)
variable [LocallyPathConnectedSpace (target R)]
variable {n:ℕ}(u:Fin (n+1)≃Sheet w)
local notation "Mon"=>monodromyGroup D.cover w
local notation "π"=>GeneralMultibrot.PrimitiveActualGaloisFactor.projection u

theorem actual_factor_large_isl (i:ZMod p)(g:Mon){z:Regular u}
    (hz:z∈(isl Q u i g).2.val):
    factor u z∈connectedComponentIn ((proj R)⁻¹'Q.large i) (sheetAt D w M i (g.val (u 0))):=by
  let x:=marked Q u i g
  have hx:x∈islandRegion Q π i:=marked_large Q u i g
  have hm:MapsTo (factor u) (islandRegion Q π i) ((proj R)⁻¹'Q.large i):=by
    intro y hy
    change proj R (factor u y)∈Q.large i
    exact hy
  have h:factor u z∈connectedComponentIn ((proj R)⁻¹'Q.large i) (factor u x):=
    (connectedComponentIn_mono (factor u x) (mapsTo_iff_image_subset.1 hm))
      ((factor_cont u).continuousOn.mapsTo_connectedComponentIn hx hz)
  dsimp only [x] at h
  rwa[actual_factor_marked_sheet Q u i g] at h

theorem actual_down_regular_membership (J:Isl Q π):
    ∃a:Sheet w,down Q u J=dk D w M J.1 a∧
      ∀z∈J.2.val,factor u z∈connectedComponentIn ((proj R)⁻¹'Q.large J.1) (sheetAt D w M J.1 a):=by
  obtain ⟨g,hg⟩:=isl_surj_at Q u J
  refine ⟨g.val (u 0),?_,?_⟩
  · rw[←hg,down_isl];rfl
  · intro z hz
    exact actual_factor_large_isl Q u J.1 g (hg.symm ▸ hz)

theorem actual_down_fineOpen (J:Isl Q π){z:Regular u}(hz:z∈fineOpen Q π J):
    (factor u z).val∈openDisk D w M (down Q u J):=by
  obtain ⟨a,ha,hBig⟩:=actual_down_regular_membership Q u J
  rw[ha]
  have hS:proj R (factor u z)∈small D w M J.1:=hz.2
  have haS:proj R (sheetAt D w M J.1 a)∈small D w M J.1:=by
    rw[actual_sheetAt_proj];exact (M.x _).property
  obtain ⟨T,h0,hInto,h1,hPres⟩:=Q.clamp J.1
  have hReg:=actual_nested_component_reflect D.cover (Q.smallSub J.1) (Q.largeOpen J.1) T h0 h1 hPres
    haS hS (hBig z hz.1)
  exact (actual_regular_disk_member D w M J.1 a (factor u z)).1 hReg

theorem actual_down_fineClosed (J:Isl Q π){z:Regular u}(hz:z∈fineClosed Q π J):
    (factor u z).val∈closedDisk D w M (down Q u J):=by
  have hMap:MapsTo (fun z:Regular u=>(factor u z).val) (fineOpen Q π J) (openDisk D w M (down Q u J)):=
    fun z hz=>actual_down_fineOpen Q u J hz
  exact (hMap.closure (continuous_subtypeVal.comp (factor_cont u)))
    (fine_closed_dense Q π (projection_cover D.cover u) J hz)

end GeneralMultibrot.ActualALSewnUpperFrameDownGeometry
