/- Recovery reconstruction: true regular restriction of the marked
sewn proper return. Punctures and their inverse are finite from exact
physical cap preimages, not global injectivity of the sewn projection. -/
module
public import GeneralMultibrot.ActualDLFilledPrunedTreeCover
public import GeneralMultibrot.ActualFilledFineObstacles
public import GeneralMultibrot.PrimitiveMarkedContacts
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualFilledFineCover GeneralMultibrot.ActualFilledFineObstacles
open GeneralMultibrot.ActualDLFilledPrunedTreeCover GeneralMultibrot.PrimitiveMarkedContacts
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.BoundedCoverWidth
namespace GeneralMultibrot.ActualALSewnRegularCover
set_option maxHeartbeats 2600000
set_option Elab.async false
variable {d t e:ℕ}{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable (R:MarkedReturn A B ((criticalIter d c)^[t]) e)

def punctures (_R:MarkedReturn A B ((criticalIter d c)^[t]) e):Set ℂ:=B.H '' (K'∩criticalValueSet d c t)
def target:Set ℂ:=B.D\punctures R
def source:Set ℂ:=A.D∩R.G⁻¹'target R
def proj:source R→target R:=fun z=>⟨R.G z,z.2.2⟩

structure RegularData :Prop where
  punctureFinite:(punctures R).Finite
  punctureCap:punctures R⊆B.C
  sourcePunctureFinite:(A.D∩R.G⁻¹'punctures R).Finite
  sourceOpen:IsOpen (source R)
  targetOpen:IsOpen (target R)
  sourcePath:IsPathConnected (source R)
  targetPath:IsPathConnected (target R)
  proper:IsProperMap (proj R)
  cover:IsCoveringMap (proj R)
  fiberFinite:∀w:target R,((proj R)⁻¹'{w}).Finite
  fiberCard:∀w:target R,Nat.card ((proj R)⁻¹'{w}:Set (source R))=e

theorem actual_regular_sewn_data (hd:2≤d)(hCV:Disjoint Y' (criticalValueSet d c t)):
    RegularData R:=by
  let Z:=punctures R
  let X:=target R
  let U:=source R
  have hCVfin:(criticalValueSet d c t).Finite:=(Set.finite_Icc 1 t).image (criticalOrbit d c)
  have hZ:Z.Finite:=(hCVfin.subset inter_subset_right).image B.H
  have hZC:Z⊆B.C:=(image_mono inter_subset_left).trans B.HC.le
  have hZD:Z⊆B.D:=hZC.trans B.CD
  have hVFin:(A.D∩R.G⁻¹'Z).Finite:=by
    have hEq:=actual_filled_cap_pruned_preimage_eq A B R
      (T:=K'∩criticalValueSet d c t) inter_subset_left
    change (A.D∩R.G⁻¹'(B.H ''(K'∩criticalValueSet d c t))).Finite
    rw[hEq]
    apply Set.Finite.image
    apply Set.Finite.subset
      (s:=((criticalIter d c)^[t])⁻¹'criticalValueSet d c t)
    · rw[show ((criticalIter d c)^[t])⁻¹'criticalValueSet d c t=
          ⋃v∈criticalValueSet d c t,((criticalIter d c)^[t])⁻¹'{v} by
        ext z;constructor
        · intro hz;exact mem_iUnion₂.2 ⟨_,hz,by simp⟩
        · intro hz;obtain ⟨v,hv,he⟩:=mem_iUnion₂.1 hz
          change ((criticalIter d c)^[t]) z∈criticalValueSet d c t
          rw [mem_singleton_iff.1 he]
          exact hv]
      exact hCVfin.biUnion (fun v hv=>actual_iterate_finite_fiber hd c t v)
    · exact fun _ hz=>hz.2.2
  let u:ℂ:=(B.h/2:ℝ)
  have hu:u∈verticalStrip B.h:=by simp [u,verticalStrip,B.U.af.h_pos,half_pos B.U.af.h_pos,half_lt_self B.U.af.h_pos]
  let w₀:=B.J (annularExp u)
  have hw₀:w₀∈B.D\B.C:=B.Jbij.mapsTo (annularExp_maps hu)
  have hwX:w₀∈X:=⟨hw₀.1,fun h=>hw₀.2 (hZC h)⟩
  have hXopen:IsOpen X:=B.Dopen.sdiff hZ.isClosed
  have hXconn:IsPreconnected X:=TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E:=ℂ)
    (by simp [Complex.rank_real_complex]) B.Dopen B.Dsimply.isPathConnected.isConnected.isPreconnected hZ.isClosed hZ.isDiscrete
  have hXPath:IsPathConnected X:=hXopen.isConnected_iff_isPathConnected.1 ⟨⟨w₀,hwX⟩,hXconn⟩
  have hZeq:B.D∩B.Q ⁻¹'criticalValueSet d c t=Z:=exact_fine_obstacle_in_filled_chart B.CD B.HC
    (fun z hz=>B.QH (B.KV hz)) B.exterior hCV
  have hAvoid:∀w∈X,B.Q w∉criticalValueSet d c t:=by
    intro w hw h
    apply hw.2
    change w∈Z
    rw[←hZeq]
    exact ⟨hw.1,h⟩
  obtain ⟨hUo,_,hPr,hCov,hFib⟩:=actual_filled_fine_cover_degree hd c A.Dopen B.Dopen hZ.isClosed
    A.Qdiff B.Qdiff R.diff R.maps R.proper A.Qregular R.rel hAvoid hXPath hwX (R.count w₀ hw₀)
  have hUE:U=A.D\(A.D∩R.G⁻¹' Z):=by
    ext z;constructor
    · intro hz;exact ⟨hz.1,fun h=>hz.2.2 h.2⟩
    · intro hz;exact ⟨hz.1,R.maps hz.1,fun h=>hz.2 ⟨hz.1,h⟩⟩
  let u':ℂ:=(A.h/2:ℝ)
  have hu':u'∈verticalStrip A.h:=by simp [u',verticalStrip,A.U.af.h_pos,half_pos A.U.af.h_pos,half_lt_self A.U.af.h_pos]
  let v₀:=A.J (annularExp u')
  have hv₀:v₀∈A.D\A.C:=A.Jbij.mapsTo (annularExp_maps hu')
  have hvU:v₀∈U:=⟨hv₀.1,(R.ann hv₀).1,fun h=>(R.ann hv₀).2 (hZC h)⟩
  have hUconn:IsPreconnected U:=by
    rw[hUE]
    exact TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E:=ℂ)
      (by simp[Complex.rank_real_complex]) A.Dopen A.Dsimply.isPathConnected.isConnected.isPreconnected hVFin.isClosed hVFin.isDiscrete
  have hUPath:IsPathConnected U:=hUo.isConnected_iff_isPathConnected.1 ⟨⟨v₀,hvU⟩,hUconn⟩
  refine ⟨hZ,hZC,hVFin,hUo,hXopen,hUPath,hXPath,hPr,hCov,?_,?_⟩
  · intro w
    exact ((hFib w.val w.property).1.preimage Subtype.val_injective.injOn).subset (fun z hz=>⟨z.property.1,congrArg Subtype.val (mem_singleton_iff.1 hz)⟩)
  · intro w
    let E:((proj R)⁻¹'{w}:Set (source R))≃{z:ℂ|z∈A.D∧R.G z=w.val}:=
      {toFun:=fun z=>⟨z.val.val,z.val.property.1,congrArg Subtype.val (mem_singleton_iff.1 z.property)⟩
       invFun:=fun z=>⟨⟨z.val,z.property.1,by
          change R.G z.val∈target R
          rw [z.property.2]
          exact w.property⟩,mem_singleton_iff.2 (Subtype.ext z.property.2)⟩
       left_inv:=fun _=>rfl
       right_inv:=fun _=>rfl}
    exact (Nat.card_congr E).trans (hFib w.val w.property).2
end GeneralMultibrot.ActualALSewnRegularCover
