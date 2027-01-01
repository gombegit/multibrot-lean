/- Source-only: newly filled true positive contours have a literal
ambient disk chart, are entirely in the old unsmoothed exterior,
have boundary in the finer exterior, and that boundary maps into
the correct newly filled defining-center broad buffer. The source
labels are the same original compact components; the sole marked
coherence input is the already established old-generation label
identity (ActualPrimitiveAllGenerationLabels). -/
module
public import GeneralMultibrot.ActualPrimitiveAllGenerationLabels
public import GeneralMultibrot.ActualPrimitiveLiteralPositiveContours
public import GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
public import GeneralMultibrot.ActualPrimitivePhysicalConcDetour
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open scoped Classical
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveOldLevelRetention
open GeneralMultibrot.ActualPrimitiveAllGenerationLabels
open GeneralMultibrot.ActualPrimitiveLiteralPositiveContours
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry (newCore newBroad oldCore fineCore)
open GeneralMultibrot.ActualPrimitiveConcBoundaryDetour (filled contour)
open GeneralMultibrot.ActualPrimitivePhysicalConcDetour (Closed Boundary)
namespace GeneralMultibrot.ActualPrimitiveNewPositiveBoundaryTransfer
set_option maxHeartbeats 5000000
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(n m:ℕ)
variable {q:ℕ}(X W:Fin q→Set ℂ)
variable (hNon:∀i,(X i).Nonempty)(hDis:Pairwise (Disjoint on X))
variable (lo:Fin (Q.P n).n→Fin q)(hi:Fin (Q.P (n+m)).n→Fin q)
variable (hLo:∀i,X (lo i)=(Q.P n).E i)(hHi:∀i,X (hi i)=(Q.P (n+m)).E i)
variable (hJ:∀i,TauCeti.IsJordanDomain (W i))
variable (hW:∀i,X i⊆W i)(hWd:Pairwise (Disjoint on fun i=>closure (W i)))
variable (E:Fin (P.P (n+m)).n→ℂ≃ₜℂ)(B:Fin (P.P (n+m)).n→ℝ)
variable (hBuffer:∀i:Fin (Q.P (n+m)).n,MapsTo (M.k (n+m))
  (closure (W (hi i))\(Q.P (n+m)).E i)
  (E ((M.e (n+m)).symm i) ''ball 0 (B ((M.e (n+m)).symm i))))
variable (hGeneration:∀i:Fin (Q.P n).n,
  (M.e (n+m)).symm (olderAt Q n m i)=olderAt P n m ((M.e n).symm i))
abbrev NewLabel:Type:={i:Fin (Q.P (n+m)).n//i∉range (olderAt Q n m)}
local notation "Jtype"=>NewLabel (Q:=Q) n m
include hNon hDis hLo hHi in
theorem label_old_eq(i:Fin (Q.P n).n):hi (olderAt Q n m i)=lo i:=by
  apply actual_top_core_injective X hNon hDis
  rw[hHi,olderAt_eq,hLo]
include hHi in
theorem hi_injective:Injective hi:=by
  intro i j he
  by_contra h
  obtain ⟨x,hx⟩:=(Q.P (n+m)).nonempty i
  have hEq:(Q.P (n+m)).E i=(Q.P (n+m)).E j:=by rw[←hHi i,←hHi j,he]
  exact disjoint_left.1 ((Q.P (n+m)).disj h) hx (hEq ▸ hx)
include hNon hDis hLo hHi in
theorem new_disjoint_old(j:Jtype)(i:Fin (Q.P n).n):hi j.val≠lo i:=by
  intro he
  apply j.property
  exact ⟨i,hi_injective n m X hi hHi ((label_old_eq (Q:=Q) n m X hNon hDis lo hi hLo hHi i).trans he.symm)⟩
include hNon hDis hLo hHi in
theorem new_range_eq:range (fun j:Jtype=>hi j.val)=range hi\range lo:=by
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨mem_range_self _,?_⟩
    rintro ⟨i,h⟩
    exact new_disjoint_old (Q:=Q) n m X hNon hDis lo hi hLo hHi j i h.symm
  · rintro ⟨⟨j,rfl⟩,h⟩
    have hj:j∉range (olderAt Q n m):=by
      rintro ⟨i,rfl⟩
      exact h ⟨i,(label_old_eq (Q:=Q) n m X hNon hDis lo hi hLo hHi i).symm⟩
    exact ⟨⟨j,hj⟩,rfl⟩

include hNon hDis hLo hHi hW hWd hBuffer in
/-- The same retained contour contains exactly the same old
compact component at both generations. Therefore every actual coarse
tail in its collar remains in the finer exterior, and its pointwise
finer inverse lies in the marked center broad buffer. This is the
hTails/hBuf input of the physical fill step, obtained without a choice
of a homotopically equivalent tail. -/
theorem actual_retained_collar_transfer(i:Fin (Q.P n).n){z:ℂ}
    (hz:z∈closure (W (lo i))\(Q.P n).E i):
    z∈lev G L (n+m)∧
    M.k (n+m) z∈broad E B ((M.e (n+m)).symm (olderAt Q n m i)):=by
  have he:hi (olderAt Q n m i)=lo i:=
    label_old_eq (Q:=Q) n m X hNon hDis lo hi hLo hHi i
  have hz':z∈closure (W (hi (olderAt Q n m i)))\(Q.P (n+m)).E (olderAt Q n m i):=by
    rw[he,olderAt_eq]
    exact hz
  refine ⟨?_,image_mono ball_subset_closedBall (hBuffer (olderAt Q n m i) hz')⟩
  intro hc
  rw[(Q.P (n+m)).actual_whole_union] at hc
  obtain ⟨j,hj⟩:=mem_iUnion.1 hc
  by_cases hji:j=olderAt Q n m i
  · subst j;exact hz'.2 hj
  · have hMem:z∈closure (W (hi j)):=subset_closure (hW _ ((hHi j).symm ▸ hj))
    exact disjoint_left.1
      (hWd (fun h=>hji (hi_injective n m X hi hHi h))) hMem hz'.1

structure Transfer where
  A:Jtype→ℂ≃ₜℂ
  disk_eq:∀j,filled (A j)=closure (W (hi j.val))
  boundary_eq:∀j,contour (A j)=frontier (W (hi j.val))
  disj:Pairwise (Disjoint on fun j=>filled (A j))
  closes:Closed A=⋃i∈range hi\range lo,closure (W i)
  oldExterior:Closed A⊆lev G L n
  fineExterior:Boundary A⊆lev G L (n+m)
  mapped:M.k (n+m) ''Boundary A⊆newBroad E B (range (olderAt P n m))

include hNon hDis hLo hHi hWd in
/-- Any literal fine crossing endpoint which touches a newly
filled positive disk belongs to its true boundary. It cannot be inside
the disk interior because all positive closures are disjoint. -/
theorem actual_new_crossing_endpoint
    (T:Transfer M n m W lo hi E B)(j:Fin (Q.P (n+m)).n){z:ℂ}
    (hz:z∈frontier (W (hi j)))(hNew:z∈Closed T.A):z∈Boundary T.A:=by
  obtain ⟨k,hk⟩:=mem_iUnion.1 hNew
  rw[T.disk_eq] at hk
  have hEq:j=k.val:=by
    by_contra hne
    exact disjoint_left.1
      (hWd (fun h=>hne (hi_injective n m X hi hHi h)))
      (frontier_subset_closure hz) hk
  refine mem_iUnion.2 ⟨k,?_⟩
  rw[T.boundary_eq,←hEq]
  exact hz

include hNon hDis hLo hHi hJ hW hWd hBuffer hGeneration in
theorem actual_new_positive_boundary_transfer:Nonempty (Transfer M n m W lo hi E B):=by
  have hChart(j:Jtype):∃A:ℂ≃ₜℂ,filled A=closure (W (hi j.val))∧contour A=frontier (W (hi j.val)):=by
    let V:=W (hi j.val)
    have hV:=hJ (hi j.val)
    obtain ⟨A,hS,hI,hD⟩:=hV.isJordanCurve_frontier.exists_homeomorph_image_sphere
    have hEq:V=TauCeti.filledHull (frontier V)\frontier V:=
      hV.isJordanCurve_frontier.eq_filledHull_sdiff_of_isOpen_of_isBounded hV.isOpen hV.isBounded
    have hCl:closure V=TauCeti.filledHull (frontier V):=(congrArg closure hEq).trans hV.isJordanCurve_frontier.closure_filledHull_sdiff
    exact ⟨A,hD.trans hCl.symm,hS⟩
  choose A hD hS using hChart
  have hDsep:Pairwise (Disjoint on fun j=>filled (A j)):=by
    intro i j hne
    change Disjoint (filled (A i)) (filled (A j))
    rw [hD,hD]
    exact hWd (fun he=>hne (Subtype.ext (hi_injective n m X hi hHi he)))
  have hCl:Closed A=⋃i∈range hi\range lo,closure (W i):=by
    unfold Closed
    rw[iUnion_congr hD,←new_range_eq (Q:=Q) n m X hNon hDis lo hi hLo hHi]
    ext z
    constructor
    · intro hz;obtain ⟨j,hj⟩:=mem_iUnion.1 hz
      exact mem_iUnion.2 ⟨hi j.val,mem_iUnion.2 ⟨mem_range_self j,hj⟩⟩
    · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      obtain ⟨⟨j,rfl⟩,hz⟩:=mem_iUnion.1 hi
      exact mem_iUnion.2 ⟨j,hz⟩
  have hOld:Closed A⊆lev G L n:=by
    intro z hz hCore
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    rw[hD] at hj
    rw[(Q.P n).actual_whole_union] at hCore
    obtain ⟨i,hzi⟩:=mem_iUnion.1 hCore
    have hW0:z∈closure (W (lo i)):=subset_closure (hW _ ((hLo i).symm ▸ hzi))
    exact disjoint_left.1 (hWd (new_disjoint_old (Q:=Q) n m X hNon hDis lo hi hLo hHi j i)) hj hW0
  have hFine:Boundary A⊆lev G L (n+m):=by
    intro z hz hCore
    obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    rw[hS] at hj
    rw[(Q.P (n+m)).actual_whole_union] at hCore
    obtain ⟨i,hi'⟩:=mem_iUnion.1 hCore
    have hiW:z∈W (hi i):=hW _ ((hHi i).symm ▸ hi')
    by_cases he:i=j.val
    · subst i
      rw[frontier, (hJ _).isOpen.interior_eq] at hj
      exact hj.2 hiW
    · exact disjoint_left.1 (hWd (fun hei=>he (hi_injective n m X hi hHi hei)))
        (subset_closure hiW) (frontier_subset_closure hj)
  have hMap:M.k (n+m) ''Boundary A⊆newBroad E B (range (olderAt P n m)):=by
    rintro z ⟨x,hx,rfl⟩
    obtain ⟨j,hj⟩:=mem_iUnion.1 hx
    have hNew: (M.e (n+m)).symm j.val∉range (olderAt P n m):=
      actual_new_generation_mark n m hGeneration j.val j.property
    have hMem:x∈closure (W (hi j.val))\(Q.P (n+m)).E j.val:=by
      rw[hS] at hj
      exact ⟨frontier_subset_closure hj,fun h=> (hFine hx) ((Q.P (n+m)).sub j.val h)⟩
    exact mem_iUnion.2 ⟨⟨_,hNew⟩,image_mono ball_subset_closedBall (hBuffer j.val hMem)⟩
  exact ⟨⟨A,hD,hS,hDsep,hCl,hOld,hFine,hMap⟩⟩
end GeneralMultibrot.ActualPrimitiveNewPositiveBoundaryTransfer
