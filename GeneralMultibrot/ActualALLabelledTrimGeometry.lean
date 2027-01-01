/- The exact whole thin sewn complement over the actual
selected outer target trim. The source domain is the actual
connected proper inverse of that outer disk, with all genuine
marked thin inner holes. Its map to the exact physical target
trim is a proper covering, not a symbolic segment projection. -/
module
public import GeneralMultibrot.ActualALProperTrimCover
public import GeneralMultibrot.ActualALProperTrimEscapeArch
public import GeneralMultibrot.ActualPrimitivePhysicalGapPaths
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnPhysicalDiskLabels GeneralMultibrot.ActualALSewnPhysicalDiskFamily
open GeneralMultibrot.ActualALSewnThinEndSystem GeneralMultibrot.ActualALProperThinComponents
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALProperTrimCover GeneralMultibrot.ActualALProperTrimEscapeArch
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.RouteOrder
open GeneralMultibrot.CanonicalQuadCore (S)
namespace GeneralMultibrot.ActualALLabelledTrimGeometry
set_option maxHeartbeats 3300000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)
local notation "Hole"=>Disk D w M
variable (hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))(hJV:∀i,closure (M.V i)⊆B.D)
variable (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)
variable (hVDis:Pairwise (Disjoint on fun i=>closure (M.V i)))
variable {V:Set ℂ}(hVB:V⊆B.D)(hIn:∀i,closure (M.V i)⊆V)
local notation "Uₛ"=>region A.D V R.G
include hd hJ hJV hReg hVDis hIn in
/-- The original finite physical palette labels are retained, not renumbered. -/
theorem actual_labelled_trim_source_end_system {q:ℕ}(hq:2≤q)(E:Fin q≃Hole)
    (hUo:IsOpen Uₛ)(hUs:IsSimplyConnected Uₛ):
    let Kₛ:=fun i:Fin q=>closedDisk D w M (E i)
    ∃C:PhysicalHoles Uₛ Kₛ,∃(P:Option (Fin q)→ℂ→ℂ)(h:Option (Fin q)→ℝ),
      Sys (physicalDomain Uₛ Kₛ) (physicalF Uₛ Kₛ) P h∧
      IsPreconnected (physicalDomain Uₛ Kₛ)∧EndExhaustion (U:=Uₛ) (K:=Kₛ) P h∧
      Turn (P none) (h none) 1∧(∀i,Turn (P (some i)) (h (some i)) (-1))∧
      physicalDomain Uₛ Kₛ=thinSource D w M V:=by
  let Kₛ:=fun i:Fin q=>closedDisk D w M (E i)
  have hGeo(i:Fin q):=actual_disk_physical_geometry D w M hd hJ hJV hReg (E i)
  have hAll(i:Fin q):Kₛ i⊆Uₛ:=by
    intro z hz
    have hm:z∈region A.D (closure (M.V (ov D w M (E i)))) R.G:=
      (actual_whole_closed_inverse D w M hd hJ hJV hReg _).symm ▸
        mem_iUnion.2 ⟨⟨E i,rfl⟩,hz⟩
    exact ⟨hm.1,hIn _ hm.2⟩
  let C:PhysicalHoles Uₛ Kₛ:=⟨hq,hUo,fun i=>(hGeo i).1,hAll,
    fun i j hn=>actual_disjoint_closed_disks D w M hd hJ hJV hReg hVDis (E.injective.ne hn)⟩
  have hUb:Bornology.IsBounded Uₛ:=A.Dbounded.subset inter_subset_left
  obtain ⟨P,h,H,hConn,Ex,hOut,hInner⟩:=actual_physical_end_system C hUb hUs
    (fun i=>(hGeo i).2.1) (fun i=>(hGeo i).2.2.1) (fun i=>(hGeo i).2.2.2.1)
  refine ⟨C,P,h,H,hConn,Ex,hOut,hInner,?_⟩
  have he:(⋃i:Fin q,Kₛ i)=⋃I:Hole,closedDisk D w M I:=by
    ext z;constructor
    · rintro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact mem_iUnion.2 ⟨E i,hi⟩
    · rintro hz;obtain ⟨I,hI⟩:=mem_iUnion.1 hz;exact mem_iUnion.2 ⟨E.symm I,by simpa [Kₛ] using hI⟩
  change Uₛ\(⋃i,Kₛ i)=_
  rw[he];rfl

include D w M in
/-- Exact same analytic arch and all its contours under a bijective
reindexing by the OLD physical palette. -/
theorem actual_labelled_trim_arch {q:ℕ}(E:Fin q≃Hole)
    (Z:Arch ℂ (Option Hole))(hW:Z.W=A.D)
    (hInner:∀I,Z.isle (some I)=closedDisk D w M I∧Z.intr (some I)=openDisk D w M I)
    (hOuter:Z.isle none=Uₛᶜ)(hOuterInt:Z.intr none=(closure Uₛ)ᶜ)
    {n:ℕ}(Γ:Fin n→ℝ→ℂ)(hΓ:∀z∈A.D,(∃I,z∈Z.isle I∧z∉Z.intr I)→∃i,z∈Γ i '' Icc 0 1):
    ∃Z':Arch ℂ (Option (Fin q)),
      Z'.W=A.D∧
      (∀j,Z'.isle j=endBoundary Uₛ (fun i:Fin q=>closedDisk D w M (E i)) j)∧
      (∀i,Z'.intr (some i)=openDisk D w M (E i))∧
      Z'.intr none=(closure Uₛ)ᶜ∧
      ∀z∈A.D,(∃I,z∈Z'.isle I∧z∉Z'.intr I)→∃i,z∈Γ i '' Icc 0 1:=by
  let F:Option (Fin q)≃Option Hole:=Equiv.optionCongr E
  let Z':Arch ℂ (Option (Fin q)):={
    isle:=Z.isle∘F
    intr:=Z.intr∘F
    W:=Z.W
    fin:=inferInstance
    closed:=fun i=>Z.closed (F i)
    io:=fun i=>Z.io (F i)
    disj:=fun i j z hi hj=>F.injective (Z.disj _ _ _ hi hj)
    sub:=fun i=>Z.sub (F i)
    dense:=fun i=>Z.dense (F i)}
  refine ⟨Z',hW,?_,?_,hOuterInt,?_⟩
  · rintro (_|i)
    · exact hOuter
    · exact (hInner (E i)).1
  · exact fun i=>(hInner (E i)).2
  · rintro z hz ⟨i,hi,hNot⟩
    exact hΓ z hz ⟨F i,hi,hNot⟩

end GeneralMultibrot.ActualALLabelledTrimGeometry
