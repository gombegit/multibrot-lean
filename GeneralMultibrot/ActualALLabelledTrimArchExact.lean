/- The exact whole thin sewn complement over the actual
selected outer target trim. The source domain is the actual
connected proper inverse of that outer disk, with all genuine
marked thin inner holes. Its map to the exact physical target
trim is a proper covering, not a symbolic segment projection. -/
module
public import GeneralMultibrot.ActualALProperTrimCover
public import GeneralMultibrot.ActualALLabelledTrimGeometry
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
namespace GeneralMultibrot.ActualALLabelledTrimArchExact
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
include D w M in
/-- Exact same analytic arch and all its contours under a bijective
reindexing by the OLD physical palette. -/
theorem actual_labelled_trim_arch_exact {q:ℕ}(E:Fin q≃Hole)
    (Z:Arch ℂ (Option Hole))(hW:Z.W=A.D)
    (hInner:∀I,Z.isle (some I)=closedDisk D w M I∧Z.intr (some I)=openDisk D w M I)
    (hOuter:Z.isle none=Uₛᶜ)(hOuterInt:Z.intr none=(closure Uₛ)ᶜ)
    {n:ℕ}(Γ:Fin n→ℝ→ℂ)(hΓ:∀z∈A.D,(∃I,z∈Z.isle I∧z∉Z.intr I)→∃i,z∈Γ i '' Icc 0 1)
    (hRev:∀j x,Γ j x∈A.D∧∃I,Γ j x∈Z.isle I∧Γ j x∉Z.intr I):
    ∃Z':Arch ℂ (Option (Fin q)),
      Z'.W=A.D∧
      (∀j,Z'.isle j=endBoundary Uₛ (fun i:Fin q=>closedDisk D w M (E i)) j)∧
      (∀i,Z'.intr (some i)=openDisk D w M (E i))∧
      Z'.intr none=(closure Uₛ)ᶜ∧
      (∀z∈A.D,(∃I,z∈Z'.isle I∧z∉Z'.intr I)→∃i,z∈Γ i '' Icc 0 1)∧
      ∀j x,Γ j x∈A.D∧∃I,Γ j x∈Z'.isle I∧Γ j x∉Z'.intr I:=by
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
  refine ⟨Z',hW,?_,?_,hOuterInt,?_,?_⟩
  · rintro (_|i)
    · exact hOuter
    · exact (hInner (E i)).1
  · exact fun i=>(hInner (E i)).2
  · rintro z hz ⟨i,hi,hNot⟩
    exact hΓ z hz ⟨F i,hi,hNot⟩

  · intro j x
    obtain ⟨hz,I,hI,hNot⟩:=hRev j x
    refine ⟨hz,F.symm I,?_,?_⟩
    · change Γ j x∈Z.isle (F (F.symm I))
      simpa using hI
    · change Γ j x∉Z.intr (F (F.symm I))
      simpa using hNot

end GeneralMultibrot.ActualALLabelledTrimArchExact
