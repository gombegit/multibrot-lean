/- Recovery reconstruction: exact deletion of every physical thin
closed disk equals deletion of the whole target marked closures. -/
module
public import GeneralMultibrot.ActualALSewnPhysicalDiskFamily
public import GeneralMultibrot.CanonicalActualPhysicalDiagram
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnPhysicalDiskFamily GeneralMultibrot.ActualALSewnPhysicalDiskLabels
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnThinEndSystem
set_option maxHeartbeats 1600000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)

theorem actual_source_thin_complement (hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))
    (hJV:∀i,closure (M.V i)⊆B.D)
    (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0):
    A.D\⋃I:Disk D w M,closedDisk D w M I=A.D∩R.G⁻¹'(B.D\⋃i:ZMod p,closure (M.V i)):=by
  ext z
  constructor
  · rintro ⟨hz,hNo⟩
    refine ⟨hz,R.maps hz,?_⟩
    rintro hG
    obtain ⟨i,hi⟩:=mem_iUnion.1 hG
    have hW:z∈region A.D (closure (M.V i)) R.G:=⟨hz,hi⟩
    rw[actual_whole_closed_inverse D w M hd hJ hJV hReg i] at hW
    obtain ⟨j,hj⟩:=mem_iUnion.1 hW
    exact hNo (mem_iUnion.2 ⟨j.val,hj⟩)
  · rintro ⟨hz,hBg,hNo⟩
    refine ⟨hz,?_⟩
    rintro hK
    obtain ⟨I,hI⟩:=mem_iUnion.1 hK
    have hW:z∈region A.D (closure (M.V (ov D w M I))) R.G:=
      (actual_whole_closed_inverse D w M hd hJ hJV hReg _).symm ▸ mem_iUnion.2 ⟨⟨I,rfl⟩,hI⟩
    exact hNo (mem_iUnion.2 ⟨_,hW.2⟩)

end GeneralMultibrot.ActualALSewnThinEndSystem
