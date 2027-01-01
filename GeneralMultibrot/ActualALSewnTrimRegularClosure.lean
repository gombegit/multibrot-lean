/- True regularity throughout the closure of the small physical
sewn complement. All branch-value punctures lie strictly inside
the chosen physical thin disks; the actual outer trim keeps the
closure of the complete inverse inside the sewn chart. -/
module
public import GeneralMultibrot.ActualALProperTrimCover
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnPhysicalDiskLabels GeneralMultibrot.ActualALSewnPhysicalDiskFamily
open GeneralMultibrot.ActualALProperTrimCover GeneralMultibrot.ActualALProperThinComponents
namespace GeneralMultibrot.ActualALSewnTrimRegularClosure
set_option maxHeartbeats 2800000
variable {d t e p τ:ℕ}[NeZero p]{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)
variable (M:LocalMarks (p:=p) (τ:=τ) D w)
variable (hd:2≤d)(hJ:∀i,TauCeti.IsJordanDomain (M.V i))(hJV:∀i,closure (M.V i)⊆B.D)
variable (hReg:∀i,∀z∈A.D,R.G z∈frontier (M.V i)→deriv R.G z≠0)
variable {V:Set ℂ}(hCl:closure (region A.D V R.G)⊆A.D)
variable (hPunct:punctures R⊆⋃i:ZMod p,M.V i)

include hd hJ hJV hReg hCl hPunct in
theorem actual_thin_regular_closure:
    closure (thinSource D w M V)⊆source R:=by
  intro z hz
  have hzD:z∈A.D:=hCl (closure_mono sdiff_subset hz)
  refine ⟨hzD,R.maps hzD,?_⟩
  intro hP
  obtain ⟨i,hi⟩:=mem_iUnion.1 (hPunct hP)
  let O:=A.D∩R.G⁻¹'(M.V i)
  have hOo:IsOpen O:=R.diff.continuousOn.isOpen_inter_preimage A.Dopen (M.openV i)
  have hzO:z∈O:=⟨hzD,hi⟩
  have hNo:thinSource D w M V⊆Oᶜ:=by
    intro x hx hX
    have he:=actual_trim_source_exact D w M hd hJ hJV hReg (V:=V)
    have hh: x∈A.D∩R.G⁻¹'(thinTarget D w M V):=he ▸ hx
    exact hh.2.2 (mem_iUnion.2 ⟨i,subset_closure hX.2⟩)
  exact (closure_minimal hNo hOo.isClosed_compl hz) hzO

end GeneralMultibrot.ActualALSewnTrimRegularClosure
