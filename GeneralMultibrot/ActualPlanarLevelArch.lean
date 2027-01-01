/- Actual planar finite disjoint Jordan island system. The outer
complement is a genuine additional island. LevelDisk retains the
actual canonical annulus witness of the analytic cutoff. -/
module
public import GeneralMultibrot.ActualAnalyticBoundaryQAReduction
public import GeneralMultibrot.RouteOrderC

@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualHarmonicContourContacts
namespace GeneralMultibrot.ActualPlanarLevelArch
set_option maxHeartbeats 6000000

structure LevelDisk (V:Set ℂ) where
  ambient:Set ℂ
  core:Set ℂ
  ambientOpen:IsOpen ambient
  ambientBounded:Bornology.IsBounded ambient
  coreCompact:IsCompact core
  coreNonempty:core.Nonempty
  C:RingCoordinates ambient core
  M:MarkedRingHeight C
  s:ℝ
  spos:0<s
  slt:s<1
  exactDisk:V=levelInside M s

theorem LevelDisk.jordan {V:Set ℂ} (D:LevelDisk V):TauCeti.IsJordanDomain V:=by
  rw [D.exactDisk]
  exact (actual_level_inside_jordan D.ambientOpen D.ambientBounded D.C D.M D.spos D.slt).1

theorem LevelDisk.closure_eq {V:Set ℂ} (D:LevelDisk V):closure V={z:ℂ|D.M.u z≤D.s}:=by
  exact (congrArg closure D.exactDisk).trans (actual_level_inside_jordan D.ambientOpen D.ambientBounded D.C D.M D.spos D.slt).2.1

theorem LevelDisk.frontier_eq {V:Set ℂ} (D:LevelDisk V):frontier V={z:ℂ|D.M.u z=D.s}:=by
  exact (congrArg frontier D.exactDisk).trans (actual_level_inside_jordan D.ambientOpen D.ambientBounded D.C D.M D.spos D.slt).2.2.1

theorem LevelDisk.contour {V:Set ℂ} (D:LevelDisk V):
    AnalyticContour (levelCurve D.C D.s)∧(levelCurve D.C D.s) '' Icc 0 1=frontier V∧
      MapsTo (levelCurve D.C D.s) univ (frontier V):=by
  obtain ⟨_,_,_,_,_,hLevel,_⟩:=actual_level_curve_geometry D.C D.M D.spos D.slt
  refine ⟨actual_level_is_analytic_contour D.C D.M D.spos D.slt,hLevel.trans D.frontier_eq.symm,?_⟩
  intro t _
  rw [D.frontier_eq]
  have hh:=D.C.chart.af.h_pos
  have hz:((t:ℂ)+((D.s*D.C.h:ℝ):ℂ)*I)∈GeneralMultibrot.CanonicalQuadCore.S D.C.h:=by
    change 0<((t:ℂ)+((D.s*D.C.h:ℝ):ℂ)*I).im∧((t:ℂ)+((D.s*D.C.h:ℝ):ℂ)*I).im<D.C.h
    simpa using And.intro (mul_pos D.spos hh) (show D.s*D.C.h<D.C.h by nlinarith [mul_lt_mul_of_pos_right D.slt hh])
  change D.M.u (D.C.P ((t:ℂ)+((D.s*D.C.h:ℝ):ℂ)*I))=D.s
  rw [D.M.strip _ hz]
  simpa [hh.ne']

theorem jordan_regular_open {V:Set ℂ} (hV:TauCeti.IsJordanDomain V):interior (closure V)=V:=by
  have hJ:=hV.isJordanCurve_frontier
  have he:V=TauCeti.filledHull (frontier V)\frontier V:=hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hV.isOpen hV.isBounded
  have hcl:closure V=TauCeti.filledHull (frontier V):=(congrArg closure he).trans hJ.closure_filledHull_sdiff
  rw [hcl,hJ.interior_filledHull]
  exact he.symm

/-- The actual outer domain, all physical closed island disks, and
one outer complement island `none`. -/
def planarArch {ι:Type} [Finite ι] {V:Set ℂ} {K:ι→Set ℂ}
    (hV:TauCeti.IsJordanDomain V) (hK:∀i,TauCeti.IsJordanDomain (K i))
    (hNest:∀i,closure (K i)⊆V)
    (hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j)))):Arch ℂ (Option ι) where
  isle:=fun i=>match i with | none=>Vᶜ | some j=>closure (K j)
  intr:=fun i=>match i with | none=>(closure V)ᶜ | some j=>K j
  W:=univ
  fin:=inferInstance
  closed:=fun i=>by cases i with | none=>exact hV.isOpen.isClosed_compl | some j=>exact isClosed_closure
  io:=fun i=>by cases i with | none=>exact isClosed_closure.isOpen_compl | some j=>exact (hK j).isOpen
  disj:=by
    intro i j x hi hj
    cases i with
    | none=>
      cases j with
      | none=>rfl
      | some j=>exact False.elim (hi (hNest j hj))
    | some i=>
      cases j with
      | none=>exact False.elim (hj (hNest i hi))
      | some j=>
        by_cases h:i=j
        · exact congrArg some h
        · exact False.elim (disjoint_left.1 (hDis h) hi hj)
  sub:=fun i=>by cases i with | none=>exact compl_subset_compl.mpr subset_closure | some j=>exact subset_closure
  dense:=fun i=>by
    cases i with
    | none=>change Vᶜ⊆closure (closure V)ᶜ;rw [closure_compl,jordan_regular_open hV]
    | some j=>exact subset_rfl

end GeneralMultibrot.ActualPlanarLevelArch
