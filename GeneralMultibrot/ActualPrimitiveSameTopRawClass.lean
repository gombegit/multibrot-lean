/- Source-only exact same top raw class transfer. A literal set
identification of the physical full top domain with the fixed
trim's thin domain carries the actual proper homotopy of distinct
certified raw gap paths; the two already chosen compact completions
are then compared. No selecting a same-class representative. -/
module
public import GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
public import GeneralMultibrot.ActualPrimitiveSameRawCompact
public import GeneralMultibrot.ActualPrimitiveDetouredTowerClass
@[expose] public section
noncomputable section
open Set Metric Function Topology
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveRegisteredMetric
open GeneralMultibrot.ActualPrimitiveRetainedCrossingFamily
open GeneralMultibrot.ActualPrimitiveAllCrossingsFamily
open GeneralMultibrot.ActualPrimitiveAnyRawCell
open GeneralMultibrot.ActualPrimitiveLiteralTrimMetric
open GeneralMultibrot.ActualPrimitiveRegisterRawProject
open GeneralMultibrot.ActualPrimitiveSameRawCompact
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk)
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveSameTopRawClass
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)(V Utop:Set ℂ)(κ:ℝ)(t:ℕ)
variable (C:LevelGeometry (P:=P) (Q:=Q) V κ t)
variable (D:MetricLevel M V κ t C)
variable (a b:C(I₀,ℂ))(g g':ℝ→ℂ)
variable (q:AnyRawCell M V κ t C D a g Utop)(q':AnyRawCell M V κ t C D b g' Utop)
variable (hi:q.i=q'.i)(hj:q.j=q'.j)
variable {X:Set ℂ}(hX:X=D.X)(u v:J→X)
variable (hU:∀z:J,(u z:ℂ)=q.raw.raw (clos z))
variable (hV:∀z:J,(v z:ℂ)=q'.raw.raw (clos z))
variable (hP:PHom u v)
include hi hj hX hU hV hP in
theorem actual_same_top_raw_center_class:
    Hom (⋃i,disk C.E i) a b:=by
  have hU':(Homeomorph.setCongr hX)∘u=q.raw.path:=by
    funext z;apply Subtype.ext
    exact (hU z).trans (q.raw.exactPath z).symm
  have hV':(Homeomorph.setCongr hX)∘v=q'.raw.path:=by
    funext z;apply Subtype.ext
    exact (hV z).trans (q'.raw.exactPath z).symm
  have hRaw:=phom_map_homeo (Homeomorph.setCongr hX) hP
  rw[hU',hV'] at hRaw
  clear hU hV hP hU' hV'
  rcases q with ⟨ha,R,hR,hR1,hCore,i,j,p,ha0,ha1,hClass,hLowEnd,hHighEnd,hLo,hHi,hMid,hTime⟩
  rcases q' with ⟨hb,R',hR',hR'1,hCore',i',j',p',hb0,hb1,hClass',hLowEnd',hHighEnd',hLo',hHi',hMid',hTime'⟩
  dsimp at hi hj hRaw
  subst i'; subst j'
  exact actual_same_raw_center_class D.O D.T C.E D.B (localMark M t C.E C.core_eq) D.sub
    hR hR1 hR'1 hCore D.B_pos D.sep D.A D.r D.shell D.buffer p p' a b ha hb ha0 ha1 hClass hClass' hRaw
end GeneralMultibrot.ActualPrimitiveSameTopRawClass
