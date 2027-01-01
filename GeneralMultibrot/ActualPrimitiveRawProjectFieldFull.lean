/- Additive literal full-global-monodromy Base variant. The RawMeasuredSegments fields in the pinned old and Full source are identical; no geometry is changed. This wrapper is SOURCE-ONLY until the actual Full retention/center cone is restored. -/
/- Literal `RawMeasuredSegments.project` for the actual physical center
marking, same genuine original Atlas and registered retained raw
segments. This is the exact sphere field, with the actual center
iterate and no extra radius. Source-dependent record assembly is
separate. This source cannot be called fully checked until the actual
CenterPrimitiveKahnSource/PhysicalMarking/retention cone is restored. -/
module
public import GeneralMultibrot.ActualPrimitiveRegisteredProject
public import GeneralMultibrot.ActualPrimitiveCenterSphereClasses
public import GeneralMultibrot.PrimitiveWalkRetentionFull
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.CenterPrimitiveHull GeneralMultibrot.CenterMarkedCoordinates
open GeneralMultibrot.CenterPrimitiveLevelHull GeneralMultibrot.CenterPrimitiveAlignedGraph
open GeneralMultibrot.CenterPrimitiveKahnSource GeneralMultibrot.CenterPrimitivePhysicalMarking
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveRetainedAlignment
open GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.PrimitiveSphereHorizontal (Sph inc)
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveRegisteredProject
open GeneralMultibrot.ActualPrimitiveCenterSphereClasses
open GeneralMultibrot.ActualPrimitiveProjectedCompactClass
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk)
namespace GeneralMultibrot.ActualPrimitiveRawProjectFieldFull
set_option maxHeartbeats 3000000
variable {d p:ℕ}[NeZero p]{c:ℂ}(hd:2≤d)(hc:IsCenter d c p)(C:MarkedCoordinates d p c)
variable (hDis:∀i:ℕ,i<p→∀j:ℕ,j<p→i≠j→Disjoint (closure (U d c i)) (closure (U d c j)))(hp:2≤p)
variable {τ D:ℕ}{κ w Wout Cerr:ℝ}(B:GeneralMultibrot.PrimitiveWalkLossFull.Base p τ D κ w Wout Cerr)
variable {N:ℕ}(A:PhysicalSegments (d:=d) (c:=c) B.toArcs B.Leaf N)(Ret:Set B.Leaf)
variable {G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower (criticalIter d c) K}{Q:PartTower G L}
variable (M:MarkedParts (criticalIter d c) G K L P Q)(V:Set ℂ)
variable (hCore:K=preDiskUnion d p c 0)
variable (hF:IsProperMap (criticalIter d c))(hG:Continuous G)
variable (mark:B.Arc→C(unitInterval,ℂ))(seg:ℕ→B.Leaf→ℕ→C(unitInterval,ℂ))
variable (Bgeo:BaseGeometry M V B.X mark)
variable (Reg:Registry M V κ N Ret A.tlen seg)
variable (hMark:∀α,A.mark α=inc.comp (mark α))
variable (hSeg:∀t≤N,∀l∈Ret,∀n<A.tlen t l,A.tseg t l n=inc.comp (seg t l n))
include Bgeo hCore hF hG hMark hSeg in
theorem actual_raw_project_field:
    ∀l∈Ret,∀t≤N,∀n<(actual_segment_alignment hd hc C hDis hp A).tlen t l,0<Reg.weight t l n→
    (∃α,Hom ((actual_segment_alignment hd hc C hDis hp A).M.Fl 0)
      (((actual_segment_alignment hd hc C hDis hp A).M.it t).comp
        ((actual_segment_alignment hd hc C hDis hp A).tseg t l n))
      ((actual_segment_alignment hd hc C hDis hp A).mark α)∧
      Reg.weight t l n+2≤κ*(B.X α+2))∨Reg.weight t l n+2≤κ*2:=by
  intro l hl t ht n hn hW
  have hn':n<A.tlen t l:=hn
  rcases actual_registered_family_project B.X mark Bgeo hF hG B.κ_ge Reg l hl t ht n hn' hW with ⟨α,hC,hW'⟩|hs
  · have he:⋃i,disk Bgeo.E i=preDiskUnion d p c 0:=Bgeo.core_eq.symm.trans (by simpa [core] using hCore)
    have hc':Hom (preDiskUnion d p c 0) ((iterMap d c t).comp (seg t l n)) (mark α):=by
      rw [he] at hC;exact hC
    have hs':Hom ((centerSys hd hc C hDis hp).Fl 0)
      (((centerSys hd hc C hDis hp).it t).comp (inc.comp (seg t l n))) (inc.comp (mark α)):=
        actual_plane_project_to_sphere_class hd hc C hDis hp t (seg t l n) (mark α) hc'
    apply Or.inl
    refine ⟨α,?_,hW'⟩
    change Hom ((centerSys hd hc C hDis hp).Fl 0)
      (((centerSys hd hc C hDis hp).it t).comp (A.tseg t l n)) (A.mark α)
    rw [hSeg t ht l hl n hn',hMark α]
    exact hs'
  · exact Or.inr hs
end GeneralMultibrot.ActualPrimitiveRawProjectFieldFull
#print axioms GeneralMultibrot.ActualPrimitiveRawProjectFieldFull.actual_raw_project_field
