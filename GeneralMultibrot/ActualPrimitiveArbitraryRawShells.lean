/- Actual physical separating shells around the literal reused top
positive Jordan contours. Strict center buffers come from prior
marked neighborhoods (before source refinement), not extra width
conditions. One family works for all raw paths of this fixed level. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
public import GeneralMultibrot.ActualPrimitiveBufferedPhysicalShell
public import GeneralMultibrot.ActualPrimitiveRawMarkedClassIff
public import GeneralMultibrot.ActualPrimitiveCanonicalPhysicalBuffers
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
open GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore
open GeneralMultibrot.ActualPrimitiveBufferedPhysicalShell
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (coreUnion)
open GeneralMultibrot.ActualPrimitiveCanonicalPhysicalBuffers (actual_compact_outer_radius)
namespace GeneralMultibrot.ActualPrimitiveArbitraryRawShells
set_option maxHeartbeats 4200000
variable {n:ℕ}{W G:Fin n→Set ℂ}{V:Set ℂ}(D:TrimFrame W G V)
variable (hV:IsOpen V)
variable {κ:Type*}(E:κ→ℂ≃ₜℂ)(B:κ→ℝ)
variable (M:↥((coreUnion G)ᶜ)≃ₜext E)(k:ℂ→ℂ)(idx:Fin n≃κ)
variable (hM:∀z:↥((coreUnion G)ᶜ),(M z:ℂ)=k z)
variable (hBuf:∀i,MapsTo k (closure (W i)\G i) (E (idx i) ''ball 0 (B (idx i))))
include hV hM hBuf in
theorem actual_all_physical_shells:
    ∃r:Fin n→ℝ,(∀i,1<r i)∧(∀i,D.F.A i ''sphere 0 (r i)⊆D.F.thin)∧
      ∀i,∀z∈D.F.thin,‖(D.F.A i).symm z‖<r i→k z∈broad E B (idx i):=by
  let X:=(coreUnion G)ᶜ
  have hX:IsOpen X:=(isClosed_iUnion_of_finite (fun i=>(D.C.D i).compact.isClosed)).isOpen_compl
  have hk:ContinuousOn k X:=continuousOn_iff_continuous_restrict.2 ((continuous_subtype_val.comp M.continuous).congr hM)
  have hStep(i:Fin n):∃r>1,D.F.A i ''sphere 0 r⊆D.F.thin∧∀z∈D.F.thin,‖(D.F.A i).symm z‖<r→k z∈broad E B (idx i):=by
    let Other:=⋃j:{j:Fin n//j≠i},closure (W j.val)
    have hOther:IsClosed Other:=isClosed_iUnion_of_finite fun _=>isClosed_closure
    let Q:=E (idx i) ''ball (0:ℂ) (B (idx i))
    have hQ:IsOpen Q:=(E (idx i)).isOpenMap _ isOpen_ball
    have hW:D.F.A i ''closedBall (0:ℂ) 1⊆V\Other:=by
      change D.F.hole i⊆V\Other
      rw [D.hole_eq]
      intro z hz
      refine ⟨D.hW i hz,?_⟩
      intro h;obtain ⟨j,hj⟩:=mem_iUnion.1 h
      exact disjoint_left.1 (D.C.separated j.property) hj hz
    have hBoundary:D.F.A i ''sphere (0:ℂ) 1=frontier (W i):=by rw [D.chart,←(D.C.D i).frontier_disk]
    have hBoundSub:D.F.A i ''sphere (0:ℂ) 1⊆X:=by
      rw [hBoundary]
      intro z hz h
      obtain ⟨j,hj⟩:=mem_iUnion.1 h
      by_cases he:j=i
      · subst j;exact hz.2 ((D.C.D i).open_disk.interior_eq.symm ▸ (D.C.D i).sub hj)
      · exact disjoint_left.1 (D.C.separated he) (subset_closure ((D.C.D j).sub hj)) hz.1
    have hMap:MapsTo k (D.F.A i ''sphere (0:ℂ) 1) Q:=by
      intro z hz
      rw [hBoundary] at hz
      exact hBuf i ⟨hz.1,fun h=>hz.2 ((D.C.D i).open_disk.interior_eq.symm ▸ (D.C.D i).sub h)⟩
    have hEq:V\(D.F.A i ''closedBall (0:ℂ) 1∪Other)=D.F.thin:=by
      change V\(D.F.hole i∪Other)=D.F.thin
      rw [D.hole_eq,D.thin_eq]
      ext z;constructor
      · intro hz
        refine ⟨hz.1,?_⟩
        intro h;obtain ⟨j,hj⟩:=mem_iUnion.1 h
        by_cases he:j=i
        · exact hz.2 (Or.inl (he ▸ hj))
        · exact hz.2 (Or.inr (mem_iUnion.2 ⟨⟨j,he⟩,hj⟩))
      · intro hz
        refine ⟨hz.1,?_⟩
        rintro (h|h)
        · exact hz.2 (mem_iUnion.2 ⟨i,h⟩)
        · obtain ⟨j,hj⟩:=mem_iUnion.1 h;exact hz.2 (mem_iUnion.2 ⟨j.val,hj⟩)
    obtain ⟨r,hr,hSphere,hP⟩:=actual_buffered_physical_shell (D.F.A i) hV hOther hX hQ hk hW hBoundSub hMap
    rw [hEq] at hSphere hP
    exact ⟨r,hr,hSphere,fun z hz hN=>image_mono ball_subset_closedBall (hP z hz hN)⟩
  choose r hr hSphere hMap using hStep
  exact ⟨r,hr,hSphere,hMap⟩

variable (O:ℂ≃ₜℂ)(hO:V=O ''ball 0 1)
variable {m:ℕ}(γ:Fin m→C(unitInterval,ℂ))(hγ:∀i,range (γ i)⊆V)
variable (hn:0<m)
include D hO hγ hn in
theorem actual_common_finite_raw_radius:
    ∃R:ℝ,0<R∧R<1∧(∀i,∀z∈closure (W i),‖O.symm z‖<R)∧
      ∀i t,‖O.symm (γ i t)‖<R:=by
  let C:=(⋃i,closure (W i))∪⋃i,range (γ i)
  have hC:IsCompact C:=(isCompact_iUnion fun i=>(D.C.D i).compact_closed).union
    (isCompact_iUnion fun i=>isCompact_range (γ i).continuous)
  have hNon:C.Nonempty:=⟨γ ⟨0,hn⟩ 0,Or.inr (mem_iUnion.2 ⟨⟨0,hn⟩,mem_range_self 0⟩)⟩
  have hSub:C⊆O ''ball (0:ℂ) 1:=by
    rw [←hO];apply union_subset
    · exact iUnion_subset D.hW
    · exact iUnion_subset hγ
  obtain ⟨R,hR,hR1,hD⟩:=actual_compact_outer_radius O C hC hNon hSub
  exact ⟨R,hR,hR1,fun i z hz=>hD z (Or.inl (mem_iUnion.2 ⟨i,hz⟩)),fun i t=>hD _ (Or.inr (mem_iUnion.2 ⟨i,mem_range_self t⟩))⟩
end GeneralMultibrot.ActualPrimitiveArbitraryRawShells
#print axioms GeneralMultibrot.ActualPrimitiveArbitraryRawShells.actual_all_physical_shells
#print axioms GeneralMultibrot.ActualPrimitiveArbitraryRawShells.actual_common_finite_raw_radius
