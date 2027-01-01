/- Unconditional physical trim frame for a finite family of arbitrary
literal Jordan positive contours over compact full connected cores.
Choose larger disjoint Jordan chart disks INSIDE the actual outer cap;
first collapse each core to its chosen interior point inside its own
W, then perform finite actual radial expansion of the point holes. -/
module
public import GeneralMultibrot.ActualPrimitiveArbitraryLocalCollapse
public import GeneralMultibrot.ActualPrimitiveFinitePointExpansion
public import Mathlib.Topology.MetricSpace.Thickening
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveLocalCollapse
open GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
open GeneralMultibrot.ActualPrimitiveFiniteCollapse
open GeneralMultibrot.ActualPrimitiveArbitraryLocalCollapse
open GeneralMultibrot.ActualPrimitiveFinitePointExpansionCore
namespace GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
set_option maxHeartbeats 4500000
variable {n:ℕ}{W G:Fin n→Set ℂ}{V:Set ℂ}
structure TrimFrame (W G:Fin n→Set ℂ)(V:Set ℂ) where
  C:Family W G
  F:Frame (n:=n) V
  chart:∀i,F.A i=(C.D i).β
  hW:∀i,closure (W i)⊆V

variable (hVo:IsOpen V)(hWU:∀i,closure (W i)⊆V)
variable (hW:∀i,TauCeti.IsJordanDomain (W i))(hG:∀i,IsCompact (G i))
variable (hC:∀i,IsPreconnected (G i))(hF:∀i,IsPreconnected ((G i)ᶜ))
variable (hN:∀i,(G i).Nontrivial)(hSub:∀i,G i⊆W i)
variable (hDis:Pairwise (Disjoint on fun i=>closure (W i)))
include hVo hWU hW hG hC hF hN hSub hDis in
theorem actual_physical_trim_frame:Nonempty (TrimFrame W G V):=by
  have hChoice(i:Fin n):Nonempty (Data (W i) (G i)):=by
    obtain ⟨x,hx⟩:=(hN i).nonempty
    obtain ⟨D,_⟩:=actual_local_collapse_of_jordan (hW i) (hG i) (hC i) (hF i) (hN i) (hSub i) hx
    exact ⟨D⟩
  let D:∀i,Data (W i) (G i):=fun i=>(hChoice i).some
  let C:Family W G:=⟨D,hDis⟩
  let K:Fin n→Set ℂ:=fun i=>closure (W i)
  have hKc(i:Fin n):IsCompact (K i):=(D i).compact_closed
  have hSep (i j : Fin n) : ∃ U V : Set ℂ,IsOpen U∧IsOpen V∧K i⊆U∧K j⊆V∧(i≠j→Disjoint U V) := by
    by_cases h : i=j
    · exact ⟨univ,univ,isOpen_univ,isOpen_univ,subset_univ _,subset_univ _,fun h' =>False.elim (h' h)⟩
    · obtain ⟨U,V,hU,hV,hCU,hCV,hUV⟩ := normal_separation (hKc i).isClosed (hKc j).isClosed (hDis h)
      exact ⟨U,V,hU,hV,hCU,hCV,fun _=>hUV⟩
  choose U V' hU hV' hCU hCV hUV using hSep
  let S:=fun i:Fin n=>((⋂j,U i j)∩(⋂j,V' j i))∩V
  have hSo(i:Fin n):IsOpen (S i):=((isOpen_iInter_of_finite (hU i)).inter (isOpen_iInter_of_finite (fun j=>hV' j i))).inter hVo
  have hKS(i:Fin n):K i⊆S i:=fun z hz=>⟨⟨mem_iInter.2 fun j=>hCU i j hz,mem_iInter.2 fun j=>hCV j i hz⟩,hWU i hz⟩
  have hSd(i j:Fin n)(hne:i≠j):Disjoint (S i) (S j):=
    (hUV i j hne).mono (fun z hz=>mem_iInter.1 hz.1.1 j) (fun z hz=>mem_iInter.1 hz.1.2 i)
  have hRad(i:Fin n):∃r>1,(D i).β ''closedBall 0 r⊆S i:=by
    have hInside:closedBall (0:ℂ) 1⊆(D i).β ⁻¹'S i:=by
      intro z hz
      apply hKS i
      change (D i).β z∈closure (W i)
      rw [(D i).closed_disk]
      exact mem_image_of_mem _ hz
    obtain ⟨δ,hδ,hδS⟩:=(isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open ((hSo i).preimage (D i).β.continuous) hInside
    refine ⟨1+δ/2,by linarith,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    apply hδS
    rw [thickening_closedBall hδ zero_le_one]
    exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt (by linarith))
  choose r hr hrS using hRad
  let F:Frame (n:=n) V:=⟨fun i=>(D i).β,r,hr,fun i j hij=>(hSd i j hij).mono (hrS i) (hrS j),fun i z hz=>(hrS i hz).2⟩
  exact ⟨⟨C,F,fun _=>rfl,hWU⟩⟩
namespace TrimFrame
variable (D:TrimFrame W G V)
def original (_frame:TrimFrame W G V):Set ℂ:=V\⋃i,G i
theorem hole_eq(i:Fin n):D.F.hole i=closure (W i):=by rw [Frame.hole,D.chart,←(D.C.D i).closed_disk]
theorem mark_eq(i:Fin n):D.F.mark i=D.C.mark i:=by rw [Frame.mark,D.chart,Family.mark,Data.x]
theorem punct_eq:V\range D.C.mark=D.F.punct:=by
  change V\range D.C.mark=V\range D.F.mark
  rw [show D.C.mark=D.F.mark from funext (fun i=>(D.mark_eq i).symm)]
theorem thin_eq:D.F.thin=V\⋃i,closure (W i):=by
  change V\⋃i,D.F.hole i=V\⋃i,closure (W i)
  rw [iUnion_congr D.hole_eq]
include D in
theorem core_disj:Pairwise (Disjoint on G):=fun i j h=>(D.C.separated h).mono
  ((D.C.D i).sub.trans subset_closure) ((D.C.D j).sub.trans subset_closure)
include D in
theorem core_non(i:Fin n):(G i).Nonempty:=⟨(D.C.D i).x,(D.C.D i).root⟩
include D in
theorem host_sub(i:Fin n):W i⊆V:=subset_closure.trans (D.hW i)
def T:↥D.original≃ₜ↥D.F.thin:=
  (boundedCollapse D.C D.core_non D.core_disj D.host_sub).trans ((Homeomorph.setCongr D.punct_eq).trans D.F.finalHomeo)
theorem T_apply(z:↥D.original):(D.T z:ℂ)=D.F.expand 1 (D.C.map z):=rfl
theorem T_inv_map(z:↥D.F.thin):D.C.map (D.T.symm z)=D.F.contract z:=by
  have he: (D.C.map (D.T.symm z):ℂ)∈D.F.punct:=by
    have h:((boundedCollapse D.C D.core_non D.core_disj D.host_sub) (D.T.symm z):ℂ)∈V\range D.C.mark:=(boundedCollapse D.C D.core_non D.core_disj D.host_sub (D.T.symm z)).property
    have hMap:D.C.map (D.T.symm z)∈V\range D.C.mark:=h
    exact D.punct_eq ▸ hMap
  have h:=congrArg (fun w:↥D.F.thin=>D.F.contract w) (D.T.apply_symm_apply z)
  change D.F.contract (D.T (D.T.symm z))=D.F.contract z at h
  rw [D.T_apply,D.F.contract_expand he] at h
  exact h

theorem map_closure_iff(i:Fin n)(z:ℂ):D.C.map z∈closure (W i)↔z∈closure (W i):=by
  by_cases hz:z∈D.C.host
  · obtain ⟨j,hj⟩:=mem_iUnion.1 hz
    have hJ:D.C.map z∈W j:=(D.C.map_mem j z).2 hj
    by_cases he:j=i
    · subst j;exact iff_of_true (subset_closure hJ) (subset_closure hj)
    · exact iff_of_false (fun h=>disjoint_left.1 (D.C.separated he) (subset_closure hJ) h)
        (fun h=>disjoint_left.1 (D.C.separated he) (subset_closure hj) h)
  · rw [D.C.map_off z hz]
/-- Actual proper collapse controls the inverse near each entire
compact core by an open neighborhood of its single actual mark. -/
theorem actual_inverse_near(i:Fin n)(O:Set ℂ)(hO:IsOpen O)(hGO:G i⊆O):
    ∃U:Set ℂ,IsOpen U∧D.F.mark i∈U∧∀z,D.C.map z∈U→z∈O:=by
  let U:=(D.C.map ''Oᶜ)ᶜ
  have hU:IsOpen U:=(D.C.map_proper.isClosedMap _ hO.isClosed_compl).isOpen_compl
  refine ⟨U,hU,?_,fun z hz=>?_⟩
  · rintro ⟨z,hz,he⟩
    have hpt:D.C.collapseData.pt D.core_non i=D.C.mark i:=actual_collapse_mark_eq D.C D.core_non i
    have he':D.C.collapseData.map z=D.C.collapseData.pt D.core_non i:=he.trans ((D.mark_eq i).trans hpt.symm)
    have hGi:z∈G i:=by rw [←D.C.collapseData.preimage_pt D.core_non D.core_disj];exact he'
    exact hz (hGO hGi)
  · by_contra h;exact hz ⟨z,h,rfl⟩
end TrimFrame
end GeneralMultibrot.ActualPrimitivePhysicalTrimFrame
#print axioms GeneralMultibrot.ActualPrimitivePhysicalTrimFrame.actual_physical_trim_frame
#print axioms GeneralMultibrot.ActualPrimitivePhysicalTrimFrame.TrimFrame.actual_inverse_near
