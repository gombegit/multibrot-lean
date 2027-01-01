/- The actual coarse compact class is identified with a literal Conc
of the same ordered fine compact representatives. Both fine outer
stubs and the same mapped finite physical raw middle are retained.
The fine proper homotopy is transferred to the older surface only
through marked retained ends. No abstract class-concatenation axiom. -/
module
public import GeneralMultibrot.ActualPrimitiveDetouredTowerClass
public import GeneralMultibrot.ActualPrimitiveRawFilledConc
public import GeneralMultibrot.ActualPrimitiveSharedMiddleCompactClass
public import GeneralMultibrot.ActualPrimitivePHomRetainedFilling
@[expose] public section
noncomputable section
open Set Function Metric Topology unitInterval
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
open GeneralMultibrot.ActualPrimitiveRawConcDeform
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry
open GeneralMultibrot.ActualPrimitiveRawFilledConc
open GeneralMultibrot.ActualPrimitiveOuterStubGlue
open GeneralMultibrot.ActualPrimitiveAttachedMiddleDetour (leftCut rightCut leftCut_lt_rightCut middleAt_inverse)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt middleTime)
open GeneralMultibrot.ActualPrimitiveMappedPiece
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery (clos)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSharedMiddleCompactClass
open GeneralMultibrot.ActualPrimitivePHomRetainedFilling
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass (phom_map_homeo)
open GeneralMultibrot.ActualPrimitiveMiddleProperClass (disk_norm_of_frontier)
open GeneralMultibrot.ActualPrimitiveRawSameCompact (completed_start_frontier completed_finish_frontier)
namespace GeneralMultibrot.ActualPrimitiveCenterFilledClass
set_option maxHeartbeats 6500000
variable {ι κ:Type*}[Finite κ]
variable (E:ι→ℂ≃ₜℂ)(F:κ→ℂ≃ₜℂ)(Old:Set κ)
variable (B:ι→ℝ)(B':κ→ℝ)
variable (hB:∀i,1<B i)(hD:Pairwise (Disjoint on broad E B))
variable (hB':∀i,1<B' i)(hD':Pairwise (Disjoint on broad F B'))
variable (hOld:oldCore F Old=⋃i,disk E i)
variable (i₀ i₁:ι)(j₀ j₁:κ)(hOld0:j₀∈Old)(hOld1:j₁∈Old)

def fillOld:ext F→ext E:=Homeomorph.setCongr (congrArg Set.compl hOld) ∘fill F (oldCore_sub F Old)

theorem old_mem(k:κ)(hk:k∈Old):disk F k⊆oldCore F Old:=
  fun _ hz=>mem_iUnion.2 ⟨⟨k,hk⟩,hz⟩

theorem norm_end_of_proper (k:κ)(a:C(I,ℂ))(h:Proper (fineCore F) a)(h0:a 0∈disk F k):
    ‖(F k).symm (a 0)‖=1:=by
  apply disk_norm_of_frontier F k
  exact completed_start_frontier (B:=ext F)
    (((isCompact_closedBall (0:ℂ) 1).image (F k).continuous).isClosed)
    (disjoint_left.2 (fun z hz hd=>hz (mem_iUnion.2 ⟨k,hd⟩))) h0 h.2.2

theorem norm_finish_of_proper (k:κ)(a:C(I,ℂ))(h:Proper (fineCore F) a)(h1:a 1∈disk F k):
    ‖(F k).symm (a 1)‖=1:=by
  apply disk_norm_of_frontier F k
  exact completed_finish_frontier (B:=ext F)
    (((isCompact_closedBall (0:ℂ) 1).image (F k).continuous).isClosed)
    (disjoint_left.2 (fun z hz hd=>hz (mem_iUnion.2 ⟨k,hd⟩))) h1 h.2.2

variable (a:C(I,ℂ))(ha:Proper (⋃i,disk E i) a)
variable (ha0:‖(E i₀).symm (a 0)‖=1)(ha1:‖(E i₁).symm (a 1)‖=1)
variable (β:J→ext F)(hβ:Continuous β)
variable (hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(F j₀).symm (β t:ℂ)‖<1+ε)
variable (hHi:∀ε>0,∃δ>0,∀t:J,1-δ<(t:ℝ)→‖(F j₁).symm (β t:ℂ)‖<1+ε)
variable (hβL:∀t:J,(t:ℝ)≤1/3→(β t:ℂ)∈broad F B' j₀)
variable (hβR:∀t:J,2/3≤(t:ℝ)→(β t:ℂ)∈broad F B' j₁)
variable (hPh:PHom (actualGap E a ha) (fillOld E F Old hOld∘β))
variable (L:List (Piece (S:=ℂ)))(m:C(I,ℂ))
variable (hConc:Conc (newBroad F B' Old) (L.map Piece.raw) m)
variable (hPr:∀q∈L,Proper (fineCore F) q.a)
variable (hEnds:∀q∈L,(∀t∈Icc (0:I) q.l,q.a t∈allBroad F B')∧(∀t∈Icc q.r (1:I),q.a t∈allBroad F B'))
variable {u v:Piece (S:=ℂ)}(hU:L.head?=some u)(hV:L.getLast?=some v)
variable (hUL:u.l=leftThird)(hVR:v.r=rightThird)
variable (hU0:u.a 0∈disk F j₀)(hV1:v.a 1∈disk F j₁)
variable (hUb:∀t:I,(t:ℝ)≤1/3→u.a t∈broad F B' j₀)
variable (hVb:∀t:I,2/3≤(t:ℝ)→v.a t∈broad F B' j₁)
variable (hMid:∀t:I,(β (middleAt t):ℂ)=m t)

include hB hD hB' hD' hOld0 hOld1 ha0 ha1 hβ hLow hHi hβL hβR hPh hConc hPr hEnds hU hV hUL hVR hU0 hV1 hUb hVb hMid in
theorem actual_center_filled_class:
    ∃c:C(I,ℂ),Conc (newCore F Old) (L.map Piece.a) c∧Hom (⋃i,disk E i) a c:=by
  have hmu:u∈L:=List.mem_of_head? hU
  have hmv:v∈L:=List.mem_of_getLast? hV
  have hStart:u.a leftThird=m 0:=by
    have h: (L.map Piece.raw).head?=some u.raw:=by simp [List.head?_map,hU]
    have he:=GeneralMultibrot.ActualPrimitiveConcJoinClass.concat_start hConc _ h
    rw [Piece.raw,restrict_zero,hUL] at he
    exact he.symm
  have hEnd:m 1=v.a rightThird:=by
    have h:(L.map Piece.raw).getLast?=some v.raw:=by simp [List.getLast?_map,hV]
    have he:=GeneralMultibrot.ActualPrimitiveConcJoinClass.concat_finish hConc _ h
    rw [Piece.raw,restrict_one,hVR] at he
    exact he
  let b:=whole u.a v.a m hStart hEnd
  have hm(t:I):m t∉fineCore F:=by rw [←hMid];exact (β (middleAt t)).property
  have hb:Proper (fineCore F) b:=whole_proper u.a v.a m hStart hEnd (hPr u hmu) (hPr v hmv) hm
  have hb₀:b 0∈disk F j₀:=by rw [show b 0=u.a 0 from whole_start u.a v.a m hStart hEnd];exact hU0
  have hb₁:b 1∈disk F j₁:=by rw [show b 1=v.a 1 from whole_finish u.a v.a m hStart hEnd];exact hV1
  have hbl:∀t:I,(t:ℝ)≤leftCut→b t∈broad F B' j₀:=
    fun t ht=>whole_left_stub u.a v.a m hStart hEnd hUb t ht
  have hbr:∀t:I,(rightCut:ℝ)≤t→b t∈broad F B' j₁:=
    fun t ht=>whole_right_stub u.a v.a m hStart hEnd hVb t ht
  have hHi':∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR F β j₁ t‖<1+ε:=by
    intro ε hε;obtain ⟨δ,hδ,hQ⟩:=hHi ε hε
    refine ⟨δ,hδ,fun t ht=>?_⟩
    exact hQ (revJ t) (by change 1-δ<1-(t:ℝ);linarith)
  have hSame(t:J)(ht:(t:ℝ)∈Icc (leftCut:ℝ) rightCut):b (clos t)=(β t:ℂ):=by
    have he:middleAt (middleTime t)=t:=middleAt_inverse t ht.1 ht.2
    rw [←he,show b (clos (middleAt (middleTime t)))=m (middleTime t) from whole_middle u.a v.a m hStart hEnd _]
    exact (hMid _).symm
  have hβb:PHom β (actualGap F b hb):=actual_open_same_middle_compact F B' hB' hD' j₀ j₁ leftCut rightCut leftCut_lt_rightCut b hb.2.2
    (norm_end_of_proper F j₀ b hb hb₀) (norm_finish_of_proper F j₁ b hb hb₁)
    hbl hbr β hβ hβL hβR hLow hHi' hSame
  have hf:=actual_fill_preserves_retained_PHom F B' (oldCore_sub F Old) hβb j₀ j₁
    (old_mem F Old j₀ hOld0) (old_mem F Old j₁ hOld1) hLow hHi hB' hD'
  have hfb:=phom_map_homeo (Homeomorph.setCongr (congrArg Set.compl hOld)) hf
  have hbo:Proper (⋃i,disk E i) b:=by
    rw [←hOld]
    exact ⟨old_mem F Old j₀ hOld0 hb₀,old_mem F Old j₁ hOld1 hb₁,fun t h0 h1 ht=>hb.2.2 _ h0 h1 (oldCore_sub F Old ht)⟩
  have hA:PHom (actualGap E a ha) (actualGap E b hbo):=by
    apply phom_trans hPh
    exact hfb
  have hHom:Hom (⋃i,disk E i) a b:=(actual_compact_kahn_open_equivalence E B hB hD a b i₀ i₁ ha0 ha1 ha hbo).mpr hA
  have hJ0:restrictPath u.a 0 u.l 1=m 0:=by rw [restrict_one,hUL];exact hStart
  have hJ1:m 1=restrictPath v.a v.r 1 0:=by rw [restrict_zero,hVR];exact hEnd
  obtain ⟨c,hC,hBc⟩:=actual_raw_filled_conc F B' Old hB' hD' L m hConc hPr hEnds hU hV
    (old_mem F Old j₀ hOld0 hU0) (old_mem F Old j₁ hOld1 hV1) hJ0 hJ1
  have he:glue (restrictPath u.a 0 u.l) m (restrictPath v.a v.r 1) hJ0 hJ1=b:=by
    ext t
    change g3 (restrictPath u.a 0 u.l) m (restrictPath v.a v.r 1) (3*(t:ℝ)-1)=
      g3 (restrictPath u.a 0 leftThird) m (restrictPath v.a rightThird 1) (3*(t:ℝ)-1)
    rw [hUL,hVR]
  rw [he,hOld] at hBc
  exact ⟨c,hC,hHom.trans hBc⟩
end GeneralMultibrot.ActualPrimitiveCenterFilledClass
#print axioms GeneralMultibrot.ActualPrimitiveCenterFilledClass.actual_center_filled_class
