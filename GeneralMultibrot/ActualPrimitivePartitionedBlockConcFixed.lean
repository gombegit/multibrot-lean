/- Reconstructed weakened disk-chart input; only true young disks are used. Unverified. -/
/- Arbitrary consecutive physical subdivision of one retained old
block into finer actual blocks. Each intervening connector is the
same certified skipped raw gap, genuinely homotoped into its own
newly filled positive disk. Thus the exact intermediate-level raw
Conc is realized without assuming any abstract class concatenation. -/
module
public import GeneralMultibrot.ActualPrimitiveBlockRealization
public import GeneralMultibrot.ActualPrimitiveBridgeFixedEnds
public import GeneralMultibrot.ActualPrimitiveConsecutiveCoarseBridge
public import GeneralMultibrot.ActualPrimitiveOrderedBridgeCuts
public import GeneralMultibrot.ActualPrimitivePhysicalBlockConc
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk
open GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks GeneralMultibrot.ActualPrimitiveConsecutiveCoarseBridge
open GeneralMultibrot.ActualPrimitiveOrderedBridgeCuts GeneralMultibrot.ActualPrimitivePhysicalBlockConc
open GeneralMultibrot.PrimitivePhysicalSegmentDecomposition GeneralMultibrot.ActualPrimitiveConcJoinClass
open GeneralMultibrot.ActualPrimitiveBlockRealization GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveBridgeFixedEnds
namespace GeneralMultibrot.ActualPrimitivePartitionedBlockConcFixed
set_option Elab.async false
set_option maxHeartbeats 3800000
local notation "I₀"=>unitInterval
variable {q:ℕ}{U:Set ℂ}{K:Fin q→Set ℂ}
variable {Ar:GeneralMultibrot.RouteOrder.Arch ℂ (Option (Fin q))}
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
variable {Prim:Set (Fin q)}{g:ℝ→ℂ}{e:Fin q}
variable (hA:∀i,Ar.isle i=endBoundary U K i)
variable (D:PhysicalHoles U K) (H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (C:CertifiedWalk Ar (U:=U) (K:=K) Prim g e)
variable (hg:ContinuousOn g (Ioo (0:ℝ) 1))
variable (Old New:Set (Fin q))
variable (hDisk:∀u:Fin q,u∉Old→∃E:ℂ≃ₜℂ,E ''closedBall 0 1=K u)
variable {j k:Fin C.W.n}(hjk:j≤k)
variable (γ:C(I₀,ℂ)) (hγ:∀u:I₀,γ u=g (C.W.left j+(u:ℝ)*(C.W.right k-C.W.left j)))
variable (hPr:Proper (coarseDomain U K Old)ᶜ γ)
variable {m:ℕ}(hm:0<m)
variable (first last:Fin m→Fin C.W.n) (paths:Fin m→C(I₀,ℂ))
variable (hRange:∀i:Fin m,j≤first i∧first i≤last i∧last i≤k)
variable (hFirst:first ⟨0,hm⟩=j) (hLast:last ⟨m-1,by omega⟩=k)
variable (hAdjacent:∀i i':Fin m,i.val+1=i'.val→(last i).val+1=(first i').val)
variable (hYoung:∀i:Fin m,0 < i.val →C.W.src (first i)∈New\Old)
variable (hPath:∀i:Fin m,∀u:I₀,paths i u=g (C.W.left (first i)+(u:ℝ)*(C.W.right (last i)-C.W.left (first i))))
variable (hProper:∀i:Fin m,Proper (coarseDomain U K New)ᶜ (paths i))

include hA D H Ex hg hDisk hjk hγ hPr hRange hFirst hLast hAdjacent hYoung hPath hProper in
theorem actual_partitioned_block_conc_fixed (V:Set ℂ)(hSub:coarseDomain U K Old⊆V)
    (h0:γ 0∈V)(h1:γ 1∈V):
    ∃b:C(I₀,ℂ),Conc (⋃u∈New\Old,K u) (List.ofFn paths) b∧Fixed V γ b:=by
  let a:=C.W.left j
  let b:=C.W.right k
  have hab:a<b:=by
    rcases hjk.lt_or_eq with hlt|he
    · exact (C.W.bounds j).2.1.trans_le ((C.W.order j k hlt).trans (C.W.bounds k).2.1.le)
    · change C.W.left j<C.W.right k
      rw [he];exact (C.W.bounds k).2.1
  let ix:ℕ→Fin m:=fun u=>⟨min u (m-1),by omega⟩
  have hIx(u:ℕ) (hu:u<m):(ix u).val=u:=min_eq_left (by omega)
  have hEnds(u:ℕ) (hu:u≤m-1):
      C.W.left (first (ix u))∈Icc a b∧C.W.right (last (ix u))∈Icc a b:=by
    obtain ⟨hJ,hM,hK⟩:=hRange (ix u)
    have hLa:a≤C.W.left (first (ix u)):=by
      rcases hJ.lt_or_eq with hlt|he
      · exact (C.W.bounds j).2.1.le.trans (C.W.order _ _ hlt)
      · change C.W.left j≤_
        rw [he]
    have hRb:C.W.right (last (ix u))≤b:=by
      rcases hK.lt_or_eq with hlt|he
      · exact (C.W.order _ _ hlt).trans (C.W.bounds k).2.1.le
      · rw [he]
    have hLR:C.W.left (first (ix u))<C.W.right (last (ix u)):=by
      rcases hM.lt_or_eq with hlt|he
      · exact (C.W.bounds _).2.1.trans_le ((C.W.order _ _ hlt).trans (C.W.bounds _).2.1.le)
      · rw [he];exact (C.W.bounds _).2.1
    exact ⟨⟨hLa,hLR.le.trans hRb⟩,⟨hLa.trans hLR.le,hRb⟩⟩
  let l:ℕ→I₀:=fun u=>par a b (C.W.left (first (ix u)))
  let r:ℕ→I₀:=fun u=>par a b (C.W.right (last (ix u)))
  have hEq(u:ℕ) (hu:u≤m-1):restrictPath γ (l u) (r u)=paths (ix u):=by
    ext z
    have he:=congrFun (affine_restrict hab (hEnds u hu).1 (hEnds u hu).2 hγ) z
    exact he.trans (hPath (ix u) z).symm
  have hL0:l 0=0:=by
    have he:ix 0=⟨0,hm⟩:=Fin.ext (hIx 0 hm)
    change par a b (C.W.left (first (ix 0)))=0
    rw [he,hFirst]
    exact par_left hab
  have hR1:r (m-1)=1:=by
    have he:ix (m-1)=⟨m-1,by omega⟩:=Fin.ext (hIx _ (by omega))
    change par a b (C.W.right (last (ix (m-1))))=1
    rw [he,hLast]
    exact par_right hab
  have hNext(u:ℕ) (hu:u<m-1):(last (ix u)).val+1=(first (ix (u+1))).val:=
    hAdjacent _ _ (by rw[hIx _ (by omega),hIx _ (by omega)])
  let F₀:=(coarseDomain U K Old)ᶜ
  let F₁:=(coarseDomain U K New)ᶜ
  let J:=⋃u∈New\Old,K u
  have hCuts:=actual_ordered_bridge_cuts γ F₀ F₁ J l r 0 (m-1)
  simp only [zero_add] at hCuts
  have hReal:=hCuts
    (fun u hu=>by
      have hu':u≤m-1:=hu.2
      apply par_lt hab (hEnds u hu').1 (hEnds u hu').2
      rcases (hRange (ix u)).2.1.lt_or_eq with hlt|he
      · exact (C.W.bounds _).2.1.trans_le ((C.W.order _ _ hlt).trans (C.W.bounds _).2.1.le)
      · rw[he];exact (C.W.bounds _).2.1)
    (fun u hu=>by
      have hLt:u<m-1:=hu.2
      have hlt:last (ix u)<first (ix (u+1)):=by change (last (ix u)).val<(first (ix (u+1))).val;have:=hNext u hLt;omega
      exact par_le hab (hEnds u hLt.le).2 (hEnds (u+1) (by omega)).1 (C.W.order _ _ hlt))
    (fun u hu=>(hEq u hu.2).symm ▸ hProper (ix u))
    (fun u hu=>by
      have hLt:u<m-1:=hu.2
      have hN:=hNext u hLt
      have hY:=hYoung (ix (u+1)) (by rw[hIx _ (by omega)];omega)
      obtain ⟨E,hE⟩:=hDisk (C.W.src (first (ix (u+1)))) hY.2
      obtain ⟨v,hv,hHom⟩:=actual_consecutive_coarse_bridge hA D H Ex C hg Old
        (last (ix u)) (first (ix (u+1))) hN hY.2 E hE
      let f:=restrictPath γ (r u) (l (u+1))
      have hf:(f:I₀→ℂ)=GeneralMultibrot.RouteOrder.cut g (C.W.right (last (ix u))) (C.W.left (first (ix (u+1)))):=
        affine_restrict hab (hEnds u hLt.le).2 (hEnds (u+1) (by omega)).1 hγ
      have hf0:f 0=g (C.W.right (last (ix u))):=by rw[show f 0=_ from congrFun hf 0];simp [GeneralMultibrot.RouteOrder.cut]
      have hf1:f 1=g (C.W.left (first (ix (u+1)))):=by rw[show f 1=_ from congrFun hf 1];simp [GeneralMultibrot.RouteOrder.cut]
      have hHom':GeneralMultibrot.RouteOrder.Hom (coarseDomain U K Old) {f 0} {f 1} f v:=by
        rw[hf0,hf1,hf];exact hHom.symm
      exact ⟨v,fun z=>mem_iUnion.2 ⟨_,mem_iUnion.2 ⟨hY,hv z⟩⟩,by simpa only [F₀,compl_compl,f] using route_joinHom (F:=F₀) (by simpa [F₀, f, restrictPath, lerp_zero, lerp_one] using hHom')⟩)
  rw [hL0,hR1] at hReal
  obtain ⟨b',hb',hHom⟩:=actual_bridge_fixed_ends hReal hPr (by simpa only [F₀,compl_compl] using hSub) h0 h1
  have hList:((List.range' 0 (m-1+1)).map (fun u=>restrictPath γ (l u) (r u)))=List.ofFn paths:=by
    rw [show m-1+1=m by omega,←List.range_eq_range']
    apply List.ext_getElem
    · simp
    · intro u h1 h2
      have hu:u<m:=by simpa using h2
      rw [List.getElem_map,List.getElem_range,List.getElem_ofFn,hEq _ (by omega)]
      congr 1
      exact Fin.ext (hIx u hu)
  rw [hList] at hb'
  exact ⟨b',hb',hHom⟩
end GeneralMultibrot.ActualPrimitivePartitionedBlockConcFixed


#print axioms GeneralMultibrot.ActualPrimitivePartitionedBlockConcFixed.actual_partitioned_block_conc_fixed
