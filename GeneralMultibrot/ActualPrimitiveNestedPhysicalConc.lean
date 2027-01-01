/- The literal coarse-to-fine fixed source Conc follows from ordered
vertices, not from an abstract class decomposition. This retains the
precise consecutive finer raw path list later paired with center
representatives, before any peripheral pruning. -/
module
public import GeneralMultibrot.ActualPrimitiveNestedOldBlockIndices
public import GeneralMultibrot.ActualPrimitivePartitionedBlockConcFixed
import all GeneralMultibrot.ActualPrimitivePartitionedBlockConcFixed
public import GeneralMultibrot.ActualPrimitiveAllRawBlocks
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveKahnSource GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk
open GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular GeneralMultibrot.ActualPrimitiveAllRawBlocks
open GeneralMultibrot.ActualPrimitiveOlderBlockIndices GeneralMultibrot.ActualPrimitiveNestedOldBlockIndices
open GeneralMultibrot.ActualPrimitivePartitionedBlockConcFixed GeneralMultibrot.ActualPrimitiveBridgeFixedEnds
open GeneralMultibrot.ActualPrimitivePhysicalCoarseBlocks
namespace GeneralMultibrot.ActualPrimitiveNestedPhysicalConc
set_option maxHeartbeats 6500000
set_option Elab.async false
local notation "I₀"=>unitInterval
variable {q:ℕ}{U:Set ℂ}{K:Fin q→Set ℂ}{Ar:GeneralMultibrot.RouteOrder.Arch ℂ (Option (Fin q))}
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
variable {Prim:Set (Fin q)}{g:ℝ→ℂ}{e:Fin q}
/-- Abstract old/new vertex sets are kept opaque inside the proof. This
avoids normalization of the dependent physical older-set enumeration
at every use of the same subdivision projection. -/
theorem actual_partitioned_subdivision_conc_fixed
    (C:CertifiedWalk Ar (U:=U) (K:=K) Prim g e)
    (Old New:Set (Fin q))
    {V₀ V₁:Set (Fin (C.W.n+1))}
    (hSub:V₀⊆V₁)(h0:0∈V₀)(hN:Fin.last C.W.n∈V₀)
    (j:Fin (count V₀))(S:Subdivision C.W.pos V₀ V₁ hSub h0 hN j)
    (hLabels:∀k:Fin C.W.n,k.castSucc∈V₁\V₀→C.W.src k∈New\Old)
    (γ:C(I₀,ℂ))(paths:Fin (count V₁)→C(I₀,ℂ))
    (hγ:∀u:I₀,γ u=g (C.W.left (ActualPrimitiveOlderBlockIndices.first V₀ C.W.pos h0 hN j)+
      (u:ℝ)*(C.W.right (ActualPrimitiveOlderBlockIndices.last V₀ C.W.pos h0 hN j)-
        C.W.left (ActualPrimitiveOlderBlockIndices.first V₀ C.W.pos h0 hN j))))
    (hPr:Proper (coarseDomain U K Old)ᶜ γ)
    (hPath:∀(k:Fin (count V₁)) (u:I₀),paths k u=g
      (C.W.left (ActualPrimitiveOlderBlockIndices.first V₁ C.W.pos (hSub h0) (hSub hN) k)+
        (u:ℝ)*(C.W.right (ActualPrimitiveOlderBlockIndices.last V₁ C.W.pos (hSub h0) (hSub hN) k)-
          C.W.left (ActualPrimitiveOlderBlockIndices.first V₁ C.W.pos (hSub h0) (hSub hN) k))))
    (hProper:∀k:Fin (count V₁),Proper (coarseDomain U K New)ᶜ (paths k))
    (hA:∀i,Ar.isle i=endBoundary U K i)
    (D:PhysicalHoles U K) (H:Sys (physicalDomain U K) (physicalF U K) P h)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (hg:ContinuousOn g (Ioo (0:ℝ) 1))
    (hDisk:∀i:Fin q,i∉Old→∃E:ℂ≃ₜℂ,E ''closedBall 0 1=K i)
    (V:Set ℂ)(hV:coarseDomain U K Old⊆V)(hL:γ 0∈V)(hR:γ 1∈V):
    ∃b:C(I₀,ℂ),Conc (⋃u∈New\Old,K u) (List.ofFn (fun i:Fin S.size=>paths (S.ix i))) b∧Fixed V γ b:=by
  let c0:Fin C.W.n:=ActualPrimitiveOlderBlockIndices.first V₀ C.W.pos h0 hN j
  let c1:Fin C.W.n:=ActualPrimitiveOlderBlockIndices.last V₀ C.W.pos h0 hN j
  let f0:Fin S.size→Fin C.W.n:=S.first
  let f1:Fin S.size→Fin C.W.n:=S.last
  let pp:Fin S.size→C(I₀,ℂ):=fun i=>paths (S.ix i)
  have hRange:∀i:Fin S.size,c0≤f0 i∧f0 i≤f1 i∧f1 i≤c1:=fun i=>S.range_indices i
  have hFirst:f0 ⟨0,S.size_pos⟩=c0:=S.first_zero
  have hLast:f1 ⟨S.size-1,by have:=S.size_pos;omega⟩=c1:=S.last_final
  have hAdj:∀i i':Fin S.size,i.val+1=i'.val→(f1 i).val+1=(f0 i').val:=fun i i' h=>S.adjacent i i' h
  have hYoung:∀i:Fin S.size,0 < i.val → C.W.src (f0 i)∈New\Old:=
    fun i hi=>hLabels (f0 i) (S.interior_new i hi)
  have hPath':∀i:Fin S.size,∀u:I₀,pp i u=g (C.W.left (f0 i)+
      (u:ℝ)*(C.W.right (f1 i)-C.W.left (f0 i))):=fun i=>hPath (S.ix i)
  have hProper':∀i:Fin S.size,Proper (coarseDomain U K New)ᶜ (pp i):=fun i=>hProper (S.ix i)
  have hc:c0≤c1:=first_last V₀ C.W.pos h0 hN j
  have hγ':∀u:I₀,γ u=g (C.W.left c0+(u:ℝ)*(C.W.right c1-C.W.left c0)):=hγ
  exact actual_partitioned_block_conc_fixed hA D H Ex C hg Old New hDisk
    (j:=c0) (k:=c1) hc γ hγ' hPr (m:=S.size) S.size_pos f0 f1 pp
    hRange hFirst hLast hAdj hYoung hPath' hProper' V hV hL hR

variable (C:CertifiedWalk Ar (U:=U) (K:=K) Prim g e)(v:Fin q)
variable (Old New:Set (Fin q))(hSub:Old⊆New)
variable (h0:C.W.src ⟨0,C.W.pos⟩∈Old)(hN:v∈Old)
local notation "V₀"=>older C v Old
local notation "V₁"=>older C v New
local notation "h00"=>older_zero C v Old h0
local notation "hNN"=>older_last C v Old hN
local notation "h01"=>older_zero C v New (hSub h0)
local notation "hN1"=>older_last C v New (hSub hN)

include hSub in
theorem vertexSubset:V₀⊆V₁:=fun j hj=>hSub hj
variable (j:Fin (count (older C v Old)))
local notation "Subdiv"=>Subdivision C.W.pos V₀ V₁ (vertexSubset C v Old New hSub) h00 hNN j
include j in
theorem actual_subdivision_data:Nonempty (Subdivision C.W.pos V₀ V₁ (vertexSubset C v Old New hSub) h00 hNN j):=
  actual_subdivision C.W.pos V₀ V₁ (vertexSubset C v Old New hSub) h00 hNN j

variable (S:(Subdivision C.W.pos (older C v Old) (older C v New) (vertexSubset C v Old New hSub) (older_zero C v Old h0) (older_last C v Old hN) j))
local notation "c₀"=>ActualPrimitiveOlderBlockIndices.first V₀ C.W.pos h00 hNN j
local notation "c₁"=>ActualPrimitiveOlderBlockIndices.last V₀ C.W.pos h00 hNN j
local notation "f₀" => (fun k : Fin (count V₁) => ActualPrimitiveOlderBlockIndices.first V₁ C.W.pos h01 hN1 k)
local notation "f₁" => (fun k : Fin (count V₁) => ActualPrimitiveOlderBlockIndices.last V₁ C.W.pos h01 hN1 k)
variable (γ:C(I₀,ℂ))(paths:Fin (count (older C v New))→C(I₀,ℂ))
variable (hγ:∀u:I₀,γ u=g (C.W.left (ActualPrimitiveOlderBlockIndices.first (older C v Old) C.W.pos (older_zero C v Old h0) (older_last C v Old hN) j)+(u:ℝ)*(C.W.right (ActualPrimitiveOlderBlockIndices.last (older C v Old) C.W.pos (older_zero C v Old h0) (older_last C v Old hN) j)-C.W.left (ActualPrimitiveOlderBlockIndices.first (older C v Old) C.W.pos (older_zero C v Old h0) (older_last C v Old hN) j))))
variable (hPr:Proper (coarseDomain U K Old)ᶜ γ)
variable (hPath:∀(k:Fin (count (older C v New))) (u:I₀),paths k u=g (C.W.left (((fun k : Fin (count (older C v New)) => ActualPrimitiveOlderBlockIndices.first (older C v New) C.W.pos (older_zero C v New (hSub h0)) (older_last C v New (hSub hN)) k)) k)+(u:ℝ)*(C.W.right (((fun k : Fin (count (older C v New)) => ActualPrimitiveOlderBlockIndices.last (older C v New) C.W.pos (older_zero C v New (hSub h0)) (older_last C v New (hSub hN)) k)) k)-C.W.left (((fun k : Fin (count (older C v New)) => ActualPrimitiveOlderBlockIndices.first (older C v New) C.W.pos (older_zero C v New (hSub h0)) (older_last C v New (hSub hN)) k)) k))))
variable (hProper:∀k:Fin (count (older C v New)),Proper (coarseDomain U K New)ᶜ (paths k))
variable (hA:∀i,Ar.isle i=endBoundary U K i)
variable (D:PhysicalHoles U K) (H:Sys (physicalDomain U K) (physicalF U K) P h)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (hg:ContinuousOn g (Ioo (0:ℝ) 1))
variable (hDisk:∀i:Fin q,i∉Old→∃E:ℂ≃ₜℂ,E ''closedBall 0 1=K i)
variable (V:Set ℂ)(hV:coarseDomain U K Old⊆V)(hL:γ 0∈V)(hR:γ 1∈V)

include C v Old New hSub h0 hN j S hγ hPr hPath hProper hA D H Ex hg hDisk hV hL hR in
/-- Exact fixed-end raw Conc in the *original* old exterior. The
positive smoothing obstacles for the new labels are used only as
the actual finite bridging disks. All finer paths remain the same
input record, including peripheral ones. -/
theorem actual_nested_fixed_conc:
    ∃b:C(I₀,ℂ),Conc (⋃u∈New\Old,K u) (List.ofFn (fun i:Fin S.size=>paths (S.ix i))) b∧Fixed V γ b:=by
  have hLabels(k:Fin C.W.n)(hk:k.castSucc∈V₁\V₀):C.W.src k∈New\Old:=by
    change vertex C v k.castSucc∈New∧vertex C v k.castSucc∉Old at hk
    simpa only[vertex_castSucc,Set.mem_sdiff] using hk
  exact actual_partitioned_subdivision_conc_fixed C Old New
    (vertexSubset C v Old New hSub) h00 hNN j S
    hLabels γ paths hγ hPr hPath hProper hA D H Ex hg hDisk V hV hL hR
end GeneralMultibrot.ActualPrimitiveNestedPhysicalConc
