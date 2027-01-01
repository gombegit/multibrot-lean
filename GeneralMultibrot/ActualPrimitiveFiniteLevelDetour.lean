/- Arbitrary-level version of the actual attached source detour and
coherent marked inverse comparison. This supplies the whole retained
raw-block class without a chosen sequence of abstract concatenations. -/
module
public import GeneralMultibrot.ActualPrimitiveFiniteLevelProperClass
public import GeneralMultibrot.ActualPrimitiveCenterFilledClass
@[expose] public section
noncomputable section
open Set Function Topology Metric
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveCoherentMarkTower
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveAdjacentEndInput
open GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass
open GeneralMultibrot.ActualPrimitiveOldLevelRetention
open GeneralMultibrot.ActualPrimitiveFiniteLevelProperClass
open GeneralMultibrot.ActualPrimitiveAttachedMiddleDetour
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveBridgeFixedEnds
open GeneralMultibrot.ActualPrimitiveFilledConcGeometry
namespace GeneralMultibrot.ActualPrimitiveFiniteLevelDetour
set_option maxHeartbeats 4500000
variable {d:ℕ}{F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (M:MarkedParts F G K L P Q)
variable (n m:ℕ)
variable (E:∀t:ℕ,Fin (P.P t).n→ℂ≃ₜℂ)(hE:∀t≤n+m,∀i,(P.P t).E i=disk (E t) i)

include hE in
theorem actual_older_core_union:oldCore (E (n+m)) (range (olderAt P n m))=⋃i,disk (E n) i:=by
  ext z;constructor
  · intro hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    obtain ⟨j,hj⟩:=i.property
    exact mem_iUnion.mpr ⟨j,by rw [←bounded_older_disk_eq n m E hE m le_rfl j,hj];exact hi⟩
  · intro hz
    obtain ⟨j,hj⟩:=mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨⟨olderAt P n m j,mem_range_self j⟩,by rw [bounded_older_disk_eq n m E hE m le_rfl];exact hj⟩

variable (T:Tower d F G Kᶜ Lᶜ)
variable (hMatch:∀t z,z∈lev F K t→M.h t z=GeneralMultibrot.ActualPrimitiveCoherentRootStep.extend (T.H t) z)
variable (B:∀t:ℕ,Fin (P.P t).n→ℝ)
variable (hB:∀t≤n+m,∀k,1<B t k)(hD:∀t≤n+m,Pairwise (Disjoint on broad (E t) (B t)))
variable (hn:∀j≤m,2≤(P.P (n+j)).n)
variable (α:J→lev G L n)(hα:IsProperMap α)
variable (γ δ:C(I₀,ℂ))(hRaw:∀u:I₀,(α (middleAt u):ℂ)=γ u)
variable (hδ:∀u:I₀,δ u∈lev G L (n+m))
variable (hTails:∀t:J,(t:ℝ)≤1/3∨2/3≤(t:ℝ)→(α t:ℂ)∈lev G L (n+m))
variable (hFixed:Fixed (lev G L n) γ δ)
variable (j₀ j₁:Fin (Q.P n).n)
variable (hNear0:Near (fun t=>(α t:ℂ)) ((Q.P n).E j₀))
variable (hNear1:Near (fun t=>(α (revJ t):ℂ)) ((Q.P n).E j₁))
include hMatch hB hD hn hα hRaw hδ hTails hFixed hNear0 hNear1 in
theorem actual_detoured_all_levels:
    ∃β:J→lev G L (n+m),IsProperMap β∧
      (∀t:J,(t:ℝ)≤1/3∨2/3≤(t:ℝ)→(β t:ℂ)=α t)∧
      (∀u:I₀,(β (middleAt u):ℂ)=δ u)∧
      Near (fun t=>(β t:ℂ)) ((Q.P n).E j₀)∧
      Near (fun t=>(β (revJ t):ℂ)) ((Q.P n).E j₁)∧
      oldLabel M (n+m) (olderAt Q n m j₀)=olderAt P n m (oldLabel M n j₀)∧
      oldLabel M (n+m) (olderAt Q n m j₁)=olderAt P n m (oldLabel M n j₁)∧
      PHom (inverseMap M n (E n) (hE n (by omega))∘α) (oldPath M n m E hE β m le_rfl):=by
  obtain ⟨H,h0,h1,hL,hR,hH⟩:=hFixed
  have hSub:lev G L (n+m)⊆lev G L n:=level_anti Q (Nat.le_add_right n m)
  obtain ⟨β,hβ,hTail,hMid,hPh⟩:=actual_attached_middle_detour hSub α hα γ δ hRaw hδ hTails H hH h0 h1 hL hR
  have hN0:Near (fun t=>(β t:ℂ)) ((Q.P n).E j₀):=by
    intro V hV hSub
    obtain ⟨ε,hε,hA⟩:=hNear0 V hV hSub
    refine ⟨min ε (1/3),lt_min hε (by norm_num),fun t ht=>?_⟩
    change (β t:ℂ)∈V
    rw [hTail t (Or.inl (ht.le.trans (min_le_right _ _)))]
    exact hA t (ht.trans_le (min_le_left _ _))
  have hN1:Near (fun t=>(β (revJ t):ℂ)) ((Q.P n).E j₁):=by
    intro V hV hSub
    obtain ⟨ε,hε,hA⟩:=hNear1 V hV hSub
    refine ⟨min ε (1/3),lt_min hε (by norm_num),fun t ht=>?_⟩
    have ht':(t:ℝ)≤1/3:=ht.le.trans (min_le_right _ _)
    change (β (revJ t):ℂ)∈V
    rw [hTail (revJ t) (Or.inr (by change (2/3:ℝ)≤1-(t:ℝ);linarith))]
    exact hA t (ht.trans_le (min_le_left _ _))
  obtain ⟨he₀,he₁⟩:=actual_retained_labels_all T M hMatch n m E hE B hB hD hn β hβ.continuous j₀ j₁ hN0 hN1 m le_rfl
  have hAll:=actual_all_level_proper_class T M hMatch n m E hE B hB hD hn β hβ.continuous j₀ j₁ hN0 hN1 m le_rfl
  have hMap:=phom_map_homeo (inverseMap M n (E n) (hE n (by omega))) hPh
  have he:inverseMap M n (E n) (hE n (by omega))∘(ActualPrimitiveAttachedMiddleDetour.inclusion hSub∘β)=oldPath M n m E hE β 0 (Nat.zero_le m):=by
    funext t;apply Subtype.ext
    exact (inverseMap_value M n (E n) (hE n (by omega)) (ActualPrimitiveAttachedMiddleDetour.inclusion hSub (β t))).trans
      (widePath_value M n m E hE β 0 (Nat.zero_le m) t).symm
  rw [he] at hMap
  exact ⟨β,hβ,hTail,hMid,hN0,hN1,he₀,he₁,phom_trans hMap hAll⟩
end GeneralMultibrot.ActualPrimitiveFiniteLevelDetour
#print axioms GeneralMultibrot.ActualPrimitiveFiniteLevelDetour.actual_detoured_all_levels
