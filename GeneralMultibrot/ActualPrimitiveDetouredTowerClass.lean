/- A literal physical source detour through the same finite raw middle
can now be compared with the next marking by the true adjacent inverse
proper homotopy. All end labels follow from the checked coherent tower,
not from an extra class-equivalence hypothesis. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedTowerProperClass
public import GeneralMultibrot.ActualPrimitiveAttachedMiddleDetour
public import GeneralMultibrot.ActualPrimitiveBridgeFixedEnds
@[expose] public section
noncomputable section
open Set Topology Metric Function
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveCoherentMarkTower
open GeneralMultibrot.ActualPrimitiveAdjacentEndInput
open GeneralMultibrot.ActualPrimitiveAdjacentTowerData
open GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput
open GeneralMultibrot.ActualPrimitiveMarkedTowerProperClass
open GeneralMultibrot.ActualPrimitiveAttachedMiddleDetour
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (middleAt)
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveBridgeFixedEnds
namespace GeneralMultibrot.ActualPrimitiveDetouredTowerClass
set_option maxHeartbeats 4200000

theorem phom_map_homeo {X Y:Type}[TopologicalSpace X][TopologicalSpace Y]
    (e:X≃ₜY){a b:J→X}(h:PHom a b):PHom (e∘a) (e∘b):=by
  obtain ⟨H,hH,h0,h1⟩:=h
  exact ⟨e∘H,e.isProperMap.comp hH,fun t=>congrArg e (h0 t),fun t=>congrArg e (h1 t)⟩

variable {d:ℕ}{F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (T:Tower d F G Kᶜ Lᶜ)(M:MarkedParts F G K L P Q)
variable (hMatch:∀t z,z∈lev F K t→M.h t z=GeneralMultibrot.ActualPrimitiveCoherentRootStep.extend (T.H t) z)
variable (n:ℕ)(hn:2≤(P.P n).n)
variable (E:Fin (P.P n).n→ℂ≃ₜℂ)(E':Fin (P.P (n+1)).n→ℂ≃ₜℂ)
variable (hE:∀i,(P.P n).E i=disk E i)(hE':∀i,(P.P (n+1)).E i=disk E' i)
variable (B:Fin (P.P n).n→ℝ)(hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
def inverseMap(n:ℕ)(E:Fin (P.P n).n→ℂ≃ₜℂ)(hE:∀i,(P.P n).E i=disk E i):↥(lev G L n)≃ₜext E:=
  (M.H n).symm.trans (Homeomorph.setCongr (actual_center_ext_eq n E hE))
theorem inverseMap_value(z:↥(lev G L n)):(inverseMap M n E hE z:ℂ)=M.k n z:=by
  symm;exact totalHomeo_apply (M.H n).symm z.property

variable (α:J→lev G L n)(hα:IsProperMap α)
variable (γ δ:C(I₀,ℂ))(hRaw:∀u:I₀,(α (middleAt u):ℂ)=γ u)
variable (hδ:∀u:I₀,δ u∈lev G L (n+1))
variable (hTails:∀t:J,(t:ℝ)≤1/3∨2/3≤(t:ℝ)→(α t:ℂ)∈lev G L (n+1))
variable (hFixed:Fixed (lev G L n) γ δ)
variable (j₀ j₁:Fin (Q.P n).n)
variable (hNear0:Near (fun t=>(α t:ℂ)) ((Q.P n).E j₀))
variable (hNear1:Near (fun t=>(α (revJ t):ℂ)) ((Q.P n).E j₁))

include hn hMatch hE' hB hDis hα hRaw hδ hTails hFixed hNear0 hNear1 in
theorem actual_detoured_tower_class:
    ∃β:J→lev G L (n+1),IsProperMap β∧
      (∀t:J,(t:ℝ)≤1/3∨2/3≤(t:ℝ)→(β t:ℂ)=α t)∧
      (∀u:I₀,(β (middleAt u):ℂ)=δ u)∧
      Near (fun t=>(β t:ℂ)) ((Q.P n).E j₀)∧
      Near (fun t=>(β (revJ t):ℂ)) ((Q.P n).E j₁)∧
      fineLabel M n j₀=P.old n (oldLabel M n j₀)∧
      fineLabel M n j₁=P.old n (oldLabel M n j₁)∧
      PHom (inverseMap M n E hE∘α) (invFine M n E hE β):=by
  obtain ⟨H,h0,h1,hL,hR,hH⟩:=hFixed
  obtain ⟨β,hβ,hTail,hMid,hPh⟩:=actual_attached_middle_detour (actual_old_level_sub Q n)
    α hα γ δ hRaw hδ hTails H hH h0 h1 hL hR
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
  obtain ⟨he₀,he₁,hPh'⟩:=actual_marked_tower_adjacent_proper_class T M hMatch n hn E E' hE hE'
    B hB hDis β hβ.continuous j₀ j₁ hN0 hN1
  have hMap:=phom_map_homeo (inverseMap M n E hE) hPh
  have hEq:inverseMap M n E hE∘ActualPrimitiveAttachedMiddleDetour.inclusion (actual_old_level_sub Q n)∘β=invCoarse M n E hE β:=by
    funext t;apply Subtype.ext
    exact inverseMap_value M n E hE (ActualPrimitiveAttachedMiddleDetour.inclusion (actual_old_level_sub Q n) (β t))
  have hEq':inverseMap M n E hE∘(ActualPrimitiveAttachedMiddleDetour.inclusion (actual_old_level_sub Q n)∘β)=invCoarse M n E hE β:=hEq
  rw [hEq'] at hMap
  exact ⟨β,hβ,hTail,hMid,hN0,hN1,he₀,he₁,phom_trans hMap hPh'⟩
end GeneralMultibrot.ActualPrimitiveDetouredTowerClass
#print axioms GeneralMultibrot.ActualPrimitiveDetouredTowerClass.actual_detoured_tower_class
