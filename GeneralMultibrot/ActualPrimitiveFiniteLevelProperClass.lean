/- Exact arbitrary-generation marked class comparison. Each successive
fine inverse is compared with its genuine adjacent coarse inverse;
only actual old retained endpoint disks permit projection of the proper
homotopy into the original old exterior. This gives the whole-block
class directly, irrespective of how many intermediate cuts occur. -/
module
public import GeneralMultibrot.ActualPrimitiveOldLevelRetention
public import GeneralMultibrot.ActualPrimitivePHomRetainedFilling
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
open GeneralMultibrot.ActualPrimitiveMarkedTowerProperClass
open GeneralMultibrot.ActualPrimitiveDetouredTowerClass
open GeneralMultibrot.ActualPrimitiveTowerFilledLabels
open GeneralMultibrot.ActualPrimitiveOldLevelRetention
open GeneralMultibrot.ActualPrimitivePHomRetainedFilling
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.ActualPrimitiveMappedRawBlock (actual_norm_end_of_approach)
open GeneralMultibrot.ActualPrimitiveAttachedClassRecovery (actual_proper_open_tail)
namespace GeneralMultibrot.ActualPrimitiveFiniteLevelProperClass
set_option maxHeartbeats 7000000
variable {d:ℕ}{F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (T:Tower d F G Kᶜ Lᶜ)(M:MarkedParts F G K L P Q)
variable (hMatch:∀t z,z∈lev F K t→M.h t z=GeneralMultibrot.ActualPrimitiveCoherentRootStep.extend (T.H t) z)
variable (n m:ℕ)
variable (E:∀t:ℕ,Fin (P.P t).n→ℂ≃ₜℂ)(hE:∀t≤n+m,∀i,(P.P t).E i=disk (E t) i)
variable (B:∀t:ℕ,Fin (P.P t).n→ℝ)
variable (hB:∀t≤n+m,∀k,1<B t k)(hD:∀t≤n+m,Pairwise (Disjoint on broad (E t) (B t)))
variable (hn:∀j≤m,2≤(P.P (n+j)).n)
variable (β:J→lev G L (n+m))(hβ:Continuous β)
variable (j₀ j₁:Fin (Q.P n).n)
variable (hNear0:Near (fun t=>(β t:ℂ)) ((Q.P n).E j₀))
variable (hNear1:Near (fun t=>(β (revJ t):ℂ)) ((Q.P n).E j₁))

include hE in
/-- Only the two finite-level chart identities are used. -/
theorem bounded_center_core_mono {a b:ℕ}(hab:a≤b)(hb:b≤n+m):
    (⋃i,disk (E a) i)⊆⋃i,disk (E b) i:=by
  have ea:core F K a=⋃i,disk (E a) i:=(P.P a).actual_whole_union.trans (iUnion_congr (hE a (hab.trans hb)))
  have eb:core F K b=⋃i,disk (E b) i:=(P.P b).actual_whole_union.trans (iUnion_congr (hE b hb))
  rw[←ea,←eb];exact core_mono P hab
include hE in
theorem bounded_older_disk_eq(j:ℕ)(hj:j≤m)(i:Fin (P.P n).n):
    disk (E (n+j)) (olderAt P n j i)=disk (E n) i:=by
  rw[←hE (n+j) (by omega),olderAt_eq,hE n (by omega)]

def atLevel(j:ℕ)(hj:j≤m):J→lev G L (n+j):=fun t=>⟨β t,level_anti Q (Nat.add_le_add_left hj n) (β t).property⟩
include hβ in
theorem atLevel_cont(j:ℕ)(hj:j≤m):Continuous (atLevel (Q:=Q) n m β j hj):=(continuous_subtype_val.comp hβ).subtype_mk _
theorem atLevel_near(j:ℕ)(hj:j≤m)(i:Fin (Q.P n).n)(hN:Near (fun t=>(β t:ℂ)) ((Q.P n).E i)):
    Near (fun t=>(atLevel (Q:=Q) n m β j hj t:ℂ)) ((Q.P (n+j)).E (olderAt Q n j i)):=by rw [olderAt_eq];exact hN
theorem atLevel_near_rev(j:ℕ)(hj:j≤m)(i:Fin (Q.P n).n)(hN:Near (fun t=>(β (revJ t):ℂ)) ((Q.P n).E i)):
    Near (fun t=>(atLevel (Q:=Q) n m β j hj (revJ t):ℂ)) ((Q.P (n+j)).E (olderAt Q n j i)):=by rw [olderAt_eq];exact hN

def widePath(j:ℕ)(hj:j≤m):J→ext (E (n+j)):=inverseMap M (n+j) (E (n+j)) (hE (n+j) (by omega))∘atLevel (Q:=Q) n m β j hj
def oldPath(j:ℕ)(hj:j≤m):J→ext (E n):=
  fill (E (n+j)) (bounded_center_core_mono n m E hE (Nat.le_add_right n j) (by omega))∘widePath M n m E hE β j hj

theorem widePath_value(j:ℕ)(hj:j≤m)(t:J):(widePath M n m E hE β j hj t:ℂ)=M.k (n+j) (β t):=
  inverseMap_value M (n+j) (E (n+j)) (hE (n+j) (by omega)) (atLevel (Q:=Q) n m β j hj t)

include hMatch hB hD hn hβ hNear0 hNear1 in
theorem actual_adjacent_level_data(j:ℕ)(hj:j+1≤m):
    fineLabel M (n+j) (olderAt Q n j j₀)=P.old (n+j) (oldLabel M (n+j) (olderAt Q n j j₀))∧
    fineLabel M (n+j) (olderAt Q n j j₁)=P.old (n+j) (oldLabel M (n+j) (olderAt Q n j j₁))∧
    PHom (widePath M n m E hE β j (by omega))
      (fill (E (n+j+1)) (bounded_center_core_mono n m E hE (Nat.le_succ (n+j)) (by omega))∘widePath M n m E hE β (j+1) hj):=by
  let z:=atLevel (Q:=Q) n m β (j+1) hj
  have hz:Continuous z:=atLevel_cont (Q:=Q) n m β hβ (j+1) hj
  have h0:Near (fun t=>(z t:ℂ)) ((Q.P (n+j)).E (olderAt Q n j j₀)):=by rw [olderAt_eq];exact hNear0
  have h1:Near (fun t=>(z (revJ t):ℂ)) ((Q.P (n+j)).E (olderAt Q n j j₁)):=by rw [olderAt_eq];exact hNear1
  obtain ⟨he₀,he₁,h⟩:=actual_marked_tower_adjacent_proper_class T M hMatch (n+j) (hn j (by omega))
    (E (n+j)) (E (n+j+1)) (hE _ (by omega)) (hE _ (by omega)) (B (n+j)) (hB _ (by omega)) (hD _ (by omega)) z hz
    (olderAt Q n j j₀) (olderAt Q n j j₁) h0 h1
  refine ⟨he₀,he₁,?_⟩
  have hc:invCoarse M (n+j) (E (n+j)) (hE _ (by omega)) z=widePath M n m E hE β j (by omega):=by
    funext t;apply Subtype.ext;symm;exact widePath_value M n m E hE β j _ t
  have hf:invFine M (n+j) (E (n+j)) (hE _ (by omega)) z=fill (E (n+j+1)) (bounded_center_core_mono n m E hE (Nat.le_succ (n+j)) (by omega))∘widePath M n m E hE β (j+1) hj:=by
    funext t;apply Subtype.ext;symm;exact widePath_value M n m E hE β (j+1) hj t
  rwa [hc,hf] at h

include hMatch hE hB hD hn hβ hNear0 hNear1 in
theorem actual_retained_labels_all(j:ℕ)(hj:j≤m):
    oldLabel M (n+j) (olderAt Q n j j₀)=olderAt P n j (oldLabel M n j₀)∧
    oldLabel M (n+j) (olderAt Q n j j₁)=olderAt P n j (oldLabel M n j₁):=by
  induction j with
  |zero=>exact ⟨rfl,rfl⟩
  |succ j ih=>
    obtain ⟨he₀,he₁,_⟩:=actual_adjacent_level_data T M hMatch n m E hE B hB hD hn β hβ j₀ j₁ hNear0 hNear1 j hj
    have hPrev:=ih (by omega)
    exact ⟨he₀.trans (congrArg (P.old (n+j)) hPrev.1),he₁.trans (congrArg (P.old (n+j)) hPrev.2)⟩

include hMatch hB hD hn hβ hNear0 hNear1 in
theorem actual_old_adjacent_PHom(j:ℕ)(hj:j+1≤m):
    PHom (oldPath M n m E hE β j (by omega)) (oldPath M n m E hE β (j+1) hj):=by
  obtain ⟨_,_,h⟩:=actual_adjacent_level_data T M hMatch n m E hE B hB hD hn β hβ j₀ j₁ hNear0 hNear1 j hj
  let u₀:=oldLabel M (n+j) (olderAt Q n j j₀)
  let u₁:=oldLabel M (n+j) (olderAt Q n j j₁)
  let a:=widePath M n m E hE β j (by omega)
  have hRet:=actual_retained_labels_all T M hMatch n m E hE B hB hD hn β hβ j₀ j₁ hNear0 hNear1 j (by omega)
  have hK0:disk (E (n+j)) u₀⊆⋃i,disk (E n) i:=by
    dsimp [u₀];rw [hRet.1,bounded_older_disk_eq n m E hE j (by omega)];exact subset_iUnion _ _
  have hK1:disk (E (n+j)) u₁⊆⋃i,disk (E n) i:=by
    dsimp [u₁];rw [hRet.2,bounded_older_disk_eq n m E hE j (by omega)];exact subset_iUnion _ _
  have hN0:Near (fun t=>(a t:ℂ)) (disk (E (n+j)) u₀):=actual_inverse_mark_near M (n+j) (E (n+j)) (hE _ (by omega))
    (atLevel (Q:=Q) n m β j (by omega)) (olderAt Q n j j₀) (atLevel_near (Q:=Q) n m β j (by omega) j₀ hNear0)
  have hN1:Near (fun t=>(a (revJ t):ℂ)) (disk (E (n+j)) u₁):=actual_inverse_mark_near M (n+j) (E (n+j)) (hE _ (by omega))
    (atLevel (Q:=Q) n m β j (by omega)∘revJ) (olderAt Q n j j₁) (atLevel_near_rev (Q:=Q) n m β j (by omega) j₁ hNear1)
  have hLow:=actual_norm_end_of_approach (E (n+j)) u₀ a hN0
  have hi:=actual_norm_end_of_approach (E (n+j)) u₁ (a∘revJ) hN1
  have hHi:∀ε>0,∃δ>0,∀t:J,1-δ<(t:ℝ)→‖(E (n+j) u₁).symm (a t:ℂ)‖<1+ε:=by
    intro ε hε
    obtain ⟨δ,hδ,hP⟩:=hi ε hε
    refine ⟨δ,hδ,fun t ht=>?_⟩
    have ht':(revJ t:ℝ)<δ:=by change 1-(t:ℝ)<δ;linarith
    have he:revJ (revJ t)=t:=Subtype.ext (by change 1-(1-(t:ℝ))=t;ring)
    have hh:=hP (revJ t) ht'
    change ‖(E (n+j) u₁).symm (a (revJ (revJ t)):ℂ)‖<1+ε at hh
    rwa [he] at hh
  exact actual_fill_preserves_retained_PHom (E (n+j)) (B (n+j))
    (bounded_center_core_mono n m E hE (Nat.le_add_right n j) (by omega)) h u₀ u₁ hK0 hK1 hLow hHi (hB _ (by omega)) (hD _ (by omega))

include hβ hNear0 hNear1 in
theorem atLevel_zero_proper:IsProperMap (atLevel (Q:=Q) n m β 0 (Nat.zero_le m)):=by
  apply actual_proper_open_tail _ (atLevel_cont (Q:=Q) n m β hβ 0 _)
  intro C hC
  let D: Set ℂ:=Subtype.val ''C
  have hDc:IsClosed D:=(hC.image continuous_subtype_val).isClosed
  have hA₀:(Q.P n).E j₀⊆Dᶜ:=by
    intro z hz hD
    obtain ⟨u,hu,rfl⟩:=hD
    exact u.property ((Q.P n).sub _ hz)
  have hA₁:(Q.P n).E j₁⊆Dᶜ:=by
    intro z hz hD
    obtain ⟨u,hu,rfl⟩:=hD
    exact u.property ((Q.P n).sub _ hz)
  obtain ⟨r,hr,hR⟩:=hNear0 _ hDc.isOpen_compl hA₀
  obtain ⟨s,hs,hS⟩:=hNear1 _ hDc.isOpen_compl hA₁
  refine ⟨min r s,lt_min hr hs,fun t ht hC' =>?_⟩
  have he:(β t:ℂ)∈D:=⟨atLevel (Q:=Q) n m β 0 _ t,hC',rfl⟩
  rcases ht with ht|ht
  · exact hR t (ht.trans_le (min_le_left _ _)) he
  · have ht':(revJ t:ℝ)<s:=by change 1-(t:ℝ)<s;have:=min_le_right r s;linarith
    have he':revJ (revJ t)=t:=Subtype.ext (by change 1-(1-(t:ℝ))=t;ring)
    have hZ:=hS (revJ t) ht'
    change (β (revJ (revJ t)):ℂ)∈Dᶜ at hZ
    rw [he'] at hZ;exact hZ he

include hMatch hB hD hn hβ hNear0 hNear1 in
theorem actual_all_level_proper_class(j:ℕ)(hj:j≤m):PHom (oldPath M n m E hE β 0 (Nat.zero_le m)) (oldPath M n m E hE β j hj):=by
  induction j with
  |zero=>
    have hp:IsProperMap (oldPath M n m E hE β 0 (Nat.zero_le m)):=by
      have he:oldPath M n m E hE β 0 (Nat.zero_le m)=widePath M n m E hE β 0 (Nat.zero_le m):=by funext t;apply Subtype.ext;rfl
      rw [he]
      exact (inverseMap M n (E n) (hE n (by omega))).isProperMap.comp (atLevel_zero_proper n m β hβ j₀ j₁ hNear0 hNear1)
    exact phom_refl hp
  |succ j ih=>exact phom_trans (ih (by omega)) (actual_old_adjacent_PHom T M hMatch n m E hE B hB hD hn β hβ j₀ j₁ hNear0 hNear1 j hj)
end GeneralMultibrot.ActualPrimitiveFiniteLevelProperClass
#print axioms GeneralMultibrot.ActualPrimitiveFiniteLevelProperClass.actual_retained_labels_all
#print axioms GeneralMultibrot.ActualPrimitiveFiniteLevelProperClass.actual_all_level_proper_class
