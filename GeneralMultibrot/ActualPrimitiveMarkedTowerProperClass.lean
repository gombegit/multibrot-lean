/- Concrete intended primitive upper Kahn class-transfer endpoint.
From the literal coherent marked pair T,M and true old/fine center
disk partitions, derive the adjacent inverse PHom of the same
physical tested path and exact retention of each old index. No
assumed class equivalence, no assumption of properness of T.htp.
Reconstructed source: final isolated kernel verification pending. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput
public import GeneralMultibrot.ActualPrimitiveAdjacentProperClass
@[expose] public section
noncomputable section
open Set Topology Function Metric
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveCoherentMarkTower
open GeneralMultibrot.ActualPrimitiveAdjacentTowerData
open GeneralMultibrot.ActualPrimitiveInverseOrdinaryHomotopy
open GeneralMultibrot.ActualPrimitiveAdjacentEndInput
open GeneralMultibrot.ActualPrimitiveMarkedTowerEndInput
open GeneralMultibrot.ActualPrimitiveAdjacentProperClass
namespace GeneralMultibrot.ActualPrimitiveMarkedTowerProperClass
set_option maxHeartbeats 4800000
variable {d:ℕ}{F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable (T:Tower d F G Kᶜ Lᶜ)(M:MarkedParts F G K L P Q)
variable (hMatch:∀t z,z∈lev F K t→M.h t z=GeneralMultibrot.ActualPrimitiveCoherentRootStep.extend (T.H t) z)
variable (n:ℕ)(hn:2≤(P.P n).n)
variable (E:Fin (P.P n).n→ℂ≃ₜℂ)(E':Fin (P.P (n+1)).n→ℂ≃ₜℂ)
variable (hE:∀i,(P.P n).E i=disk E i)(hE':∀i,(P.P (n+1)).E i=disk E' i)
variable (B:Fin (P.P n).n→ℝ)(hB:∀k,1<B k)(hDis:Pairwise (Disjoint on broad E B))
variable (β:J→lev G L (n+1))(hβ:Continuous β)
variable (j₀ j₁:Fin (Q.P n).n)
variable (hNear0:Near (fun t=>(β t:ℂ)) ((Q.P n).E j₀))
variable (hNear1:Near (fun t=>(β (revJ t):ℂ)) ((Q.P n).E j₁))

def invCoarse(t:J):ext E:=⟨M.k n (β t),by
  rw [←actual_center_ext_eq n E hE]
  exact totalHomeo_maps (M.H n).symm (actual_old_level_sub Q n (β t).property)⟩
def invFine(t:J):ext E:=⟨M.k (n+1) (β t),by
  rw [←actual_center_ext_eq n E hE]
  exact actual_old_level_sub P n (totalHomeo_maps (M.H (n+1)).symm (β t).property)⟩

include hE in
theorem actual_same_old_target_index(j:Fin (Q.P n).n)
    (he:(P.P (n+1)).E (fineLabel M n j)=disk E (oldLabel M n j)):
    fineLabel M n j=P.old n (oldLabel M n j):=by
  by_contra hne
  have hd:Disjoint ((P.P (n+1)).E (fineLabel M n j))
      ((P.P (n+1)).E (P.old n (oldLabel M n j))):=(P.P (n+1)).disj hne
  have hEq:(P.P (n+1)).E (P.old n (oldLabel M n j))=
      (P.P (n+1)).E (fineLabel M n j):=by
    rw [P.old_eq n _,hE,he]
  obtain ⟨z,hz⟩:=(P.P (n+1)).nonempty (fineLabel M n j)
  exact disjoint_left.1 hd hz (hEq.symm ▸ hz)

include hMatch hn hE' hB hDis hβ hNear0 hNear1 in
theorem actual_marked_tower_adjacent_proper_class:
    fineLabel M n j₀=P.old n (oldLabel M n j₀)∧
    fineLabel M n j₁=P.old n (oldLabel M n j₁)∧
    PHom (invCoarse M n E hE β) (invFine M n E hE β):=by
  let w:J→ℂ:=fun t=>(β t:ℂ)
  have hw:∀t,w t∈lev G L (n+1):=fun t=>(β t).property
  have hwc:Continuous w:=continuous_subtype_val.comp hβ
  have hX:=actual_old_level_sub Q n
  have hY:=actual_center_ext_eq n E hE
  obtain ⟨A,hAc,h0,h1,hA⟩:=actual_inverse_homotopy_of_tower T M hMatch n
  have hA':MapsTo A (Icc 0 1 ×ˢlev G L (n+1)) (ext E):=by simpa only [hY] using hA
  have hf₀c:ContinuousOn (M.k n) (lev G L (n+1)):=
    (totalHomeo_continuousOn (M.H n).symm).mono hX
  have hf₁c:ContinuousOn (M.k (n+1)) (lev G L (n+1)):=
    totalHomeo_continuousOn (M.H (n+1)).symm
  have hg₀:ContinuousOn (M.h n) (ext E):=hY ▸ totalHomeo_continuousOn (M.H n)
  have hgMap:MapsTo (M.h n) (ext E) (lev G L n):=hY ▸ totalHomeo_maps (M.H n)
  have hgInv:∀z∈lev G L n,M.h n (M.k n z)=z:=by
    intro z hz
    simpa only [MarkedParts.h,MarkedParts.k,Homeomorph.symm_symm] using totalHomeo_left (M.H n).symm hz
  obtain ⟨A₀,hA₀,hAF⟩:=actual_old_marked_end_input M n E E' hE hE' j₀ w hNear0
  obtain ⟨A₁,hA₁,hBF⟩:=actual_old_marked_end_input M n E E' hE hE' j₁ (fun t=>w (revJ t)) hNear1
  have hConn:∀i,IsPreconnected (disk E i):=fun i=>hE i ▸ (P.P n).connected i
  have hFull:∀i,IsPreconnected (disk E i)ᶜ:=fun i=>hE i ▸ (P.P n).full i
  have hNon:∀i,(disk E i).Nontrivial:=fun i=>hE i ▸ (P.P n).nontriv i
  obtain ⟨he0,he1,hPr⟩:=actual_adjacent_proper_class hn E B hB hDis hConn hFull hNon
    hX hAc hA' h0 h1 hf₀c hf₁c hg₀ hgMap hgInv w hw hwc A₀ A₁
  exact ⟨actual_same_old_target_index M n E hE j₀ (hAF.symm.trans he0),
    actual_same_old_target_index M n E hE j₁ (hBF.symm.trans he1),hPr⟩

end GeneralMultibrot.ActualPrimitiveMarkedTowerProperClass
#print axioms GeneralMultibrot.ActualPrimitiveMarkedTowerProperClass.actual_marked_tower_adjacent_proper_class
