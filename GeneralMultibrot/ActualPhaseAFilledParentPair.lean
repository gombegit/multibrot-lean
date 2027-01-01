/- Realize chosen filled parent pair directly in the true Phase A
flower complement and its full period-p preimage. The filled-end
charts, degree-d marked return and nested inclusion are all derived
from the actual annular projection and actual periodic flower family. -/
module
public import GeneralMultibrot.ActualChosenFilledParentPair
public import GeneralMultibrot.ActualFilledEndFromMarked
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree
public import GeneralMultibrot.ActualPhaseAGlobalStarWidths
public import GeneralMultibrot.UnboundedEquipotentialRiemann
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerAnnulus GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualFineIslandReturnDegree
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedEquipotentialRiemann GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_phase_A_filled_parent_pair {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (L:LittleReturn d c p)(M:LittleReturn d c (p*q))(gL:ReturnGeom L)(gM:ReturnGeom M)
    (St:CellSystem hd c 1 L X)
    (N:CellSystem hd c 1 M (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill M⊆littleFill L)
    (i:Fin p){φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair (actualFlower M i) φ θ)
    (U:UniversalEnd (flowerComplement M 1) (𝓝ˢ (actualFlower M i)) θ P h):
    let f:=criticalIter d c
    let K':=actualFlower M i
    let a:=f^[i.val] N.y
    let F:=f^[p]
    let K:=connectedComponentIn (F⁻¹'K') a
    let Y:=flowerComplement M 1
    ∃ B:FilledEnd Y K',B.φ=φ∧B.θ=θ∧B.P=P∧B.h=h∧
      ∃ A:FilledEnd (F⁻¹'Y) K,Nonempty (MarkedReturn A B F d)∧Nonempty (NestedInclusion A B)∧K'⊆K:=by
  intro f K' a F K Y
  let V:=(outer d c 1)ᶜ
  let Bset:=actualFlower M
  let b:=fun j:Fin p=>f^[j.val] N.y
  have hp:0<p:=hy.1
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  have hGeo:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) L M gL gM St N hSub
  have hFull:=actual_state_next_flower_full hd hq hc hy L M gL gM St N hSub
  have hBc:∀j,IsCompact (Bset j):=fun j=>(hGeo j).1
  have hConn:∀j,IsConnected (Bset j):=fun j=>⟨⟨b j,(hGeo j).2.2.1⟩,(hGeo j).2.1⟩
  have hBglob:∀j,Bset j⊆filledJuliaSet d c:=by
    have hGlob:littleFill M⊆filledJuliaSet d c:=fun z hz=>
      littleCycle_subset_filled hpq M (mem_littleCycle.2 ⟨0,hpq,z,hz,by simp⟩)
    have hMap:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
      intro z hz
      change z∈f⁻¹'filledJuliaSet d c
      exact (preimage_filledJuliaSet hd c).symm ▸ hz
    intro j z hz
    obtain ⟨k,w,hw,rfl⟩:=mem_iUnion.1 hz
    exact (hMap.iterate _) (hGlob hw)
  have hVE:V={z:ℂ|greenPotential d c z<1}:=by ext z;simp[V,outer]
  have hVprop:=actual_green_sublevel_properties hd hc.1 (show (0:ℝ)<1 by norm_num)
  have hVopen:IsOpen V:=hVE.symm ▸ hVprop.1
  have hVb:IsBounded V:=hVE.symm ▸ hVprop.2.2
  have hVc:IsPreconnected V:=hVE.symm ▸ hVprop.2.1.isPathConnected.isConnected.isPreconnected
  have hBV:∀j,Bset j⊆V:=by
    intro j z hz
    rw[hVE,mem_setOf_eq,greenPotential_zero_of_mem_filled hd (hBglob j hz)]
    norm_num
  have hBack:f⁻¹'V⊆V:=by
    intro z hz
    have hh:greenPotential d c (f z)<1:=by simpa [V,outer] using hz
    rw[greenPotential_step d hd] at hh
    have hD:(1:ℝ)≤d:=by exact_mod_cast (show 1≤d by omega)
    have hG:=greenPotential_nonneg d hd c z
    have ht:greenPotential d c z<1:=lt_of_le_of_lt (by nlinarith) hh
    simpa[V,outer] using ht
  have hDis:∀j k,j≠k→Disjoint (Bset j) (Bset k):=fun j k hjk=>
    (St.disjoint hjk).mono (hGeo j).2.2.2.2.2.2 (hGeo k).2.2.2.2.2.2
  have hYopen:IsOpen Y:=hVopen.sdiff (isCompact_iUnion hBc).isClosed
  have hYK:Y⊆K'ᶜ:=fun z hz hzK=>hz.2 (mem_iUnion.2 ⟨i,hzK⟩)
  obtain ⟨B,hφ,hθ,hP,hh⟩:=actual_filled_end_from_marked (hBc i) (hConn i).isPreconnected
    (hConn i).nonempty hYopen hYK E U
  let i₀:Fin p:=⟨0,hp⟩
  have hcB:c∈Bset i₀:=by
    refine mem_iUnion.2 ⟨⟨0,by omega⟩,?_⟩
    change c∈f^[(0:ℕ)*p+(0:ℕ)+1] '' littleFill M
    simp only[zero_mul,zero_add,iterate_one]
    exact ⟨0,gM.zero,criticalIter_zero (by omega) c⟩
  obtain ⟨A,hR,hJ,hKK⟩:=actual_chosen_filled_parent_pair hd c (finRotate p) Bset b
    (fun j=>(hGeo j).2.2.1) hBc hConn
    (fun j=>(hFull j).1) (fun j=>(hFull j).2) hDis
    (actual_flower_forward_rotate M) hcB (actual_finRotate_full_cycle hp)
    hVopen hVb hVc hBV hBack i B
  exact ⟨B,hφ,hθ,hP,hh,A,hR,hJ,hKK⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
