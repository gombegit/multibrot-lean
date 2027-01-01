/- Realize chosen filled parent pair directly in the true Phase A
flower complement and its full period-p preimage. The filled-end
charts, degree-d marked return and nested inclusion are all derived
from the actual annular projection and actual periodic flower family. -/
module
public import GeneralMultibrot.ActualCrossPhaseBasedInverseFineCycle
public import GeneralMultibrot.ActualPeriodicAnchorRotate
public import GeneralMultibrot.ActualPhaseAFullAccessAxesCycle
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
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.CanonicalCoreArea
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_phase_A_cross_phase_based_inverse {d p q r:ℕ}(hd:2≤d)(hq:2≤q)(hr:2≤r)
    {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (L:LittleReturn d c p)(M:LittleReturn d c (p*q))(Lnext:LittleReturn d c ((p*q)*r))
    (gL:ReturnGeom L)(gM:ReturnGeom M)(gNext:ReturnGeom Lnext)
    (St:CellSystem hd c 1 L X)
    (N:CellSystem hd c 1 M (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill M⊆littleFill L)
    {y₂:ℂ}(hyN:ExactPeriodicPoint d c y₂ (p*q))
    (Nnext:CellSystem hd c 1 Lnext ((X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))∪
      range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] y₂)))
    (hSubNext:littleFill Lnext⊆littleFill M)
    (t:ℕ)(i:Fin p):
    let f:=criticalIter d c
    let i':=((finRotate p:Fin p→Fin p)^[t]) i
    let Y:=flowerComplement M 1
    ∀(B₀:FilledEnd Y (actualFlower M i))(B₁:FilledEnd Y (actualFlower M i'))
      {b₀ b₁:ℂ}(D₀:DiskCoordinates B₀.D b₀)(D₁:DiskCoordinates B₁.D b₁)
      {p₀ p₁:ℂ→ℂ}
      (hp₀:Univ (physicalDomain (ball (0:ℂ) 1) (fun j:Fin q=>D₀.ψ '' (B₀.H '' actualFlower Lnext (childPhase i j)))) p₀)
      (hp₁:Univ (physicalDomain (ball (0:ℂ) 1) (fun j:Fin q=>D₁.ψ '' (B₁.H '' actualFlower Lnext (childPhase i' j)))) p₁)
      (hp₀a:p₀ 0=D₀.ψ (B₀.H (f^[i.val] N.y)))(hp₁a:p₁ 0=D₁.ψ (B₁.H (f^[i'.val] N.y))),
      ∃G:ℂ→ℂ,DifferentiableOn ℂ G (ball 0 1)∧MapsTo G (ball 0 1) (ball 0 1)∧G 0=0∧
        ∀z∈ball (0:ℂ) 1,f^[t] (B₀.Q (D₀.φ (p₀ (G z))))=B₁.Q (D₁.φ (p₁ z)):=by
  intro f i' Y B₀ B₁ b₀ b₁ D₀ D₁ p₀ p₁ hp₀ hp₁ hp₀a hp₁a
  let V:=(outer d c 1)ᶜ
  let Bset:=actualFlower M
  let b:=fun j:Fin p=>f^[j.val] N.y
  let T:=actualFlower Lnext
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

  have hGeo₂:=actual_state_next_flowers hd hr hc hyN (show (0:ℝ)<1 by norm_num) M Lnext gM gNext N Nnext hSubNext
  have hTc:∀k,IsCompact (T k):=fun k=>(hGeo₂ k).1
  have hTn:∀k,(T k).Nonempty:=fun k=>⟨f^[k.val] Nnext.y,(hGeo₂ k).2.2.1⟩
  have hTK:∀i:Fin p,∀j:Fin q,T (childPhase i j)⊆Bset i:=by
    intro i j z hz
    exact mem_iUnion.2 ⟨j,(hGeo₂ (childPhase i j)).2.2.2.1 hz⟩
  let i₀:Fin p:=⟨0,hp⟩
  let k₀:Fin (p*q):=⟨0,hpq⟩
  have hcB:c∈Bset i₀:=by
    refine mem_iUnion.2 ⟨⟨0,by omega⟩,?_⟩
    change c∈f^[(0:ℕ)*p+(0:ℕ)+1] '' littleFill M
    simp only[zero_mul,zero_add,iterate_one]
    exact ⟨0,gM.zero,criticalIter_zero (by omega) c⟩
  have hcT:c∈T k₀:=by
    refine mem_iUnion.2 ⟨⟨0,by omega⟩,?_⟩
    change c∈f^[(0:ℕ)*(p*q)+(0:ℕ)+1] '' littleFill Lnext
    simp only[zero_mul,zero_add,iterate_one]
    exact ⟨0,gNext.zero,criticalIter_zero (by omega) c⟩
  obtain ⟨hAP,_⟩:=actual_next_state_anchor hd hq hy L M St N
  have hPer:f^[p] N.y=N.y:=hAP.periodic.2
  have hFA:f^[t] (b i)=b i':=actual_periodic_anchor_rotate hp hPer t i
  exact actual_cross_phase_based_inverse_fine_cycle hd c (finRotate p) Bset b (fun j=>(hGeo j).2.2.1)
    hBc hConn (fun j=>(hFull j).1) (fun j=>(hFull j).2) hDis
    (actual_flower_forward_rotate M) hcB (actual_finRotate_full_cycle hp)
    hVopen hVb hVc hBV hBack (finRotate (p*q)) T hTK hTc hTn (actual_flower_forward_rotate Lnext) hcT
    t i B₀ B₁ D₀ D₁ hFA hp₀ hp₁ hp₀a hp₁a

end GeneralMultibrot.ActualNormalizedFilledEnd
