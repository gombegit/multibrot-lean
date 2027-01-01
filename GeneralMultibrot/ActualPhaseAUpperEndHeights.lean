/- A bounded relative-period pure-satellite state with bounded
peripheral widths has uniformly bounded actual NEXT-level annular
heights as well. The bound uses genuine sibling continua and the
true polynomial return diameter lower estimate, not a period cutoff. -/
module
public import GeneralMultibrot.ActualSysHeightNearSibling
public import GeneralMultibrot.ActualPhaseAUniformRoundCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalHyperbolic
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.ActualGlobalFlowerWidth GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualGRAllPhasePeripheralWidth GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualPrimitiveFixedHeightCollar
namespace GeneralMultibrot.ActualCircleEnergySeparation
set_option maxHeartbeats 3500000

theorem actual_PhaseA_uniform_upper_end_heights {d bnd:ℕ}(hd:2≤d)
    {B L:ℝ}(hB:0<B)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃C:ℝ,0<C∧∀{p q r:ℕ}(hq:2≤q)(hqb:q≤bnd)(hr:2≤r)
      {c y:ℂ}(hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
      (Lold:LittleReturn d c p)(Lmid:LittleReturn d c (p*q))
      (Lnext:LittleReturn d c ((p*q)*r))
      (O:ReturnGeom Lold)(G:ReturnGeom Lmid)(Gnext:ReturnGeom Lnext)
      (St:CellSystem hd c 1 Lold X)
      (N:CellSystem hd c 1 Lmid (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
      (hSub:littleFill Lmid⊆littleFill Lold)
      {y₂:ℂ}(hyN:ExactPeriodicPoint d c y₂ (p*q))
      (Nnext:CellSystem hd c 1 Lnext ((X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y))∪
        range (fun i:Fin (p*q)=>(criticalIter d c)^[i.val] y₂)))
      (hSubNext:littleFill Lnext⊆littleFill Lmid)
      {ι:Type}{F₁:ι→ Filter ℂ}{P₁:ι→ ℂ→ ℂ}{h₁:ι→ ℝ}
      (H₁:Sys (flowerComplement Lmid 1) F₁ P₁ h₁)
      (idx₁:Fin p→ ι)(hIdx₁:Injective idx₁)
      {φ₁ θ₁:Fin p→ ℂ→ ℂ}(E₁:∀i,ExteriorPair (actualFlower Lmid i) (φ₁ i) (θ₁ i))
      (A₁:∀i,UniversalEnd (flowerComplement Lmid 1) (𝓝ˢ (actualFlower Lmid i))
        (θ₁ i) (P₁ (idx₁ i)) (h₁ (idx₁ i)))
      (hC₁:(h₁ (idx₁ ⟨p-1,by have:=hy.1;omega⟩))⁻¹≤B)
      {ι₂:Type}{F₂:ι₂→ Filter ℂ}{P₂:ι₂→ ℂ→ ℂ}{h₂:ι₂→ ℝ}
      (H₂:Sys (flowerComplement Lnext 1) F₂ P₂ h₂)
      (idx₂:Fin (p*q)→ ι₂)
      {φ₂ θ₂:Fin (p*q)→ ℂ→ ℂ}(E₂:∀i,ExteriorPair (actualFlower Lnext i) (φ₂ i) (θ₂ i))
      (A₂:∀i,UniversalEnd (flowerComplement Lnext 1) (𝓝ˢ (actualFlower Lnext i))
        (θ₂ i) (P₂ (idx₂ i)) (h₂ (idx₂ i))),
      ∀j:Fin (p*q),h₂ (idx₂ j)≤C:=by
  let η:=Real.exp (-(32*π*L^2/(1/(4*B))+1))
  let R:=1+η/2
  let r₀:=1+η/4
  let ε:=Real.exp (-(2*π*((d:ℝ)*roundEnergyBound r₀ L)+1))
  let C₀:=max 1 (16*R/ε)
  let t₀:=ε/(64*C₀^bnd)
  let δ:=min t₀ (t₀^2/R)
  have hη:0<η:=Real.exp_pos _
  have hR:1<R:=by dsimp[R];linarith
  have hε:0<ε:=Real.exp_pos _
  have hC₀:0<C₀:=zero_lt_one.trans_le (le_max_left _ _)
  have ht₀:0<t₀:=by dsimp[t₀];positivity
  have hδ:0<δ:=lt_min ht₀ (by positivity)
  let C:ℝ:=64*π*(1/δ+1/2)^2
  refine ⟨C,by dsimp[C];positivity,?_⟩
  intro p q r hq hqb hr c y hc hy X Lold Lmid Lnext O G Gnext St N hSub y₂ hyN Nnext hSubNext
    ι F₁ P₁ h₁ H₁ idx₁ hIdx₁ φ₁ θ₁ E₁ A₁ hC₁ ι₂ F₂ P₂ h₂ H₂ idx₂ φ₂ θ₂ E₂ A₂ j
  have hGeo:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) Lold Lmid O G St N hSub
  have hFull:=actual_state_next_flower_full hd hq hc hy Lold Lmid O G St N hSub
  have hGeo₂:=actual_state_next_flowers hd hr hc hyN (show (0:ℝ)<1 by norm_num) Lmid Lnext G Gnext N Nnext hSubNext
  have hFull₂:=actual_state_next_flower_full hd hr hc hyN Lmid Lnext G Gnext N Nnext hSubNext
  obtain ⟨i,k,rfl⟩:=childPhase_surjective_pair j
  let K:=actualFlower Lmid i
  let Y:=fun j:Fin q=>actualFlower Lnext (childPhase i j)
  let U:=connectedComponentIn (((criticalIter d c)^[p])⁻¹' roundInside K (θ₁ i) R)
    ((criticalIter d c)^[i.val] N.y)
  have hReturn:=actual_PhaseA_metric_return_neighborhood hd hq hc hy Lold Lmid O G St N hSub
    H₁ idx₁ hIdx₁ E₁ A₁ hB hC₁ hL0 hL i
  have hChild:∀j:Fin q,Y j⊆K:=by
    intro j
    have H:=actual_child_flower_parent_inclusion Lmid Lnext (childPhase i j)
      (hGeo₂ (childPhase i j)).2.2.2.1
    have he:(⟨(childPhase i j).val%p,by exact Nat.mod_lt _ (by have:=i.isLt;omega)⟩:Fin p)=i:=
      Fin.ext (childPhase_mod_parent i j)
    rwa [he] at H
  have hDia:δ*Metric.diam K≤Metric.diam (Y k):=by
    have H:=actual_PhaseA_child_diameter_lower hd (show 0<q by omega) hr hqb hc hyN Lmid Lnext
      G Gnext N Nnext hSubNext (childPhase i k) (U:=U) (ε:=ε) (R:=R)
    dsimp only at H
    have he:(⟨(childPhase i k).val%p,by exact Nat.mod_lt _ (by have:=i.isLt;omega)⟩:Fin p)=i:=
      Fin.ext (childPhase_mod_parent i k)
    rw [he] at H
    exact H hε (zero_lt_one.trans hR) (hGeo i).1.isBounded (hFull i).2
      (hGeo i).2.2.2.2.2.1 hReturn.2.2.1 hReturn.2.2.2
  let l:=childSuccessor hq k
  have hkl:k≠l:=fun e=>childSuccessor_ne hq k e.symm
  have hPhaseNe:childPhase i k≠childPhase i l:=fun e=>hkl (childPhase_injective i e)
  obtain ⟨p₀,hp₀⟩:=(hFull₂ (childPhase i l)).2.nonempty
  have hpY:p₀∉Y k:=fun H=>
    disjoint_left.1 ((N.disjoint hPhaseNe).mono (hGeo₂ _).2.2.2.2.2.2 (hGeo₂ _).2.2.2.2.2.2) H hp₀
  have hpS:p₀∉flowerComplement Lnext 1:=fun H=>H.2 (mem_iUnion.2 ⟨childPhase i l,hp₀⟩)
  have hYS:flowerComplement Lnext 1⊆(Y k)ᶜ:=fun z hz H=>hz.2 (mem_iUnion.2 ⟨childPhase i k,H⟩)
  have hNear:∀a∈Y k,dist a p₀≤(1/δ)*Metric.diam (Y k):=by
    intro a ha
    have H:=Metric.dist_le_diam_of_mem (hGeo i).1.isBounded (hChild k ha) (hChild l hp₀)
    exact H.trans (by rw [one_div,mul_comm];exact (le_div_iff₀ hδ).2 (by rw [mul_comm];exact hDia))
  exact actual_sys_height_near_sibling H₂ (idx₂ (childPhase i k))
    (hGeo₂ _).1 (hGeo₂ _).2.1 (hFull₂ _).2 hYS (E₂ _) (A₂ _) hpY hpS (by positivity) hNear

end GeneralMultibrot.ActualCircleEnergySeparation
