/- Actual Phase A finite physical bushes: one central width upper
bound separates every physical flower and produces disjoint ordinary
equipotential collars for the genuine states. No geometry of an
abstract or straightened substitute is assumed. -/
module
public import GeneralMultibrot.ActualBoundedFunnelFamily
public import GeneralMultibrot.ActualGRAllPhasePeripheralWidth
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseAFlowerAnnulus GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAGlobalStarWidths GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualGRAllPhasePeripheralWidth
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_PhaseA_uniform_bush_metric_collars {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))
    (O:ReturnGeom Lold)(G:ReturnGeom Lnew)
    (S₀:CellSystem hd c 1 Lold X)
    (N:CellSystem hd c 1 Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)
    {ι:Type}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys (flowerComplement Lnew 1) F P h)
    (idx:Fin p→ι)(hIdx:Injective idx)
    {φ θ:Fin p→ℂ→ℂ}
    (E:∀i:Fin p,ExteriorPair (actualFlower Lnew i) (φ i) (θ i))
    (A:∀i:Fin p,UniversalEnd (flowerComplement Lnew 1) (𝓝ˢ (actualFlower Lnew i))
      (θ i) (P (idx i)) (h (idx i)))
    {B:ℝ}(hB:0<B)(hC:(h (idx ⟨p-1,by have:=hy.1;omega⟩))⁻¹≤B)
    {L:ℝ}(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    let ε:=Real.exp (-(32*π*L^2/(1/(4*B))+1))
    ∃D:Fin p→Set ℂ,
      (∀i,TauCeti.IsJordanDomain (D i)∧D i=actualFlower Lnew i∪P (idx i) '' S (1/(4*B))∧
        (actualFlower Lnew i∪φ i '' {w:ℂ|1<‖w‖ ∧ ‖w‖<1+ε})⊆D i∧
        (∀z∈actualFlower Lnew i,∀t∈actualFlower Lnew i,∀w∉D i,dist z t*ε≤dist z w))∧
      Pairwise (Disjoint on D):=by
  have hGeo:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) Lold Lnew O G S₀ N hSub
  have hFull:=actual_state_next_flower_full hd hq hc hy Lold Lnew O G S₀ N hSub
  have hW:=actual_PhaseA_all_widths_le_last hd hq hc hy Lold Lnew O G S₀ N hSub A
  have hY:∀i:Fin p,flowerComplement Lnew 1⊆(actualFlower Lnew i)ᶜ:=by
    intro i z hz hzi
    exact hz.2 (mem_iUnion.mpr ⟨i,hzi⟩)
  have hLo:∀i:Fin p,1/(4*B)<h (idx i)/2:=by
    intro i
    have hp:=H.pos (idx i)
    have hU: (h (idx i))⁻¹≤B:=(hW i).trans hC
    have hMul:1≤B*h (idx i):=(div_le_iff₀ hp).1 (by rwa [one_div])
    apply (div_lt_iff₀ (by positivity : 0<4*B)).2
    nlinarith
  exact actual_sys_disjoint_uniform_collars H idx hIdx (fun i=>(hGeo i).1)
    (fun i=>(hGeo i).2.1) (fun i=>(hFull i).1) (fun i=>(hFull i).2)
    (fun i j hij=>(S₀.disjoint hij).mono (hGeo i).2.2.2.2.2.2 (hGeo j).2.2.2.2.2.2)
    hY E A (by positivity) hLo hL0 hL

end GeneralMultibrot.ActualCircleEnergySeparation
