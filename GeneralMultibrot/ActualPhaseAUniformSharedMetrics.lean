/- At two consecutive actual marked levels with a central width
bound, construct the common physical ordinary child collars of the
parent half-funnel, the fixed-anchor gap, and child relative diameter
bounds. Constants depend only on degree, bounded relative period
and the given width bound, never on absolute period. -/
module
public import GeneralMultibrot.ActualFunnelSharedChildCollar
public import GeneralMultibrot.ActualPhaseAUniformRoundCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerAnnulus GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualGRAllPhasePeripheralWidth GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000

theorem actual_PhaseA_uniform_shared_metrics {d q bnd:ℕ}(hd:2≤d)(hq:2≤q)(hqb:q≤bnd)
    {B L:ℝ}(hB:0<B)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃δ R₀:ℝ,0<δ∧1<R₀∧∀{p r:ℕ}(hr:2≤r)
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
      (idx₂:Fin (p*q)→ ι₂)(hIdx₂:Injective idx₂)
      {φ₂ θ₂:Fin (p*q)→ ℂ→ ℂ}(E₂:∀i,ExteriorPair (actualFlower Lnext i) (φ₂ i) (θ₂ i))
      (A₂:∀i,UniversalEnd (flowerComplement Lnext 1) (𝓝ˢ (actualFlower Lnext i))
        (θ₂ i) (P₂ (idx₂ i)) (h₂ (idx₂ i)))
      (hC₂:(h₂ (idx₂ ⟨p*q-1,by have:=hyN.1;omega⟩))⁻¹≤B),
      ∃D:Fin p→Set ℂ,
        (∀i,TauCeti.IsJordanDomain (D i)∧D i=actualFlower Lmid i∪P₁ (idx₁ i) '' S (1/(4*B)))∧
        Pairwise (Disjoint on D)∧∀i:Fin p,
      let K:=actualFlower Lmid i
      let T:=fun j:Fin q=>actualFlower Lnext (childPhase i j)
      let θ:=fun j:Fin q=>θ₂ (childPhase i j)
      let a:=(criticalIter d c)^[i.val] N.y
      (h₁ (idx₁ i))⁻¹≤B∧1/(4*B)<h₁ (idx₁ i)/2∧
      (∀j,δ*Metric.diam K≤Metric.diam (T j))∧
      (∀j,roundInside (T j) (θ j) R₀⊆D i)∧
      Pairwise (Disjoint on fun j=>roundInside (T j) (θ j) R₀)∧
      (∀j,a∉roundInside (T j) (θ j) R₀):=by
  let y₀:=1/(4*B)
  let η:=Real.exp (-(32*π*L^2/y₀+1))
  let R:=1+η/2
  let ε:=Real.exp (-(2*π*((d:ℝ)*roundEnergyBound (1+η/4) L)+1))
  let C:=max 1 (16*R/ε)
  let t₀:=ε/(64*C^bnd)
  let δ:=min t₀ (t₀^2/R)
  have hη:0<η:=Real.exp_pos _
  have hR:1<R:=by dsimp[R];linarith
  have hε:0<ε:=Real.exp_pos _
  have hC:0<C:=zero_lt_one.trans_le (le_max_left _ _)
  have ht₀:0<t₀:=by dsimp[t₀];positivity
  have hδ:0<δ:=lt_min ht₀ (by positivity)
  obtain ⟨k,t,ρ,hk,hk1,ht,ht1,hρ,hCore⟩:=actual_PhaseA_uniform_round_core hd hq hqb hB hL0 hL
  let S₀:=1+Real.exp (-(2*π*(16*L^2*y₀⁻¹)+1))
  let R₀:=min S₀ ρ
  have hS₀:1<S₀:=by dsimp[S₀];linarith [Real.exp_pos (-(2*π*(16*L^2*y₀⁻¹)+1))]
  refine ⟨δ,R₀,hδ,lt_min hS₀ hρ,?_⟩
  intro p r hr c y hc hy X Lold Lmid Lnext O G Gnext St N hSub y₂ hyN Nnext hSubNext
    ι F₁ P₁ h₁ H₁ idx₁ hIdx₁ φ₁ θ₁ E₁ A₁ hC₁
    ι₂ F₂ P₂ h₂ H₂ idx₂ hIdx₂ φ₂ θ₂ E₂ A₂ hC₂
  have hGeo:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) Lold Lmid O G St N hSub
  have hFull:=actual_state_next_flower_full hd hq hc hy Lold Lmid O G St N hSub
  have hGeo₂:=actual_state_next_flowers hd hr hc hyN (show (0:ℝ)<1 by norm_num) Lmid Lnext G Gnext N Nnext hSubNext
  have hFull₂:=actual_state_next_flower_full hd hr hc hyN Lmid Lnext G Gnext N Nnext hSubNext
  have hW₁:=actual_PhaseA_all_widths_le_last hd hq hc hy Lold Lmid O G St N hSub A₁
  have hW₂:=actual_PhaseA_all_widths_le_last hd hr hc hyN Lmid Lnext G Gnext N Nnext hSubNext A₂
  have hInv₁:∀i,(h₁ (idx₁ i))⁻¹≤B:=fun i=>(hW₁ i).trans hC₁
  have hInv₂:∀i,(h₂ (idx₂ i))⁻¹≤B:=fun i=>(hW₂ i).trans hC₂
  have hy₀:0<y₀:=by dsimp[y₀];positivity
  have hLow₁:∀i,y₀<h₁ (idx₁ i)/2:=by
    intro i;have hp:=H₁.pos (idx₁ i)
    have hMul:1≤B*h₁ (idx₁ i):=(div_le_iff₀ hp).1 (by simpa only[one_div] using hInv₁ i)
    change 1/(4*B)<_
    apply (div_lt_iff₀ (by positivity:0<4*B)).2;nlinarith
  have hLow₂:∀i,y₀<h₂ (idx₂ i)/2:=by
    intro i;have hp:=H₂.pos (idx₂ i)
    have hMul:1≤B*h₂ (idx₂ i):=(div_le_iff₀ hp).1 (by simpa only[one_div] using hInv₂ i)
    change 1/(4*B)<_
    apply (div_lt_iff₀ (by positivity:0<4*B)).2;nlinarith
  obtain ⟨D₁,hD₁,hDis₁⟩:=actual_PhaseA_uniform_bush_metric_collars hd hq hc hy Lold Lmid O G St N hSub
    H₁ idx₁ hIdx₁ E₁ A₁ hB hC₁ hL0 hL
  obtain ⟨D₂,hD₂,hDis₂⟩:=actual_PhaseA_uniform_bush_metric_collars hd hr hc hyN Lmid Lnext G Gnext N Nnext hSubNext
    H₂ idx₂ hIdx₂ E₂ A₂ hB hC₂ hL0 hL
  refine ⟨D₁,fun i=>⟨(hD₁ i).1,(hD₁ i).2.1⟩,hDis₁,?_⟩
  intro i K T θ a
  have hReturn:=actual_PhaseA_metric_return_neighborhood hd hq hc hy Lold Lmid O G St N hSub
    H₁ idx₁ hIdx₁ E₁ A₁ hB hC₁ hL0 hL i
  let V:=roundInside K (θ₁ i) R
  let U:=connectedComponentIn (((criticalIter d c)^[p])⁻¹'V) a
  have hDia:∀j:Fin q,δ*Metric.diam K≤Metric.diam (T j):=by
    intro j
    have H:=actual_PhaseA_child_diameter_lower hd (show 0<q by omega) hr hqb hc hyN Lmid Lnext
      G Gnext N Nnext hSubNext (childPhase i j) (U:=U) (ε:=ε) (R:=R)
    dsimp only at H
    have he:(⟨(childPhase i j).val%p,by exact Nat.mod_lt _ (by have:=i.isLt;omega)⟩:Fin p)=i:=
      Fin.ext (childPhase_mod_parent i j)
    rw[he] at H
    exact H hε (zero_lt_one.trans hR) (hGeo i).1.isBounded (hFull i).2
      (hGeo i).2.2.2.2.2.1 hReturn.2.2.1 hReturn.2.2.2
  have hTK(j:Fin q):T j⊆K:=fun z hz=>mem_iUnion.2 ⟨j,(hGeo₂ (childPhase i j)).2.2.2.1 hz⟩
  have hShared(j:Fin q):roundInside (T j) (θ j) R₀⊆D₁ i∩D₂ (childPhase i j):=by
    have H:=actual_funnel_shared_child_collar H₁ (idx₁ i) H₂ (idx₂ (childPhase i j))
      (hGeo i).1 (hGeo i).2.1 (hFull i).1 (hFull i).2
      (hGeo₂ (childPhase i j)).1 (hGeo₂ (childPhase i j)).2.1 (hFull₂ (childPhase i j)).1 (hFull₂ (childPhase i j)).2
      (hTK j) (fun z hz hzK=>hz.2 (mem_iUnion.2 ⟨i,hzK⟩))
      (fun z hz hzT=>hz.2 (mem_iUnion.2 ⟨childPhase i j,hzT⟩))
      (E₁ i) (E₂ (childPhase i j)) (A₁ i) (A₂ (childPhase i j)) hy₀ (hLow₁ i) (hLow₂ (childPhase i j))
      (hD₁ i).1 (hD₂ (childPhase i j)).1 (hD₁ i).2.1 (hD₂ (childPhase i j)).2.1 hL0 hL
    apply subset_trans ?_ H
    intro z hz
    rcases hz with hz|hz
    · exact Or.inl hz
    · exact Or.inr ⟨hz.1,hz.2.trans_le (min_le_left _ _)⟩
  obtain ⟨z,hz,C₁,C₂,haCore,_⟩:=hCore hr hc hy Lold Lmid Lnext O G Gnext St N hSub hyN
    Nnext hSubNext H₁ idx₁ hIdx₁ E₁ A₁ hC₁ H₂ idx₂ hIdx₂ E₂ A₂ hC₂ i
  have haOff(j:Fin q):a∉roundInside (T j) (θ j) R₀:=by
    intro h
    apply haCore.2 (mem_iUnion.2 ⟨j,?_⟩)
    rcases h with hj|hj
    · exact (actual_closed_ordinary_disk (hGeo₂ (childPhase i j)).1 (hGeo₂ (childPhase i j)).2.1
        (hFull₂ (childPhase i j)).2.nonempty (E₂ (childPhase i j)) hρ).2.2 hj
    · change ordinaryNorm (T j) (θ j) a≤ρ
      rw[ordinaryNorm,if_neg hj.1]
      exact hj.2.le.trans (min_le_right _ _)
  exact ⟨hInv₁ i,hLow₁ i,hDia,fun j=>subset_inter_iff.mp (hShared j) |>.1,
    fun j k hne=>(hDis₂ (fun h=>hne (childPhase_injective i h))).mono
      (subset_inter_iff.mp (hShared j) |>.2) (subset_inter_iff.mp (hShared k) |>.2),haOff⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
