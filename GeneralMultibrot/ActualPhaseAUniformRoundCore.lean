/- True bounded-satellite state realization of the local thick-core
contraction. All collars, chart domains, child continua and the
ambient complement are built from the actual orbit, not abstract
marked disks. -/
module
public import GeneralMultibrot.ActualUniformRoundReturnCore
public import GeneralMultibrot.ActualPhaseANormalReturnGeometry
public import GeneralMultibrot.ActualPhaseAChildDiameterLower
public import GeneralMultibrot.ActualPhaseAFixedAnchorGap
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
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_PhaseA_uniform_round_core {d q bnd:ℕ}(hd:2≤d)(hq:2≤q)(hqb:q≤bnd)
    {B L:ℝ}(hB:0<B)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃k t ρ:ℝ,0<k∧k<1∧0<t∧t<1∧1<ρ∧∀{p r:ℕ}(hr:2≤r)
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
      ∀i:Fin p,
      let η:=Real.exp (-(32*π*L^2/(1/(4*B))+1))
      let R:=1+η/2
      let K:=actualFlower Lmid i
      let Y:=fun j:Fin q=>actualFlower Lnext (childPhase i j)
      let F:=((criticalIter d c)^[p])
      let V:=roundInside K (θ₁ i) R
      let a:=((criticalIter d c)^[i.val] N.y)
      let U:=connectedComponentIn (F⁻¹'V) a
      let S:=flowerComplement Lnext 1
      ∃z∈K,∃C₁:DiskCoordinates U z,∃C₂:DiskCoordinates V (F z),
      let Core:=C₁.φ '' ball (0:ℂ) t\⋃j,closedOrdinaryDisk (Y j) (θ₂ (childPhase i j)) ρ
      a∈Core∧Core⊆S∧∀w∈Core,F w∈S→ ∀{P:ℂ→ ℂ}(hP:Univ S P),P 0=w→
        lam S w≤k*‖deriv F w‖*lam S (F w):=by
  let η:=Real.exp (-(32*π*L^2/(1/(4*B))+1))
  let R:=1+η/2
  let r₀:=1+η/4
  let ε:=Real.exp (-(2*π*((d:ℝ)*roundEnergyBound r₀ L)+1))
  let C:=max 1 (16*R/ε)
  let t₀:=ε/(64*C^bnd)
  let δ:=min t₀ (t₀^2/R)
  have hη:0<η:=Real.exp_pos _
  have hR:1<R:=by dsimp[R];linarith
  have hε:0<ε:=Real.exp_pos _
  have hC:0<C:=zero_lt_one.trans_le (le_max_left _ _)
  have ht₀:0<t₀:=by dsimp[t₀];positivity
  have hδ:0<δ:=lt_min ht₀ (by positivity)
  obtain ⟨k,t,ρ,hk,hk1,ht,ht1,hρ,H⟩:=actual_uniform_round_return_core hd hq
    (show 1<1+ε by linarith) hR hR hδ hL0 hL
  refine ⟨k,t,ρ,hk,hk1,ht,ht1,hρ,?_⟩
  intro p r hr c y hc hy X Lold Lmid Lnext O G Gnext St N hSub y₂ hyN Nnext hSubNext
    ι F₁ P₁ h₁ H₁ idx₁ hIdx₁ φ₁ θ₁ E₁ A₁ hC₁
    ι₂ F₂ P₂ h₂ H₂ idx₂ hIdx₂ φ₂ θ₂ E₂ A₂ hC₂ i η' R' K Y F V a U S
  have hGeo:=actual_state_next_flowers hd hq hc hy (show (0:ℝ)<1 by norm_num) Lold Lmid O G St N hSub
  have hFull:=actual_state_next_flower_full hd hq hc hy Lold Lmid O G St N hSub
  have hGeo₂:=actual_state_next_flowers hd hr hc hyN (show (0:ℝ)<1 by norm_num) Lmid Lnext G Gnext N Nnext hSubNext
  have hFull₂:=actual_state_next_flower_full hd hr hc hyN Lmid Lnext G Gnext N Nnext hSubNext
  obtain ⟨D₁,hD₁,hDis₁⟩:=actual_PhaseA_uniform_bush_metric_collars hd hq hc hy Lold Lmid O G St N hSub
    H₁ idx₁ hIdx₁ E₁ A₁ hB hC₁ hL0 hL
  obtain ⟨D₂,hD₂,hDis₂⟩:=actual_PhaseA_uniform_bush_metric_collars hd hr hc hyN Lmid Lnext G Gnext N Nnext hSubNext
    H₂ idx₂ hIdx₂ E₂ A₂ hB hC₂ hL0 hL
  have hKIn:∀i,actualFlower Lmid i⊆D₁ i:=fun i=>subset_union_left.trans (hD₁ i).2.2.1
  have hYIn:∀j,actualFlower Lnext j⊆D₂ j:=fun j=>subset_union_left.trans (hD₂ j).2.2.1
  have hVD:∀i,roundInside (actualFlower Lmid i) (θ₁ i) R⊆D₁ i:=by
    intro i
    rw [actual_round_inside_eq (E₁ i)]
    refine subset_trans (union_subset_union_right _ (image_mono ?_)) (hD₁ i).2.2.1
    intro w hw
    exact ⟨hw.1,hw.2.trans (by change R<1+η;dsimp[R];linarith)⟩
  have hYD:∀j,roundInside (actualFlower Lnext j) (θ₂ j) R⊆D₂ j:=by
    intro j
    rw [actual_round_inside_eq (E₂ j)]
    refine subset_trans (union_subset_union_right _ (image_mono ?_)) (hD₂ j).2.2.1
    intro w hw
    exact ⟨hw.1,hw.2.trans (by change R<1+η;dsimp[R];linarith)⟩
  have hReturn:=actual_PhaseA_metric_return_neighborhood hd hq hc hy Lold Lmid O G St N hSub
    H₁ idx₁ hIdx₁ E₁ A₁ hB hC₁ hL0 hL i
  have hOrdinary:=actual_PhaseA_round_return_neighborhood hd hq hc hy Lold Lmid O G St N hSub
    H₁ idx₁ hIdx₁ E₁ A₁ hB hC₁ hL0 hL i
  have hChild:∀i:Fin p,∀j:Fin q,actualFlower Lnext (childPhase i j)⊆actualFlower Lmid i:=by
    intro i j
    have H:=actual_child_flower_parent_inclusion Lmid Lnext (childPhase i j)
        (hGeo₂ (childPhase i j)).2.2.2.1
    have he:(⟨(childPhase i j).val%p,by exact Nat.mod_lt _ (by have:=i.isLt;omega)⟩:Fin p)=i:=
      Fin.ext (childPhase_mod_parent i j)
    rwa [he] at H
  have hDia:∀j:Fin q,δ*Metric.diam K≤Metric.diam (Y j):=by
    intro j
    have H:=actual_PhaseA_child_diameter_lower hd (show 0<q by omega) hr hqb hc hyN Lmid Lnext
      G Gnext N Nnext hSubNext (childPhase i j) (U:=U) (ε:=ε) (R:=R)
    dsimp only at H
    have he:(⟨(childPhase i j).val%p,by exact Nat.mod_lt _ (by have:=i.isLt;omega)⟩:Fin p)=i:=
      Fin.ext (childPhase_mod_parent i j)
    rw [he] at H
    exact H hε (zero_lt_one.trans hR) (hGeo i).1.isBounded (hFull i).2
      (hGeo i).2.2.2.2.2.1 hReturn.2.2.1 hReturn.2.2.2
  obtain ⟨hFK,hKU,hF,z,hz,C₁,C₂,ω,hω,hPow⟩:=actual_PhaseA_round_return_disk_power hd
    (show 0<q by omega) Lmid G (fun j=>(hD₁ j).1.isBounded) hKIn hDis₁ i (E₁ i)
    (hGeo i).1 (hGeo i).2.1 hR (hVD i) (hGeo i).2.2.1
  have hDOut:V⊆(outer d c 1)ᶜ:=by
    intro w hw
    have H: D₁ i⊆(outer d c 1)ᶜ:=by
      rw [(hD₁ i).2.1]
      apply union_subset
      · exact fun z hz=>by
          intro hOuter
          have hzC:=connectedComponentIn_subset (truncatedCuts d hd c X 1)ᶜ (St.sample i) ((hGeo i).2.2.2.2.2.2 hz)
          exact hzC (Or.inr hOuter)
      · intro z hz
        obtain ⟨v,hv,rfl⟩:=hz
        exact ((H₁.af (idx₁ i)).maps (S_mono (by
          have hb:0<(h₁ (idx₁ i)):=H₁.pos _
          -- bound width from the audited all-phase inequality
          have hW:=actual_PhaseA_all_widths_le_last hd hq hc hy Lold Lmid O G St N hSub A₁ i
          have hInv: (h₁ (idx₁ i))⁻¹≤B:=hW.trans hC₁
          have hMul:1≤B*h₁ (idx₁ i):=(div_le_iff₀ hb).1 (by rwa [one_div])
          apply (div_le_iff₀ (by positivity : 0<4*B)).2
          nlinarith) hv)).1
    exact H (hVD i hw)
  have hSafe:=actual_PhaseA_child_reservoir_safe hd hq (show 0<r by omega) Lnext hChild hKIn hDis₁
    (hVD i) (1:ℝ) (by norm_num) hDOut hF
  have hOpen:=actual_PhaseA_child_reservoir_open hd Lnext (fun j=>(hGeo₂ j).1) 1
  have hInv:=actual_PhaseA_child_reservoir_invariant hd hq (show 0<r by omega) Lnext 1 (by norm_num)
  have hCrit:=actual_PhaseA_child_reservoir_no_critical_values hd hq (show 0<r by omega) Lnext Gnext.zero 1
  have hYS:∀j:Fin q,Y j⊆Sᶜ:=fun j w hw H=>H.2 (mem_iUnion.2 ⟨childPhase i j,hw⟩)
  have hDpair:Pairwise (Disjoint on fun j:Fin q=>D₂ (childPhase i j)):=
    fun j l hne=>hDis₂ (fun h=>hne (childPhase_injective i h))
  let j₀:Fin q:=⟨0,by omega⟩
  have hAvoid:=actual_PhaseA_selected_child_target_no_critical hq (show 0<r by omega)
    Lnext Gnext.zero hYIn hDis₂ i
  obtain ⟨hAnchor,hContraction⟩:=H (hGeo i).1 (hGeo i).2.1 (hFull i).2
    (fun j=>(hGeo₂ (childPhase i j)).1) (fun j=>(hGeo₂ (childPhase i j)).2.1)
    (fun j=>(hFull₂ (childPhase i j)).2) (hChild i) (E₁ i) (fun j=>E₂ (childPhase i j))
    hz C₁ C₂ hω hPow hFK hKU hF hOrdinary (fun j=>hYD _) hDpair hDia hReturn.2.2.2
    hSafe hOpen hInv (fun z _ hz=>hCrit z hz) hYS (childSuccessor_injective hq) (childSuccessor_ne hq)
    (fun j=>actual_phase_child_successor hq (show 0<r by omega) Lnext i j) j₀ hAvoid
  have haK:a∈K:=(hGeo i).2.2.1
  have haFix:F a=a:=by
    obtain ⟨haP,hVal⟩:=actual_next_state_anchor hd hq hy Lold Lmid St N
    exact (exact_periodic_shift haP i.val).periodic.2
  have hCoreSafe:(C₁.φ '' ball (0:ℂ) t\⋃j,closedOrdinaryDisk (Y j) (θ₂ (childPhase i j)) ρ)⊆S:=by
    intro w hw
    apply hSafe
    refine ⟨?_,?_⟩
    · obtain ⟨v,hv,rfl⟩:=hw.1
      exact C₁.φb.mapsTo (ball_subset_ball ht1.le hv)
    · intro H
      obtain ⟨j,hj⟩:=mem_iUnion.1 H
      apply hw.2
      refine mem_iUnion.2 ⟨j,?_⟩
      exact (actual_closed_ordinary_disk (hGeo₂ (childPhase i j)).1 (hGeo₂ (childPhase i j)).2.1
        (hFull₂ (childPhase i j)).2.nonempty (E₂ (childPhase i j)) hρ).2.2 hj
  exact ⟨z,hz,C₁,C₂,hAnchor a haK haFix,hCoreSafe,fun w hw hFw P hP h0=>hContraction hw hFw hP h0⟩

end GeneralMultibrot.ActualCircleEnergySeparation
