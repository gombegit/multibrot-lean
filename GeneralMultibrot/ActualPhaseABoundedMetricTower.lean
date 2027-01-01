/- Actual variable-period marked-cell towers, retaining the true
little returns, all old periodic marks, physical flower exteriors,
and the width premise. The recursive period and marker set make
adjacent physical states definitionally compatible at every depth. -/
module
public import GeneralMultibrot.ActualPhaseAUniformAllRelativeMetrics
public import GeneralMultibrot.ActualRoundNestedDiskInclusion
public import GeneralMultibrot.ActualPhaseAChildReservoir
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualPhaseAFlowerAnnulus GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualPhaseABoundedMetricTower
set_option maxHeartbeats 3600000

/-- Literal recursive absolute periods from the actual relative periods. -/
def period (p₀:ℕ)(q:ℕ→ℕ):ℕ→ℕ
  | 0=>p₀
  | n+1=>period p₀ q n*q n

/-- Literal recursive old dividing orbit marks, not an independently
chosen symbolic marking at each depth. -/
def marks (d:ℕ)(c:ℂ)(p₀:ℕ)(q:ℕ→ℕ)(y:ℕ→ℂ)(X: Set ℂ):ℕ→Set ℂ
  | 0=>X
  | n+1=>marks d c p₀ q y X n∪range (fun i:Fin (period p₀ q n)=>(criticalIter d c)^[i.val] (y n))

structure Tower {d:ℕ}(hd:2≤d)(c:ℂ)(b:ℕ)(B:ℝ) where
  p₀:ℕ
  q:ℕ→ℕ
  qBound:∀n,2≤q n∧q n≤b
  y:ℕ→ℂ
  yPeriod:∀n,ExactPeriodicPoint d c (y n) (period p₀ q n)
  X₀:Set ℂ
  L:∀n,LittleReturn d c (period p₀ q n)
  G:∀n,ReturnGeom (L n)
  cell:∀n,CellSystem hd c 1 (L n) (marks d c p₀ q y X₀ n)
  nest:∀n,littleFill (L (n+1))⊆littleFill (L n)
  I:ℕ→Type
  F:∀n,I n→Filter ℂ
  P:∀n,I n→ℂ→ℂ
  h:∀n,I n→ℝ
  sys:∀n,Sys (flowerComplement (p:=period p₀ q n) (q:=q n) (L (n+1)) 1) (F n) (P n) (h n)
  idx:∀n,Fin (period p₀ q n)→I n
  idxInj:∀n,Injective (idx n)
  φ:∀n,Fin (period p₀ q n)→ℂ→ℂ
  θ:∀n,Fin (period p₀ q n)→ℂ→ℂ
  exterior:∀n i,ExteriorPair (actualFlower (q:=q n) (L (n+1)) i) (φ n i) (θ n i)
  endMark:∀n i,UniversalEnd (flowerComplement (p:=period p₀ q n) (q:=q n) (L (n+1)) 1)
    (𝓝ˢ (actualFlower (q:=q n) (L (n+1)) i)) (θ n i) (P n (idx n i)) (h n (idx n i))
  width:∀n,(h n (idx n ⟨period p₀ q n-1,by have:= (yPeriod n).1;omega⟩))⁻¹≤B

namespace Tower
variable {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)

abbrev p(n:ℕ):ℕ:=period T.p₀ T.q n
abbrev K(n:ℕ)(i:Fin (T.p n)):Set ℂ:=actualFlower (q:=T.q n) (T.L (n+1)) i
abbrev child(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):Fin (T.p (n+1)):=childPhase i j

lemma p_pos(n:ℕ):0<T.p n:=(T.yPeriod n).1

lemma flower_geometry (hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p n)):
    IsCompact (T.K n i)∧IsPreconnected (T.K n i)∧IsPreconnected (T.K n i)ᶜ∧(T.K n i).Nontrivial:=by
  have hG:=actual_state_next_flowers hd (T.qBound n).1 hc (T.yPeriod n) (show (0:ℝ)<1 by norm_num)
    (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1)) (T.cell n) (T.cell (n+1)) (T.nest n) i
  have hF:=actual_state_next_flower_full hd (T.qBound n).1 hc (T.yPeriod n)
    (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1)) (T.cell n) (T.cell (n+1)) (T.nest n) i
  exact ⟨hG.1,hG.2.1,hF.1,hF.2⟩

lemma child_subset (hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p n))(j:Fin (T.q n)):
    T.K (n+1) (T.child n i j)⊆T.K n i:=by
  have hG:=actual_state_next_flowers hd (T.qBound (n+1)).1 hc (T.yPeriod (n+1))
    (show (0:ℝ)<1 by norm_num) (T.L (n+1)) (T.L (n+1+1)) (T.G (n+1)) (T.G (n+1+1))
    (T.cell (n+1)) (T.cell (n+1+1)) (T.nest (n+1)) (T.child n i j)
  exact fun z hz=>mem_iUnion.2 ⟨j,hG.2.2.2.1 hz⟩

end Tower

/-- Uniform metrics on the true tower. Each set here is the actual
flower from the fixed LittleReturn/CellSystem, and every ordinary disk
uses the original physical exterior pair. -/
structure Metrics {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(δ R γ:ℝ) where
  D:∀n,Fin (T.p n)→Set ℂ
  jordan:∀n i,TauCeti.IsJordanDomain (D n i)∧D n i=T.K n i∪T.P n (T.idx n i) '' S (1/(4*B))
  disjoint:∀n,Pairwise (Disjoint on D n)
  nest:∀n i j,T.K (n+1) (T.child n i j)⊆T.K n i
  diamLower:∀n i j,δ*Metric.diam (T.K n i)≤Metric.diam (T.K (n+1) (T.child n i j))
  collar:∀n i j,roundInside (T.K (n+1) (T.child n i j)) (T.θ (n+1) (T.child n i j)) R⊆D n i
  siblings:∀n i,Pairwise (Disjoint on fun j:Fin (T.q n)=>
    roundInside (T.K (n+1) (T.child n i j)) (T.θ (n+1) (T.child n i j)) R)
  separation:∀n i j j',j≠j'→∀x∈T.K (n+1) (T.child n i j),∀y∈T.K (n+1) (T.child n i j'),
    γ*Metric.diam (T.K (n+1) (T.child n i j))≤dist x y
  allCollars:∀n,Pairwise (Disjoint on fun i:Fin (T.p (n+1))=>roundInside (T.K (n+1) i) (T.θ (n+1) i) R)
  allSeparation:∀n (i j:Fin (T.p (n+1))),i≠j→∀x∈T.K (n+1) i,∀y∈T.K (n+1) j,
    γ*Metric.diam (T.K (n+1) i)≤dist x y

/-- Uniform δ,R,γ depend only on degree, relative-period bound and
the actual central-width bound, never absolute periods or depth. -/
theorem actual_PhaseA_bounded_tower_metrics {d b:ℕ}(hd:2≤d)(hb:2≤b)
    {B L:ℝ}(hB:0<B)(hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L):
    ∃δ R γ:ℝ,0<δ∧1<R∧0<γ∧∀{c:ℂ}(hc:c∈RepellingInfinite d)(T:Tower hd c b B),
      Nonempty (Metrics T δ R γ):=by
  obtain ⟨δ,R,hδ,hR,hLaw⟩:=actual_PhaseA_uniform_all_relative_shared_metrics hd hb hB hL0 hL
  let ε:=Real.exp (-(2*π*roundEnergyBound R L+1))
  let γ:=ε/2
  have hε:0<ε:=Real.exp_pos _
  refine ⟨δ,R,γ,hδ,hR,half_pos hε,?_⟩
  intro c hc T
  have hD(n:ℕ):∃D:Fin (T.p n)→Set ℂ,
      (∀i,TauCeti.IsJordanDomain (D i)∧D i=T.K n i∪T.P n (T.idx n i) '' S (1/(4*B)))∧
      Pairwise (Disjoint on D)∧∀i,
        (∀j,δ*Metric.diam (T.K n i)≤Metric.diam (T.K (n+1) (T.child n i j)))∧
        (∀j,roundInside (T.K (n+1) (T.child n i j)) (T.θ (n+1) (T.child n i j)) R⊆D i)∧
        Pairwise (Disjoint on fun j:Fin (T.q n)=>roundInside (T.K (n+1) (T.child n i j)) (T.θ (n+1) (T.child n i j)) R):=by
    obtain ⟨D,hD,hDis,hA⟩:=hLaw (T.qBound n).1 (T.qBound n).2 (T.qBound (n+1)).1 hc
      (T.yPeriod n) (T.L n) (T.L (n+1)) (T.L (n+1+1)) (T.G n) (T.G (n+1)) (T.G (n+1+1))
      (T.cell n) (T.cell (n+1)) (T.nest n) (T.yPeriod (n+1)) (T.cell (n+1+1)) (T.nest (n+1))
      (T.sys n) (T.idx n) (T.idxInj n) (T.exterior n) (T.endMark n) (T.width n)
      (T.sys (n+1)) (T.idx (n+1)) (T.idxInj (n+1)) (T.exterior (n+1)) (T.endMark (n+1)) (T.width (n+1))
    exact ⟨D,hD,hDis,fun i=>⟨(hA i).2.2.1,(hA i).2.2.2.1,(hA i).2.2.2.2.1⟩⟩
  choose D hD hDis hA using hD
  have hAll(n:ℕ):Pairwise (Disjoint on fun i:Fin (T.p (n+1))=>roundInside (T.K (n+1) i) (T.θ (n+1) i) R):=by
    intro u v huv
    obtain ⟨i,j,he⟩:=childPhase_surjective_pair (p:=T.p n) (q:=T.q n) u
    obtain ⟨i',j',he'⟩:=childPhase_surjective_pair (p:=T.p n) (q:=T.q n) v
    subst u;subst v
    by_cases hi:i=i'
    · subst i'
      have hj:j≠j':=fun h=>huv (congrArg (childPhase i) h)
      exact (hA n i).2.2 hj
    · exact (hDis n hi).mono ((hA n i).2.1 j) ((hA n i').2.1 j')
  have hSepAll:∀n (i j:Fin (T.p (n+1))),i≠j→∀x∈T.K (n+1) i,∀y∈T.K (n+1) j,
      γ*Metric.diam (T.K (n+1) i)≤dist x y:=by
    intro n i j hne x hx y hy
    let K:=T.K (n+1) i
    let U:=roundInside K (T.θ (n+1) i) R
    have hGeo:=T.flower_geometry hc (n+1) i
    have hx':x∈K:=hx
    have hy':y∉U:=fun hyU=>disjoint_left.1 (hAll n hne) hyU (Or.inl hy)
    have hSep:=actual_round_inside_metric_separation hGeo.1 hGeo.2.1 hGeo.2.2.2.nonempty
      (T.exterior (n+1) i) hR hL0 hL
    exact actual_collar_external_center_separation hε hSep hx' hy'
  refine ⟨⟨D,hD,hDis,fun n i j=>T.child_subset hc n i j,fun n i j=>(hA n i).1 j,
    fun n i j=>(hA n i).2.1 j,fun n i=>(hA n i).2.2,?_,hAll,hSepAll⟩⟩
  intro n i j j' hne x hx y hy
  exact hSepAll n _ _ (fun he=>hne (childPhase_injective i he)) _ hx _ hy

end GeneralMultibrot.ActualPhaseABoundedMetricTower
