/- Actual measured harmonic target panels, full finite marked route
partition, true boundary marking and literal annular width sum. -/
module
public import GeneralMultibrot.ActualPlanarMeasuredRouteCells
public import GeneralMultibrot.ActualBufferedRouteOverlap

@[expose] public section
noncomputable section
open Set Function MeasureTheory Complex
open scoped ENNReal BigOperators Classical
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPlanarMeasuredRouteCells GeneralMultibrot.ActualPlanarLevelArch
open GeneralMultibrot.ActualFullHarmonicRoutePartition GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualMeasuredAnnularLeaves GeneralMultibrot.ActualClosedHarmonicStrip
open GeneralMultibrot.ActualMeasurableHittingTime GeneralMultibrot.ActualRimRouteClassMeasurable
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.ParametricWidth
open GeneralMultibrot.ActualPlanarHarmonicSys (closedLeaf)
open GeneralMultibrot.ActualBufferedRouteOverlap
namespace GeneralMultibrot.ActualPlanarHarmonicPanels
set_option maxHeartbeats 10000000

def routeBound(N:ℕ):ℕ:=
  let s:=N+1
  let b:=s+s+s*s*(3*N+3)
  (s+1)*s^s*(b*b)^s

variable {ι:Type} [Fintype ι] {A:Arch ℂ (Option ι)} {V K:Set ℂ}

/-- Actual marked full harmonic panel in a literal target annulus. -/
structure Panel (C:RingCoordinates V K) (A:Arch ℂ (Option ι)) (j:ι) where
  F:ℂ→ℂ
  Fc:ContinuousOn F (closedStrip C.h)
  FE:EqOn F (fun z=>C.P (I*z)) (verticalStrip C.h)
  Z:Sys A Λ
  B:Rim A
  κ:∀I,B.Cir I
  P:Finset (Set Λ)
  gamma:∀x t,Z.γ x t=closedLeaf F C.h x t
  dom:∀x,Z.dom x=Icc 0 C.h
  start:∀x,Z.v x 0=some none
  target:∀x,Z.v x (Z.len x)=some (some j)
  ends:∀x,Z.c x 0=0∧Z.d x (Z.len x-1)=C.h
  walk:∀x,Wk A (Z.v x) (Z.len x) (Z.γ x) (Z.c x) (Z.d x)
  noEarlier:∀x n,n<Z.len x→ Z.v x n≠some (some j)
  stMeas:Measurable Z.st
  stRing:∀x,Z.st x∈range (B.ring none (κ none)).c
  card:P.card≤routeBound (Fintype.card ι)
  cells:∀S∈P,S.Nonempty∧MeasurableSet S∧
    ∃k:ℕ,1≤k∧k≤Fintype.card (Option ι)∧∃I:Fin k→ Option ι,∃Q:Fin k→ Set Λ×Set Λ,S=routeCell Z B k I Q
  pairwise:∀S∈P,∀T∈P,S≠T→ Disjoint S T
  cover:(⋃S∈P,S)=univ
  widthSum:∑S∈P,width volume (measuredLeaves C (physicalAngles S))=(ENNReal.ofReal C.h)⁻¹

/-- True physical level archipelago supplies the full panel with no
assumed symbolic route data or assumed measure of the cells. -/
theorem actual_panel_exists {V:Set ℂ} {K:ι→ Set ℂ}
    (D0:LevelDisk V) (D:∀i,LevelDisk (K i))
    (hNest:∀i,closure (K i)⊆V)
    (hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j))))
    (j:ι) (C:RingCoordinates V (closure (K j))):
    Nonempty (Panel C (planarArch D0.jordan (fun i=>(D i).jordan) hNest hDis) j):=by
  obtain ⟨F,hFc,hFE,Z,B,κ,P,hκ,hγ,hDom,hR,hJ,hEnds,hWalk,hNo,hPass,hCard,hCell,hPair,hCover,hWidth⟩:=
    actual_planar_measured_route_cells D0 D hNest hDis j C
  have hSt:Measurable Z.st:=by
    have he:Z.st=(fun x:Λ=>closedLeaf F C.h x 0):=funext fun x=>by
      change Z.γ x (Z.c x 0)=closedLeaf F C.h x 0
      rw [(hEnds x).1,hγ]
    rw [he]
    let t0 : ↥(Icc (0:ℝ) C.h) := ⟨0,⟨le_rfl,C.chart.af.h_pos.le⟩⟩
    have hComp:Continuous (fun x:Λ=>(x,t0)):=continuous_id.prodMk continuous_const
    exact ((closed_leaf_joint_continuous hFc).comp hComp).measurable
  have hRing(x:Λ):Z.st x∈range (B.ring none (κ none)).c:=by
    obtain ⟨I,hI,hMem⟩:=(hWalk x).mem_c 0 (hWalk x).pos
    have hEq:I=none:=Option.some.inj (hI.symm.trans (hR x))
    subst I
    obtain ⟨κ',u,hu,he⟩:=B.cover none _ hMem (actual_walk_segment_endpoints (hWalk x) (hWalk x).pos).1
    exact ⟨u,by simpa [Sys.st,(hκ none).allEq κ' (κ none)] using he.symm⟩
  have hCard':P.card≤routeBound (Fintype.card ι):=by simpa [routeBound,Fintype.card_option,Nat.card_eq_fintype_card] using hCard
  exact ⟨⟨F,hFc,hFE,Z,B,κ,P,hγ,hDom,hR,hJ,hEnds,hWalk,hNo,hSt,hRing,hCard',hCell,hPair,hCover,hWidth⟩⟩

/-- Actual wide panel route cell gives true buffered core with exact
loss 12, seam exclusion, and subset of the supplied actual cell. -/
theorem actual_panel_buffered_cell {C:RingCoordinates V K} {j:ι} (D:Panel C A j)
    {S:Set Λ} (hS:S∈D.P)
    (hWide:12<(width volume (measuredLeaves C (physicalAngles S))).toReal):
    ∃E:BufferedCell D.Z D.B C none (some j),
      E.core⊆S∧(∀x∈E.core,0<(x:ℝ))∧
      (width volume (measuredLeaves C (physicalAngles E.core))).toReal=
        (width volume (measuredLeaves C (physicalAngles S))).toReal-12:=by
  obtain ⟨_,hSm,k,hk,_,I,Q,rfl⟩:=D.cells S hS
  have hStartDom(x:Λ):D.Z.c x 0∈D.Z.dom x:=by rw [D.dom x,(D.ends x).1];exact ⟨le_rfl,C.chart.af.h_pos.le⟩
  obtain ⟨L,T,F,hLm,hTm,hFm,hLS,hTS,hFS,_,_,hF0,hD,hL5,hT5,h10,hCore,hOrder⟩:=
    GeneralMultibrot.ActualSelectedRouteBuffers.actual_selected_route_buffers D.Z D.B (D.κ none) D.stMeas D.stRing hStartDom C
      (routeCell D.Z D.B k I Q) hSm hWide
  have hEnd(x:Λ)(hx:x∈routeCell D.Z D.B k I Q):D.Z.v x (D.Z.M x k)=some (some j):=by
    rw [GeneralMultibrot.ActualRouteFlanks.actual_route_full_last_hit hx hk (D.target x) (D.noEarlier x)]
    exact D.target x
  let E:BufferedCell D.Z D.B C none (some j):=
    ⟨k,hk,I,Q,L,T,F,hLS,hTS,hFS,hLm,hTm,hFm,hD,hL5,hT5,h10,hOrder,(fun x _=>D.start x),hEnd⟩
  exact ⟨E,hFS,hF0,hCore⟩

end GeneralMultibrot.ActualPlanarHarmonicPanels
