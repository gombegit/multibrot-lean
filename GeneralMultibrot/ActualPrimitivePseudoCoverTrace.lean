/- Source-only actual corrected primitive Pas. The actual same-frame
   proper-to-closed theorem consumes literal cuts and their existing
   proper homotopy, after exact frame-arch identification. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCoverTopo
public import GeneralMultibrot.ActualPrimitivePseudoCoverCrossing
public import GeneralMultibrot.ActualPrimitivePseudoActualDownClosure
public import GeneralMultibrot.PrimitiveProperFromClosedHomotopy
public import GeneralMultibrot.PrimitiveRouteCrossingBridge
public import GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
public import GeneralMultibrot.ActualPrimitivePseudoMeasuredFrameFields
public import GeneralMultibrot.RouteTraceCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical ENNReal Finset
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.ActualPrimitivePseudoActualArch GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
open GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass GeneralMultibrot.ActualPrimitivePseudoRetainedGapActualFrame
open GeneralMultibrot.ActualPrimitivePseudoPhysicalWk GeneralMultibrot.ActualPrimitivePseudoProperClsCut
open GeneralMultibrot.ActualPrimitivePseudoActualClosedFromProper GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.ActualPrimitivePseudoLiteralUpperSegments GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
open GeneralMultibrot.ActualPrimitivePseudoFrameChart GeneralMultibrot.ActualPrimitivePseudoFrameDeck
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.PrimitiveQuantitative (Arcs)
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.RoutePunct
open GeneralMultibrot.ActualPrimitivePseudoPhysicalIslandEquiv GeneralMultibrot.ActualPrimitivePseudoRimPush
open GeneralMultibrot.ActualPrimitivePseudoUpperArch GeneralMultibrot.ActualPrimitivePseudoUpperMarkedEnds
open GeneralMultibrot.ActualPrimitivePseudoActualDownClosure GeneralMultibrot.ActualPrimitivePseudoSmallIslandAction
open GeneralMultibrot.PrimitiveProperFromClosedHomotopy
open GeneralMultibrot.ActualPrimitivePseudoLiteralFineEndpoints
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentActions GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection
open GeneralMultibrot.ActualPrimitivePseudoThinEndProjection GeneralMultibrot.PrimitiveRouteCrossingBridge
open GeneralMultibrot.ActualPrimitivePseudoFramePas GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPrimitivePseudoCoverCrossing GeneralMultibrot.ActualPrimitivePseudoCoverTopo
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoCoverTrace
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 550000
local notation "I₀"=>unitInterval
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "O₀"=>Q.O.outer
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O₀
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) O₀
local notation "π₀"=>π (τ:=τ) O₀
local notation "baseX"=>commonPoint (τ:=τ) O₀
local notation "D₀"=>fun i:ZMod p=>small Q i
local notation "B₀"=>fun i:ZMod p=>large Q i (Rbig Q i)
local notation "r₀"=>fun j:Fin p=>Q.r (some j)
local notation "R₀"=>fun j:Fin p=>(Q.r (some j)+Q.L.k (some j))/2
local notation "H₀"=>localGroup (τ:=τ) O₀ hd
local notation "G₀"=>globalGroup (τ:=τ) O₀ hd
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {nf:ℕ}(u:Fin (nf+1)≃↥(Sheet (τ:=τ) (Q.O.outer)))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=nf) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=nf) u
local notation "f₀"=>factor (P:=π₀) (x₀:=baseX) (m:=nf) u
local notation "e₀"=>factDegree O₀ hd u
local notation "J₀"=>Island (G:=g₀) D₀
local notation "L₀"=>Q.W.data.Leaf×Fin e₀
variable (W:FrameData (Q.O.outer) hd u)
local instance : LocallyPathConnectedSpace X₀:=(targetOpen (τ:=τ) O₀).locallyPathConnectedSpace
local notation "gP"=>actual_frame_projection_proper O₀ hd u W
local notation "hFin"=>islands_fin (τ:=τ) O₀ hd u
local notation "hComp"=>fun z:S₀=>projection_factor (P:=π₀) (x₀:=baseX) (m:=nf) u z
local notation "AF"=>fineArch Q Ex W.projCover hFin
local notation "AC"=>actualArch O₀ hd C H Q.L Ex r₀ R₀ (hr_midpoint Q) (hR_midpoint Q)
  Q.fineCore (actual_prepared_fine_fill Q) Q.hFr u W
variable (T:ℕ→Chart (factor (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=nf) u) (factDegree (Q.O.outer) hd u))(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) (Q.O.outer)),∃k,z∈(T k).U)(z₀:(↥(Regular (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=nf) u)))
local notation "Z₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; actualSys Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀)
local notation "cut₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; literalCut Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀)
local notation "useg₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; useg Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex)
local notation "Cthin"=>upperThin Q g₀



local notation "rawVis"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; fun ℓ:L₀=>vis (fineSource Q Ex W.projCover gP) (fineTarget Q Ex W.projCover gP) (useg₀ ℓ))

/-- Trace is confined to the genuine first-hit prefix, so no
global equality of the two sequence fallbacks is required. -/
theorem trace_transfer {V:Type}{v w:ℕ→Option V}{R R':Option V}{I I':ℕ→Option V}{k:ℕ}
    (hM:hit v k=hit w k)(hV:∀n≤hit v k,v n=w n)
    (hR:R=R')(hI:∀j,1≤j→j≤k→I j=I' j)(ht:Trace v R I k):Trace w R' I' k:=by
  rcases ht with h|⟨n₀,hn₀,h₀,h⟩
  · left
    intro n hn
    obtain ⟨j,hj,hjk,hJ⟩:=h n (hM.symm ▸ hn)
    exact ⟨j,hj,hjk,(hV n (hM.symm ▸ hn)).symm.trans (hJ.trans (hI j hj hjk))⟩
  · right
    refine ⟨n₀,hM ▸ hn₀,(hV n₀ hn₀).symm.trans (h₀.trans hR),?_⟩
    intro j hj hjk
    obtain ⟨n,hn,hn',hN⟩:=h j hj hjk
    exact ⟨n,hn,hM ▸ hn',(hV n hn').symm.trans (hN.trans (hI j hj hjk))⟩

/-- Trace in the frame-selected vertex sequence transfers exactly
to Cover.vis, including any injective deck relabelling. -/
theorem actual_cover_trace_transfer(ℓ ℓ':L₀)(k:ℕ)(hk:1≤k)
    (hH:(Z₀).Hits ℓ k)(hH':(Z₀).Hits ℓ' k)
    (σ η:J₀≃J₀)
    (ht:Trace (fun n=>((Z₀).v ℓ n).map σ) (((Z₀).v ℓ' 0).map η)
      (fun j=>((Z₀).v ℓ' ((Z₀).M ℓ' j)).map η) k):
    Trace (fun n=>(rawVis ℓ n).map σ) ((rawVis ℓ' 0).map η)
      (fun j=>(rawVis ℓ' (hit (rawVis ℓ') j)).map η) k:=by
  have hM:hit (fun n=>((Z₀).v ℓ n).map σ) k=hit (fun n=>(rawVis ℓ n).map σ) k:=by
    rw[hit_map σ.injective,hit_map σ.injective,actual_hit_eq_vis Q Ex u W T hT z₀ ℓ k hH]
    rfl
  refine trace_transfer hM ?_ ?_ ?_ ht
  · intro n hn
    rw[hit_map σ.injective] at hn
    obtain ⟨N,hN,hK⟩:=hH
    exact congrArg (Option.map σ) (rawVis_vertex_eq Q Ex u W T hT z₀ ℓ n
      (hn.trans ((hit_le hK).trans hN))).symm
  · exact congrArg (Option.map η) (rawVis_vertex_eq Q Ex u W T hT z₀ ℓ' 0 (Nat.zero_le _)).symm
  · intro j hj hjk
    have hJ:=hH'.mono hjk
    obtain ⟨N,hN,hC⟩:=id hJ
    rw[actual_hit_eq_vis Q Ex u W T hT z₀ ℓ' j hJ]
    exact congrArg (Option.map η) (rawVis_vertex_eq Q Ex u W T hT z₀ ℓ' _
      ((hit_le hC).trans hN)).symm

end GeneralMultibrot.ActualPrimitivePseudoCoverTrace
