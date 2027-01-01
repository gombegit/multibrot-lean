/- Source-only actual corrected primitive Pas. The actual same-frame
   proper-to-closed theorem consumes literal cuts and their existing
   proper homotopy, after exact frame-arch identification. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoUpperSegmentActions
public import GeneralMultibrot.ActualPrimitivePseudoCoverTopo
public import GeneralMultibrot.ActualPrimitivePseudoRimPush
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
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.PrimitiveQuantitative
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
open GeneralMultibrot.ActualPrimitivePseudoMeasuredFrameFields GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow
open GeneralMultibrot.ActualPrimitivePseudoMeasuredGradient GeneralMultibrot.ActualPrimitiveWalkBaseData
open GeneralMultibrot.ActualPrimitivePseudoMeasuredSource GeneralMultibrot.ActualPrimitivePseudoFullBaseAssembly
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoCoverMetrics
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




variable {Dmax:ℕ}(hD:d^τ≤Dmax)
local notation "BB"=>PseudoPrepared.base hd C H D A b hneq Q hD
local notation "V"=>coverFlow Q u W T hT z₀
local notation "GG"=>physicalProjection O₀ u
local notation "idx"=>pseudoPrimaryIndex (τ:=τ) hd Q.e Q.W.data.start

/-- The literal admitted Base segment interval is exactly the
retained corrected physical interval on a genuine ordinal. -/
theorem actual_base_piece_eq (ℓ:(BB).Leaf)(j:ℕ)(hj:j<(BB).slen ℓ):
    (BB).piece ℓ j=Ioo ((Q.W.data.W ℓ).left ⟨j,hj⟩) ((Q.W.data.W ℓ).right ⟨j,hj⟩):=by
  change piece Q.e idx Q.W.data.g Q.W.data.W ℓ j=_
  unfold piece
  exact dif_pos hj

include Ex W T hT z₀ in
/-- Literal Cover.piece_udom over the corrected Base. -/
theorem actual_cover_piece_udom(ℓ:L₀)(j:ℕ)(hj:j<(BB).slen ℓ.1):
    (BB).piece ℓ.1 j⊆udom Q ℓ:=by
  rw[actual_base_piece_eq Q hD ℓ.1 j hj]
  exact (actual_same_atlas_measured_fields Q Ex u W T hT z₀).2.2.2.1 ℓ ⟨j,hj⟩

include Ex in
/-- Literal Cover.utest. Its density is on the true physical
target and area is planar volume, not normalized downstairs area. -/
theorem actual_cover_utest(α:(BB).Arc):
    letI : MeasurableSpace S₀ := W.mS; ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻y,ρ y^2)≤ENNReal.ofReal ((BB).X α+3)∧
      ∀ℓ:L₀,∀j:ℕ,j<(BB).slen ℓ.1→(BB).proj ((BB).seg ℓ.1 j)=some α→
        1≤(V).len (ρ∘GG) ℓ ((BB).piece ℓ.1 j):=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  obtain ⟨ρ,hρ,hA,hTest⟩:=(actual_same_atlas_measured_fields Q Ex u W T hT z₀).2.2.2.2.2.1 α
  refine ⟨ρ,hρ,hA,?_⟩
  intro ℓ j hj hSel
  rw[actual_base_piece_eq Q hD ℓ.1 j hj]
  exact hTest ℓ ⟨j,hj⟩ hSel

/-- Physical Galois frame area. Empty fibres over actual punctures are
included automatically. -/
theorem actual_cover_area_eq(S:Set S₀)(hS:letI : MeasurableSpace S₀ := W.mS; MeasurableSet S):
    W.AS S=∫⁻ y:ℂ,((S∩GG⁻¹'{y}).encard:ℝ≥0∞):=W.area S hS

include Ex in
/-- The same actual measured finite frame, no supplied density. -/
theorem actual_cover_energy (L:Set L₀)(hL:MeasurableSet L):
    letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; Measurable (ugrad Q W.Fcov T hT z₀ L)∧
      ∫⁻ x,(ugrad Q W.Fcov T hT z₀ L x)^2∂W.AS≤ENNReal.ofReal κ*((BB).μ.prod Measure.count) L:=
  (actual_same_atlas_measured_fields Q Ex u W T hT z₀).2.2.2.2.2.2.1 L hL

include Ex in
theorem actual_cover_coarea (L L':Set L₀)(hL:MeasurableSet L)(hL':MeasurableSet L')(σ:G₀):
    letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; (((BB).μ.prod Measure.count).prod ((BB).μ.prod Measure.count))
        {z:L₀×L₀|z.1∈L∧z.2∈L'∧∃t∈udom Q z.1,∃s∈udom Q z.2,
          (V).pos (z.1,t)=GeneralMultibrot.PrimitiveActualGaloisAction.deck (covered (τ:=τ) O₀ hd) u σ ((V).pos (z.2,s))}≤
      ∫⁻x,ugrad Q W.Fcov T hT z₀ L x*
        ugrad Q W.Fcov T hT z₀ L' ((GeneralMultibrot.PrimitiveActualGaloisAction.deck (covered (τ:=τ) O₀ hd) u σ).symm x)∂W.AS:=
  (actual_same_atlas_measured_fields Q Ex u W T hT z₀).2.2.2.2.2.2.2 L L' hL hL' σ

end GeneralMultibrot.ActualPrimitivePseudoCoverMetrics
