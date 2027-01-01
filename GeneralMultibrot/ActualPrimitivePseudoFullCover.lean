/- Source-only actual corrected primitive Pas. The actual same-frame
   proper-to-closed theorem consumes literal cuts and their existing
   proper homotopy, after exact frame-arch identification. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoCoverCrossingLiteral
public import GeneralMultibrot.ActualPrimitivePseudoCoverActualReadout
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
open GeneralMultibrot.ActualPrimitivePseudoCoverCrossingLiteral GeneralMultibrot.ActualPrimitivePseudoCoverActualReadout
open GeneralMultibrot.ActualPrimitivePseudoCoverMetrics GeneralMultibrot.ActualPrimitivePseudoCoverBorel
open GeneralMultibrot.ActualPrimitivePseudoCoverLabels GeneralMultibrot.ActualPrimitivePseudoCoverTopo
open GeneralMultibrot.ActualPrimitivePseudoMeasuredFrameFields GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow
open GeneralMultibrot.ActualPrimitivePseudoMeasuredGradient GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown
open GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoFullCover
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
local notation "BR"=>frameRim Q Ex u W
local notation "R"=>actualReadout Q Ex u W T hT z₀
local notation "hp"=>covered (τ:=τ) O₀ hd
local notation "Dk"=>deck hp u
local notation "V"=>coverFlow Q u W T hT z₀
local instance : StandardBorelSpace Q.W.data.Leaf:=Q.W.borel
local instance : IsFiniteMeasure Q.W.data.μ:=Q.W.data.finμ
local instance : MulAction G₀ S₀:=frameAct O₀ hd u
local instance : MulAction G₀ J₀:=islandAction O₀ hd u
local instance : MulAction G₀ (USeg Q g₀):=segmentAction Q u

/-- Full literal corrected Cover candidate. Every field is filled
by the actual corrected same-frame construction: not by a new
cover axiom, a synthetic sampled path, or an imposed area density.
Source-only until the whole recovered dependency cone is elaborated. -/
def actualCover:
    GeneralMultibrot.PrimitiveWalkLossFull.Cover BB
      (fun D v e=>GeneralMultibrot.RouteOrder.actualTraceClassBound D τ v e) := by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  exact {
    x₀:=u 0
    e:=e₀
    e_eq:=actual_frame_degree_product O₀ hd u
    Isl:=J₀
    isl:=GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels.isl O₀ hd u
    isl_eq:=by
      intro i g g'
      rw[actual_base_local_group Q hD]
      exact actual_fine_isl_eq O₀ hd u i g g'
    isl_surj:=actual_fine_isl_surj O₀ hd u
    actIsl:=islandAction O₀ hd u
    smul_isl:=fun σ i g=>actual_fine_island_deck_label O₀ hd u i σ g
    down:=GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown.down O₀ hd u
    down_isl:=actual_fine_down_isl O₀ hd u
    USeg:=USeg Q g₀
    actUSeg:=segmentAction Q u
    rev:=reverseClass Q g₀ W.projCover gP Ex
    smul_rev:=actual_rev_smul Q Ex u W
    uSrc:=fineSource Q Ex W.projCover gP
    uTgt:=fineTarget Q Ex W.projCover gP
    sdown:=sdown Q g₀ f₀ hComp W.Fcov W.Fproper Ex
    uSrc_down:=actual_fine_uSrc_down Q Ex u W hD
    uTgt_down:=actual_fine_uTgt_down Q Ex u W hD
    lift_card_up:=actual_cover_lift_card Q Ex u W hD
    useg:=useg₀
    useg_down:=actual_useg_base_down Q Ex u W T hT hD
    uchain:=fun ℓ n hn=>actual_chain_fine Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ n hn
    borelLeaf:=Q.W.borel
    Sg:=S₀
    mSg:=W.mS
    csSg:=inferInstance
    actSg:=frameAct O₀ hd u
    smul_meas:=fun σ=>(Dk σ).continuous.measurable
    AS:=W.AS
    Us:=ℂ
    mUs:=inferInstance
    AU:=volume
    G:=physicalProjection O₀ u
    G_meas:=W.Gcont.measurable
    G_smul:=fun σ z=>congrArg Subtype.val (deck_projection hp u σ z)
    G_trans:=fun z z' he=>actual_frame_deck_transitive O₀ hd u z z' (Subtype.ext he)
    area_eq:=W.area
    uflow:=V
    udom:=udom Q
    piece_udom:=actual_cover_piece_udom Q Ex u W T hT z₀ hD
    uinj:=(actual_same_atlas_measured_fields Q Ex u W T hT z₀).2.2.2.2.1
    utest:=actual_cover_utest Q Ex u W T hT z₀ hD
    grad:=ugrad Q W.Fcov T hT z₀
    grad_meas:=fun L hL=>(actual_cover_energy Q Ex u W T hT z₀ hD L hL).1
    grad_energy:=fun L hL=>(actual_cover_energy Q Ex u W T hT z₀ hD L hL).2
    coarea:=by
      intro L L' hL hL' σ
      have h:=actual_cover_coarea Q Ex u W T hT z₀ hD L L' hL hL' σ
      have he:∀z:S₀,(Dk σ).symm z=Dk σ⁻¹ z:=by
        intro z
        apply (Dk σ).injective
        rw [Homeomorph.apply_symm_apply]
        refine Eq.trans ?_ (deck_mul hp u σ σ⁻¹ z)
        exact (deck_one hp u z).symm.trans
          (congrArg (fun g : G₀ => Dk g z) (mul_inv_cancel σ).symm)
      simpa only [he] using! h
    Cls:=Set L₀
    pcls:=(Z₀).pcls BR
    lcls:=(Z₀).lcls BR
    coord:=(Z₀).coord BR
    coord_meas:=GeneralMultibrot.ActualPrimitivePseudoCoverBorel.actual_coord_meas Q Ex u W T hT z₀ R
    coord_inj:=actual_cover_coord_inj Q Ex u W T hT z₀ hD
    meas_label:=actual_full_label_meas Q Ex u W T hT z₀ hD
    meas_term:=actual_full_term_meas Q Ex u W T hT z₀ hD
    topo:=actual_cover_topo Q Ex u W T hT z₀ hD
    crossing:=actual_cover_crossing Q Ex u W T hT z₀ hD
  }

end GeneralMultibrot.ActualPrimitivePseudoFullCover
