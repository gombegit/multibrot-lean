/- Source-only actual corrected primitive Pas. The actual same-frame
   proper-to-closed theorem consumes literal cuts and their existing
   proper homotopy, after exact frame-arch identification. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoUpperSegmentActions
public import GeneralMultibrot.ActualPrimitivePseudoCoverActualReadout
public import GeneralMultibrot.ActualPrimitivePseudoUpperCommonLiftCount
public import GeneralMultibrot.ActualPrimitivePseudoIslandLabels
public import GeneralMultibrot.ActualPrimitivePseudoChosenFineSource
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
open GeneralMultibrot.ActualPrimitivePseudoCoverTopo GeneralMultibrot.ActualPrimitivePseudoUpperCommonLiftCount
open GeneralMultibrot.ActualPrimitivePseudoTargetEndAtlas GeneralMultibrot.ActualPrimitivePseudoMeasuredFlowTest
open GeneralMultibrot.ActualPrimitivePseudoChosenFineSource
open GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses
open GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph (trimmed)
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoCoverLabels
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



local notation "hp" => covered (τ:=τ) O₀ hd
local notation "Dk" => deck hp u
local notation "DPr" => fun (σ:G₀) (z:S₀)=>deck_projection (P:=π₀) (x₀:=baseX) (m:=nf) hp u σ z
local notation "eqv"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; fineEquiv Q Ex W.projCover)
local notation "UCls"=>USeg Q g₀

/-- Actual proper quotient action, induced by the true deck action
on the same upper thin physical surface. -/
def segmentAction:MulAction G₀ UCls where
  smul σ s:=deckClass Q g₀ (Dk σ) (DPr σ) s
  one_smul s:=deck_class_of_identity Q g₀ (Dk 1) (DPr 1) (deck_one hp u) s
  mul_smul σ η s:=deck_class_comp Q g₀ (Dk σ) (Dk η) (Dk (σ*η))
    (DPr σ) (DPr η) (DPr (σ*η)) (deck_mul hp u σ η) s

theorem actual_rev_smul(σ:G₀)(s:UCls):
    @SMul.smul G₀ UCls (segmentAction Q u).toSMul σ (reverseClass Q g₀ W.projCover gP Ex s)=
      reverseClass Q g₀ W.projCover gP Ex (@SMul.smul G₀ UCls (segmentAction Q u).toSMul σ s):=
  deck_reverse_commute Q g₀ W.projCover gP Ex (Dk σ) (DPr σ) s

variable {Dmax:ℕ}(hD:d^τ≤Dmax)
local notation "BB"=>PseudoPrepared.base hd C H D A b hneq Q hD
local notation "src₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; fineSource Q Ex W.projCover gP)
local notation "sd₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; sdown Q g₀ f₀ hComp W.Fcov W.Fproper Ex)
local notation "dn"=>GeneralMultibrot.ActualPrimitivePseudoSmallIslandDown.down O₀ hd u

/-- Same actual projected marked arc really gives a proper
homotopy on the trimmed target. The radial trim inverse is a true
homeomorphism of the original physical exterior. -/
theorem actual_common_projection_phom (s t:Rep Q g₀)(α:A.Arc)
    (hs:PseudoPrepared.projection hd C H D A b hneq Q (ActualPrimitiveSourceSegmentClasses.mk Q.Hs Q.Ls
      (sourceRep Q g₀ f₀ hComp W.Fcov W.Fproper Ex s))=some α)
    (ht:PseudoPrepared.projection hd C H D A b hneq Q (ActualPrimitiveSourceSegmentClasses.mk Q.Hs Q.Ls
      (sourceRep Q g₀ f₀ hComp W.Fcov W.Fproper Ex t))=some α):
    PHom (projectionThin Q g₀∘s.path) (projectionThin Q g₀∘t.path):=by
  let S:=sourceRep Q g₀ f₀ hComp W.Fcov W.Fproper Ex s
  let T:=sourceRep Q g₀ f₀ hComp W.Fcov W.Fproper Ex t
  have hs':rawTarget Q∘S.path=projectionThin Q g₀∘s.path:=by
    funext z
    exact thin_factor_commutes Q g₀ f₀ hComp (s.path z)
  have ht':rawTarget Q∘T.path=projectionThin Q g₀∘t.path:=by
    funext z
    exact thin_factor_commutes Q g₀ f₀ hComp (t.path z)
  obtain ⟨_,A₁,hA₁⟩:=actual_literal_target_admissible Q Ex S α hs
  obtain ⟨_,A₂,hA₂⟩:=actual_literal_target_admissible Q Ex T α ht
  have hCompact : ∀B:Set (physicalDomain U K),IsCompact B→∀e,(Subtype.val '' B)ᶜ∈physicalF U K e:=by
    intro B hB
    exact actual_pseudo_compact_avoids_ends (hB.image continuous_subtype_val) (by rintro _ ⟨z,_,rfl⟩;exact z.property)
  have hPH:=actual_same_arc_phom H A₁ A₂ hCompact
  have hZero : trimmed H Q.L (fun _ => 0) = physicalDomain U K := by
    ext z
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, fun _ _ hw _ => hw.1⟩⟩
  let E:trimmed H Q.L Q.r≃ₜphysicalDomain U K:=Q.E.symm.trans (Homeomorph.setCongr hZero)
  have he₁:A₁.path=E∘(projectionThin Q g₀∘s.path):=by rw[←hs'];exact hA₁
  have he₂:A₂.path=E∘(projectionThin Q g₀∘t.path):=by rw[←ht'];exact hA₂
  rw[he₁,he₂] at hPH
  exact (phom_homeomorph_iff E).1 hPH

/-- Actual Cover.lift_card_up uses the true enlarged physical
component and its local group budget. No factor-degree or global
group cardinality is substituted. -/
theorem actual_cover_lift_card(I:J₀)(α:(BB).Arc):
    {s:UCls|src₀ s=I∧(BB).proj (sd₀ s)=some α}.encard≤Nat.card ((BB).H ((BB).ov (dn I))):=by
  classical
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  let B:Set UCls:={s|src₀ s=I∧(BB).proj (sd₀ s)=some α}
  rcases B.eq_empty_or_nonempty with hB|⟨s₀,hs₀⟩
  · change B.encard≤_
    rw[hB,encard_empty];exact bot_le
  let β:B→Rep Q g₀:=fun s=>Quotient.out s.val
  have hβ(s:B):ActualPrimitivePseudoUpperSegmentCore.mk Q g₀ (β s)=s.val:=Quotient.out_eq _
  have hI(s:B):startIsl Q g₀ (β s)=eqv I:=by
    have he:s.val∈B:=s.property
    have h:=he.1
    rw[←hβ s] at h
    change (fineEquiv Q Ex W.projCover).symm (startIsl Q g₀ (β s))=I at h
    exact ((fineEquiv Q Ex W.projCover).apply_symm_apply _).symm.trans (congrArg eqv h)
  have hSel(s:B):PseudoPrepared.projection hd C H D A b hneq Q (ActualPrimitiveSourceSegmentClasses.mk Q.Hs Q.Ls
      (sourceRep Q g₀ f₀ hComp W.Fcov W.Fproper Ex (β s)))=some α:=by
    have h:=s.property.2
    rw[←hβ s] at h
    exact h
  let s':B:=⟨s₀,hs₀⟩
  let γ:J→trimmed H Q.L Q.r:=projectionThin Q g₀∘(β s').path
  have hγ:Continuous γ:=(actual_thin_projection_cover Q g₀ W.projCover gP).2.continuous.comp (β s').proper.continuous
  have hProj(s:B):PHom (projectionThin Q g₀∘(β s).path) γ:=
    actual_common_projection_phom Q Ex u W (β s) (β s') α (hSel s) (hSel s')
  have hLow:∃r>0,∀t:J,(t:ℝ)<r→γ t∈endSet Q (some (phase (eqv I).1)):=by
    have hi:(β s').src=(eqv I).1:=congrArg Sigma.fst (hI s')
    rw[←hi]
    exact (β s').start
  obtain ⟨i,g,hg⟩:=GeneralMultibrot.ActualPrimitivePseudoIslandLabels.actual_isl_surj Q u Ex (eqv I)
  have hi:i=I.1:=by
    have h:=congrArg Sigma.fst hg
    exact h
  have hFib(y:X₀):((eqv I).2.val∩g₀⁻¹'{y}).encard≤Nat.card ↥(H₀ I.1):=by
    rw[←hg,←hi]
    exact GeneralMultibrot.ActualPrimitivePseudoIslandLabels.actual_isl_fiber_bound Q u Ex i g y
  have hBnd:=actual_upper_classes_common_target_count Q g₀ W.projCover gP Ex (eqv I) B β hβ hI γ hγ hProj hLow
    (Nat.card ↥(H₀ I.1)) hFib
  rw[show (BB).ov (dn I)=I.1 from actual_fine_down_phase Q u I,actual_base_local_group Q hD]
  exact hBnd

end GeneralMultibrot.ActualPrimitivePseudoCoverLabels
