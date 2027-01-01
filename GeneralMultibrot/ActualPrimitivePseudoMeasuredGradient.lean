/- Genuine selected source-coordinate gradient and crossed-leaf
coarea on exactly the same corrected physical Galois Flow.
The upper distortion is the finite horizon Λ, not Λ², and exact
transverse mass is preserved. Source-only integration. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow
public import GeneralMultibrot.ActualPrimitiveRealLiteralGradient
public import GeneralMultibrot.ActualPrimitivePseudoGradientTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoIndexedLift GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow
open GeneralMultibrot.ActualPrimitiveMeasuredInclusion GeneralMultibrot.ActualPrimitivePseudoCertifiedMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoGaloisFrame GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePseudoRegularCover
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField
open GeneralMultibrot.ActualPrimitiveFiniteRealLiftFlow GeneralMultibrot.ActualPrimitivePseudoLiftFlowMeasureTransport
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitiveRealLiteralGradient GeneralMultibrot.ActualPrimitivePseudoGradientTransport
open GeneralMultibrot.ActualPrimitivePseudoFiniteFlowCoarea
namespace GeneralMultibrot.ActualPrimitivePseudoMeasuredGradient
set_option maxHeartbeats 4000000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf := Q.W.data.mLeaf
local instance : StandardBorelSpace Q.W.data.Leaf := Q.W.borel
local instance : IsFiniteMeasure Q.W.data.μ := Q.W.data.finμ
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {F:S→↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)}{e:ℕ}(hF:IsCoveringMap F)
variable (T:ℕ→Chart F e)(hT:∀z:↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer),∃k,z∈(T k).U)
variable {G:S→ℂ}(hG:Continuous G)(hComp:∀z:S,G z=(criticalIter d c∘φ)^[τ*p] (F z).val)
variable (hLoc:∀z:S,∃N∈𝓝 z,InjOn G N)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ y,((B∩G⁻¹'{y}).encard:ℝ≥0∞))
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]
local notation "L₀"=>Q.W.data.Leaf×Fin e
local notation "μ₀"=>Q.W.data.μ.prod (Measure.count:Measure (Fin e))
local notation "X₀"=>ActualPrimitivePseudoMeasuredFlow.X (D:=D) (e:=e)

def repeatedOriginal (i:Fin (m*e)):ℂ→ℂ:=D.q (η (m:=m) (e:=e) i).1
theorem repeated_orig_hol(i:Fin (m*e)):DifferentiableOn ℂ (repeatedOriginal (D:=D) i)
    (GeneralMultibrot.FoliatedRectangleFlow.Bx (X₀ i)):=D.rect.hol _
theorem repeated_orig_inj(i:Fin (m*e)):InjOn (repeatedOriginal (D:=D) i)
    (GeneralMultibrot.FoliatedRectangleFlow.Bx (X₀ i)):=D.rect.inj _

def physicalFactor (F:S→↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)):S→ℂ:=fun z=>(F z).val

theorem actual_physical_orig (z:sweptDom (e:=e) Q):
    physicalFactor (d:=d) (p:=p) (τ:=τ) (c:=c) (φ:=φ) (U:=U) Q F
      (ActualPrimitivePseudoMeasuredFlow.lift Q hF T hT z)=
      repeatedOriginal (D:=D) z.val.1.1 (coord z.val):=by
  change (F (actualField (d:=d) (p:=p) (τ:=τ) (c:=c) (φ:=φ) (U:=U) Q hF T hT ⟨split (m:=m) (e:=e) z.val,z.property⟩)).val=_
  rw [actual_field_projection]
  rfl

theorem actual_factor_regular (z:ℂ)(hz:z∈GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer):
    ∃A:ℂ≃L[ℝ]ℂ,HasFDerivAt F₀ (A:ℂ→L[ℝ]ℂ) z∧QR Λ (A:ℂ→L[ℝ]ℂ):=Q.QRder z hz.2

theorem actual_transverse_embed:MeasurableEmbedding (transverseCoord (e:=e) Q):=
  (transverse_coord_measurable (e:=e) Q).measurableEmbedding (transverse_coord_inj (e:=e) Q)

theorem actual_transverse_exact:
    Measure.map (transverseCoord (e:=e) Q) μ₀=
      (lm X₀).restrict (range (transverseCoord (e:=e) Q)):=
  actual_up_coord_mass_exact D.X (η (m:=m) (e:=e))
    (actual_good_horizontal_mass D.rect.nonneg Q.W.J₀ Q.W.Ebad Q.W.Em Q.W.En).1
    Q.W.coord Q.W.coord_meas Q.W.μ_coord

theorem actual_lm_finite : IsFiniteMeasure (lm (ActualPrimitivePseudoMeasuredFlow.X (D:=D) (e:=e))):=inferInstance

/-- Actual gradient on precisely the swept positions of the selected
original leaf labels; all factors in its density are physical
holomorphic chart derivatives. -/
def ugrad (z₀:S)(L:Set L₀):S→ℝ≥0∞:=
  literalGrad (ActualPrimitivePseudoMeasuredFlow.lift Q hF T hT) z₀
    (repeatedOriginal (D:=D) (e:=e)) F₀ (transverseCoord (e:=e) Q '' L)

include hG hComp hLoc hA in
theorem actual_ugrad_energy (z₀:S)(L:Set L₀)(hL:MeasurableSet L):
    Measurable (ugrad Q hF T hT z₀ L)∧
    ∫⁻z,(ugrad Q hF T hT z₀ L z)^2 ∂AS≤ENNReal.ofReal Λ*μ₀ L:=by
  have hImg:MeasurableSet (transverseCoord (e:=e) Q '' L):=(actual_transverse_embed Q).measurableSet_image.2 hL
  have hP:=actual_literal_gradient_energy (swept_domain_measurable (e:=e) Q)
    (ActualPrimitivePseudoMeasuredFlow.lift Q hF T hT) (ActualPrimitivePseudoMeasuredFlow.lift_measurable Q hF T hT)
    (ActualPrimitivePseudoMeasuredFlow.lift_injective Q hF T hT) z₀ X₀
    (repeatedOriginal (D:=D) (e:=e)) F₀ Q.Λpos (sourceOpen (τ:=τ) Q.O.outer hd) Q.smoothF.contDiffOn
    hG (continuous_subtype_val.comp hF.continuous) hComp (actual_factor_regular Q) (fun z=>(F z).property)
    hLoc hA (repeated_orig_hol (D:=D) (e:=e)) (repeated_orig_inj (D:=D) (e:=e)) (box Q)
    (actual_physical_orig Q hF T hT) (transverseCoord (e:=e) Q '' L) hImg
  have hM:=actual_image_mass (transverseCoord (e:=e) Q) (actual_transverse_embed Q) (actual_transverse_exact Q) L
  exact ⟨hP.1,hP.2.trans_eq (congrArg (fun x=>ENNReal.ofReal Λ*x) hM)⟩

include hG hComp hLoc hA in
theorem actual_ugrad_coarea (z₀:S)(L L':Set L₀)(hL:MeasurableSet L)(hL':MeasurableSet L')
    (γ:S≃ₜS)(hγ:∀z,G (γ z)=G z):
    (Measure.prod μ₀ μ₀) {z | z.1∈L∧z.2∈L'∧∃t∈udom Q z.1,∃t'∈udom Q z.2,
      (uflow Q hF T hT hG hComp hLoc hA z₀).pos (z.1,t)=γ ((uflow Q hF T hT hG hComp hLoc hA z₀).pos (z.2,t'))}≤
    ∫⁻z,ugrad Q hF T hT z₀ L z*ugrad Q hF T hT z₀ L' (γ.symm z) ∂AS:=by
  let qC:=transverseCoord (e:=e) Q
  letI : IsFiniteMeasure (lm X₀):=actual_lm_finite (D:=D) (e:=e)
  have hImg:MeasurableSet (qC '' L):=(actual_transverse_embed Q).measurableSet_image.2 hL
  have hImg':MeasurableSet (qC '' L'):=(actual_transverse_embed Q).measurableSet_image.2 hL'
  let pos₀:=ActualPrimitiveFiniteRealLiftFlow.pos (ActualPrimitivePseudoMeasuredFlow.lift Q hF T hT) z₀
  let dom₀:=rowDom (sweptDom (e:=e) Q)
  have hOuter:=actual_pull_crossing_le qC (actual_transverse_embed Q) (actual_transverse_exact Q) pos₀ dom₀ γ.toMeasurableEquiv L L'
  have hEnergy:=actual_literal_crossing (swept_domain_measurable (e:=e) Q)
    (ActualPrimitivePseudoMeasuredFlow.lift Q hF T hT) (ActualPrimitivePseudoMeasuredFlow.lift_measurable Q hF T hT)
    (ActualPrimitivePseudoMeasuredFlow.lift_injective Q hF T hT) z₀ X₀
    (repeatedOriginal (D:=D) (e:=e)) F₀ Q.Λpos (sourceOpen (τ:=τ) Q.O.outer hd) Q.smoothF.contDiffOn
    hG (continuous_subtype_val.comp hF.continuous) hComp (actual_factor_regular Q) (fun z=>(F z).property)
    hLoc hA (repeated_orig_hol (D:=D) (e:=e)) (repeated_orig_inj (D:=D) (e:=e)) (box Q)
    (actual_physical_orig Q hF T hT) (qC '' L) (qC '' L') hImg hImg' γ hγ
  exact hOuter.trans hEnergy
end GeneralMultibrot.ActualPrimitivePseudoMeasuredGradient
