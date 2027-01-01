/- Literal measured corrected Galois prefix Flow. Real QR derivative
rather than false complex differentiability; same physical AS and
same Borel source rectangle coordinates. Source-only pending central
generic dependency compilation. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoIndexedLift
public import GeneralMultibrot.ActualPrimitivePseudoLiftFlowMeasureTransport
public import GeneralMultibrot.ActualPrimitiveFiniteRealLiftFlow
public import GeneralMultibrot.ActualPrimitivePseudoGlobalHorizonQR
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular GeneralMultibrot.ActualPrimitivePseudoIndexedLift
open GeneralMultibrot.ActualPrimitiveMeasuredInclusion GeneralMultibrot.ActualPrimitivePseudoCertifiedMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitivePseudoIndexedLiftField
open GeneralMultibrot.ActualPrimitiveFiniteRealLiftFlow GeneralMultibrot.ActualPrimitivePseudoLiftFlowMeasureTransport
open GeneralMultibrot.ActualPrimitivePseudoQR GeneralMultibrot.ActualPrimitivePseudoGlobalHorizonQR GeneralMultibrot.ActualPrimitiveQRRectangleComposition
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow
set_option maxHeartbeats 2700000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf := Q.W.data.mLeaf
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]
variable {S:Type}[TopologicalSpace S][PolishSpace S][MeasurableSpace S][BorelSpace S]
variable {F:S→↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)}{e:ℕ}(hF:IsCoveringMap F)
variable (T:ℕ→Chart F e)(hT:∀z:↥(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer),∃k,z∈(T k).U)
local notation "L₀"=>Q.W.data.Leaf

abbrev η : Fin (m*e)≃Fin m×Fin e:=finProdFinEquiv.symm
def split (z : ((Fin (m*e) × ℝ) × ℝ)):(Fin m×Fin e)×(ℝ×ℝ):=(η (m:=m) (e:=e) z.1.1,(z.1.2,z.2))
theorem split_measurable:Measurable (split (m:=m) (e:=e)):=
  ((measurable_of_finite (η (m:=m) (e:=e))).comp (measurable_fst.comp measurable_fst)).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
theorem split_injective:Injective (split (m:=m) (e:=e)):=by
  intro z z' he
  exact Prod.ext (Prod.ext ((η (m:=m) (e:=e)).injective (congrArg Prod.fst he))
    (congrArg (fun (w : (Fin m × Fin e) × (ℝ × ℝ)) =>w.2.1) he)) (congrArg (fun (w : (Fin m × Fin e) × (ℝ × ℝ)) =>w.2.2) he)

def sweptDom : Set ((Fin (m*e) × ℝ) × ℝ):=split (m:=m) (e:=e) ⁻¹' domain (n:=e) (rectangleDomain Q)
theorem swept_domain_measurable:MeasurableSet (sweptDom (e:=e) Q):=
  (domain_measurable (n:=e) (rectangleDomain Q) (rectangle_domain_open Q)).preimage split_measurable
def lift (z:sweptDom (e:=e) Q):S:=actualField (d:=d) (p:=p) (τ:=τ) (c:=c) (φ:=φ) (U:=U) Q hF T hT ⟨split (m:=m) (e:=e) z.val,z.property⟩
theorem lift_measurable:Measurable (lift Q hF T hT):=
  (actual_field_measurable Q hF T hT).comp ((split_measurable.comp measurable_subtype_coe).subtype_mk)
theorem lift_injective:Injective (lift Q hF T hT):=by
  intro z w he
  exact Subtype.ext (split_injective (congrArg Subtype.val (actual_field_injective Q hF T hT he)))

def X (i:Fin (m*e)):ℝ:=D.X (η (m:=m) (e:=e) i).1
def f (i:Fin (m*e)):ℂ→ℂ:=F₀∘D.q (η (m:=m) (e:=e) i).1
theorem box (z : ((Fin (m*e) × ℝ) × ℝ))(hz:z∈sweptDom (e:=e) Q):coord (m:=m*e) z∈GeneralMultibrot.FoliatedRectangleFlow.Bx (X (D:=D) (e:=e) z.1.1):=
  actual_rectangle_box Q (η (m:=m) (e:=e) z.1.1).1 ⟨(z.1.2,z.2),hz⟩
include Q in
theorem real_diff_QR (i:Fin (m*e)):
    DifferentiableOn ℝ (f (τ:=τ) (d:=d) (p:=p) (c:=c) (φ:=φ) (D:=D) i) (GeneralMultibrot.FoliatedRectangleFlow.Bx (X (D:=D) (e:=e) i)) ∧
    ∀z∈GeneralMultibrot.FoliatedRectangleFlow.Bx (X (D:=D) (e:=e) i),QR Λ (fderiv ℝ (f (τ:=τ) (d:=d) (p:=p) (c:=c) (φ:=φ) (D:=D) i) z):=
  actual_prepared_rectangle_QR Q.smoothF (actual_pseudo_global_horizon_QR hd Q.smoothF Q.QRder)
    (GeneralMultibrot.FoliatedRectangleFlow.isOpen_Bx _) (D.rect.hol _)

variable {G:S→ℂ}(hG:Continuous G)(hComp:∀z,G z=(criticalIter d c∘φ)^[τ*p] (F z).val)
variable (hLoc:∀z:S,∃N∈𝓝 z,InjOn G N)
variable {AS:Measure S}(hA:∀B,MeasurableSet B→AS B=∫⁻ y,((B∩G⁻¹'{y}).encard:ℝ≥0∞))
include hComp in
theorem projected_lift (z:sweptDom (e:=e) Q):
    G (lift Q hF T hT z)=f (τ:=τ) (d:=d) (p:=p) (c:=c) (φ:=φ) (D:=D) z.val.1.1 (coord z.val):=by
  rw [hComp]
  change F₀ (F (actualField (d:=d) (p:=p) (τ:=τ) (c:=c) (φ:=φ) (U:=U) Q hF T hT ⟨split (m:=m) (e:=e) z.val,z.property⟩)).val=_
  rw [actual_field_projection]
  rfl

include hG hLoc hComp hA in
def repeatedFlow (z₀:S):GeneralMultibrot.PrimitiveQuantitative.Flow (lm (X (D:=D) (e:=e))) AS (ENNReal.ofReal Λ):=
  actualFlow hG hLoc hA (X (D:=D) (e:=e)) (f (τ:=τ) (d:=d) (p:=p) (c:=c) (φ:=φ) (D:=D))
    (swept_domain_measurable Q) (box Q) (lift Q hF T hT) (lift_measurable Q hF T hT)
    (lift_injective Q hF T hT) (projected_lift Q hF T hT hComp) (fun i=>(real_diff_QR Q i).1) Q.Λpos.le
    (fun i=>(real_diff_QR Q i).2) z₀

def transverseCoord (ℓ:L₀×Fin e):Fin (m*e)×ℝ:=
  actualUpCoord (η (m:=m) (e:=e)) Q.W.coord ℓ
theorem transverse_coord_measurable:Measurable (transverseCoord (e:=e) Q):=
  actual_up_coord_measurable (η (m:=m) (e:=e)) Q.W.coord Q.W.coord_meas
theorem transverse_coord_inj:Injective (transverseCoord (e:=e) Q):=by
  intro z w he
  have hh:((Q.W.coord z.1).val.1,z.2)=((Q.W.coord w.1).val.1,w.2):=
    ((η (m:=m) (e:=e)).symm).injective (congrArg Prod.fst he)
  have h1 : (Q.W.coord z.1).val.1=(Q.W.coord w.1).val.1:=congrArg (fun u:Fin m×Fin e=>u.1) hh
  have h2 : (Q.W.coord z.1).val.2=(Q.W.coord w.1).val.2:=congrArg (fun u:Fin (m*e)×ℝ=>u.2) he
  have h3 : z.2=w.2:=congrArg (fun u:Fin m×Fin e=>u.2) hh
  apply Prod.ext
  · apply Q.W.coord.injective
    apply Subtype.ext
    exact Prod.ext h1 h2
  · exact h3
theorem transverse_mass_le:
    Measure.map (transverseCoord (e:=e) Q) (Q.W.data.μ.prod (Measure.count:Measure (Fin e)))≤lm (X (D:=D) (e:=e)):=
  actual_up_coord_mass_le D.X (η (m:=m) (e:=e))
    (actual_good_horizontal_mass D.rect.nonneg Q.W.J₀ Q.W.Ebad Q.W.Em Q.W.En).1
    Q.W.coord Q.W.coord_meas Q.W.μ_coord

def udom (ℓ : Q.W.data.Leaf × Fin e):Set ℝ:={s|(transverseCoord Q ℓ,s)∈sweptDom (e:=e) Q}
theorem udom_measurable:MeasurableSet {v:(L₀×Fin e)×ℝ|v.2∈udom Q v.1}:=
  (swept_domain_measurable Q).preimage ((transverse_coord_measurable Q).comp measurable_fst |>.prodMk measurable_snd)
theorem prefix_udom (ℓ:L₀×Fin e)(s:ℝ)(hs:s∈Ioo (0:ℝ) (stop Q ℓ.1)):s∈udom Q ℓ:=by
  have he:split (m:=m) (e:=e) (transverseCoord Q ℓ,s)=((idx Q (Q.W.coord ℓ.1),ℓ.2),xy Q (Q.W.coord ℓ.1) s):=by
    simp [split,transverseCoord,actualUpCoord,merge,idx,xy]
  change split (m:=m) (e:=e) (transverseCoord Q ℓ,s)∈domain (n:=e) (rectangleDomain Q)
  rw [he]
  exact actual_prefix_in_indexed_domain Q ℓ.1 ℓ.2 s hs

include hG hLoc hComp hA in
/-- Actual Flow using precisely the original measured physical leaf
space and one copy for each genuine covering sheet. -/
def uflow (z₀:S):GeneralMultibrot.PrimitiveQuantitative.Flow (Q.W.data.μ.prod (Measure.count:Measure (Fin e))) AS (ENNReal.ofReal Λ):=
  pullback_flow (repeatedFlow Q hF T hT hG hComp hLoc hA z₀)
    (transverseCoord Q) (transverse_coord_measurable Q) (transverse_mass_le Q)

theorem position_on_domain (z₀:S)(ℓ:L₀×Fin e)(s:ℝ)(hs:s∈udom Q ℓ):
    (uflow Q hF T hT hG hComp hLoc hA z₀).pos (ℓ,s)=lift Q hF T hT ⟨(transverseCoord Q ℓ,s),hs⟩:=by
  change (transverseCoord Q ℓ,s)∈sweptDom (e:=e) Q at hs
  change pos (lift Q hF T hT) z₀ (transverseCoord Q ℓ,s)=_
  rw [pos,dif_pos hs]
theorem speed_on_domain (z₀:S)(ℓ:L₀×Fin e)(s:ℝ)(hs:s∈udom Q ℓ):
    (uflow Q hF T hT hG hComp hLoc hA z₀).speed (ℓ,s)=
      ‖fderiv ℝ (F₀∘D.q (Q.W.coord ℓ.1).val.1) (planePoint ((Q.W.coord ℓ.1).val.2,s)) I‖ₑ:=by
  change speed (sweptDom (e:=e) Q) (f (τ:=τ) (d:=d) (p:=p) (c:=c) (φ:=φ) (D:=D)) (transverseCoord Q ℓ,s)=_
  change (transverseCoord Q ℓ,s)∈sweptDom (e:=e) Q at hs
  rw [speed,indicator_of_mem hs,trueSpeed]
  simp [f,transverseCoord,actualUpCoord,merge,coord,planePoint]

/-- Actual measured lifted positions are globally injective on the
selected domain, using both the literal finite-coordinate bijection
and the actual physical covering-lift injectivity. -/
theorem uflow_injective (z₀:S):
    InjOn (uflow Q hF T hT hG hComp hLoc hA z₀).pos {v:(L₀×Fin e)×ℝ|v.2∈udom Q v.1}:=by
  intro z hz w hw he
  rw [position_on_domain Q hF T hT hG hComp hLoc hA z₀ _ _ hz,
    position_on_domain Q hF T hT hG hComp hLoc hA z₀ _ _ hw] at he
  have hh:=congrArg Subtype.val (lift_injective Q hF T hT he)
  have h1 : transverseCoord Q z.1=transverseCoord Q w.1 :=
    congrArg (fun v:(Fin (m*e)×ℝ)×ℝ=>v.1) hh
  have h2 : z.2=w.2 := congrArg (fun v:(Fin (m*e)×ℝ)×ℝ=>v.2) hh
  exact Prod.ext (transverse_coord_inj Q h1) h2

end GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow
