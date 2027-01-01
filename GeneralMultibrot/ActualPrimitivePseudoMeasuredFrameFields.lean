/- Same-atlas corrected measured Galois half of the retained Cover.
The actual chosen finite frame and factor charts, real Flow and
inverse-gradient coarea are preserved together. No assertion of
the remaining upper path/topology Cover fields is made here.
Source-only until the literal corrected Prepared cone is restored. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoMeasuredFlowTest
public import GeneralMultibrot.ActualPrimitivePseudoMeasuredGradient
public import GeneralMultibrot.ActualPrimitivePseudoFrameChart
public import GeneralMultibrot.ActualPrimitiveNormalizedActualFlow
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric MeasureTheory
open scoped ENNReal Classical
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow GeneralMultibrot.ActualPrimitivePseudoMeasuredFlowTest
open GeneralMultibrot.ActualPrimitivePseudoMeasuredGradient GeneralMultibrot.ActualPrimitivePseudoFrameChart
open GeneralMultibrot.ActualPrimitivePseudoFrameDeck GeneralMultibrot.ActualPrimitivePseudoGaloisFrame GeneralMultibrot.ActualPrimitivePseudoFrameSelection
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitiveNormalizedActualFlow
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePseudoWalkBaseAssembly GeneralMultibrot.ActualPrimitivePseudoFullBaseAssembly
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
namespace GeneralMultibrot.ActualPrimitivePseudoMeasuredFrameFields
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3800000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
local instance : MeasurableSpace Q.W.data.Leaf := Q.W.data.mLeaf
local instance : StandardBorelSpace Q.W.data.Leaf := Q.W.borel
local instance : IsFiniteMeasure Q.W.data.μ := Q.W.data.finμ
local notation "O₀"=>Q.O.outer
local notation "π₀"=>π (τ:=τ) O₀
local notation "baseX"=>commonPoint (τ:=τ) O₀
local notation "hp₀"=>covered (τ:=τ) O₀ hd
local notation "G₀"=>globalGroup (τ:=τ) O₀ hd
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) O₀
variable {n:ℕ}(u:Fin (n+1)≃↥(Sheet (τ:=τ) (Q.O.outer)))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=n) u)
local notation "f₀"=>factor (P:=π₀) (x₀:=baseX) (m:=n) u
local notation "G"=>physicalProjection O₀ u
local notation "e"=>factDegree O₀ hd u
local notation "L₀"=>Q.W.data.Leaf×Fin e
local notation "μ₀"=>Q.W.data.μ.prod (Measure.count:Measure (Fin e))
variable (B:FrameData (Q.O.outer) hd u)
variable (T:ℕ→Chart (factor (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=n) u) (factDegree (Q.O.outer) hd u))(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) (Q.O.outer)),∃k,z∈(T k).U)
variable (z₀:(↥(Regular (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=n) u)))

/-- Enlarging the finite metric constant does not change a single
actual position or speed. The lower normalized AN and the upper
unnormalized actual frame AS are distinct. -/
def coverFlow : (letI : PolishSpace S₀ := B.polish; letI : MeasurableSpace S₀ := B.mS; letI : BorelSpace S₀ := B.borelS; Flow μ₀ B.AS (ENNReal.ofReal κ)) := by
  letI : PolishSpace S₀ := B.polish
  letI : MeasurableSpace S₀ := B.mS
  letI : BorelSpace S₀ := B.borelS
  exact enlarge (uflow Q B.Fcov T hT B.Gcont B.comm B.Glocal B.area z₀)
    (ENNReal.ofReal_le_ofReal Q.Λle)

include Ex in
/-- All the measured fields on the same actual cover and same true
finite atlas, ready for the proper-class/finite topology assembly. -/
theorem actual_same_atlas_measured_fields:
    letI : PolishSpace S₀ := B.polish
    letI : MeasurableSpace S₀ := B.mS
    letI : BorelSpace S₀ := B.borelS
    (∀σ:G₀,Measurable (deck hp₀ u σ:S₀→S₀)) ∧
    (∀σ:G₀,∀x:S₀,G (deck hp₀ u σ x)=G x) ∧
    (∀x y:S₀,G x=G y→∃σ:G₀,deck hp₀ u σ x=y) ∧
    (∀ℓ:L₀,∀j:Fin ((Q.W.data.W ℓ.1).n),
      Ioo ((Q.W.data.W ℓ.1).left j) ((Q.W.data.W ℓ.1).right j)⊆udom Q ℓ) ∧
    InjOn (coverFlow Q u B T hT z₀).pos {z:L₀×ℝ|z.2∈udom Q z.1} ∧
    (∀α:A.Arc,∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻ y,ρ y^2)≤ENNReal.ofReal (A.X α+3) ∧
      ∀ℓ:L₀,∀j:Fin ((Q.W.data.W ℓ.1).n),
        PseudoPrepared.projection hd C H D A b hneq Q (actualSeg Q.Hs Q.Ls Q.Es Q.e (pseudoPrimaryIndex (τ:=τ) hd Q.e Q.W.data.start)
          Q.W.data.g Q.W.data.W ℓ.1 j)=some α→
        1≤(coverFlow Q u B T hT z₀).len (ρ∘G) ℓ (Ioo ((Q.W.data.W ℓ.1).left j) ((Q.W.data.W ℓ.1).right j))) ∧
    (∀L:Set L₀,MeasurableSet L→Measurable (ugrad Q B.Fcov T hT z₀ L)∧
      ∫⁻x,(ugrad Q B.Fcov T hT z₀ L x)^2∂B.AS≤ENNReal.ofReal κ*μ₀ L) ∧
    (∀L L':Set L₀,MeasurableSet L→MeasurableSet L'→∀σ:G₀,
      ((μ₀).prod μ₀) {z|z.1∈L∧z.2∈L'∧∃t∈udom Q z.1,∃s∈udom Q z.2,
        (coverFlow Q u B T hT z₀).pos (z.1,t)=deck hp₀ u σ ((coverFlow Q u B T hT z₀).pos (z.2,s))}≤
        ∫⁻x,ugrad Q B.Fcov T hT z₀ L x*ugrad Q B.Fcov T hT z₀ L' ((deck hp₀ u σ).symm x)∂B.AS):=by
  letI : PolishSpace S₀ := B.polish
  letI : MeasurableSpace S₀ := B.mS
  letI : BorelSpace S₀ := B.borelS
  refine ⟨fun σ=>(deck hp₀ u σ).continuous.measurable,?_,?_,?_,?_,?_,?_,?_⟩
  · intro σ x;exact congrArg Subtype.val ((GeneralMultibrot.ActualPrimitivePseudoFrameDeck.actual_frame_deck_fiber O₀ hd u σ x))
  · intro x y hxy;exact actual_frame_deck_transitive O₀ hd u x y (Subtype.ext hxy)
  · exact actual_piece_udom Q
  · exact uflow_injective Q B.Fcov T hT B.Gcont B.comm B.Glocal B.area z₀
  · exact actual_utest Q B.Fcov T hT B.Gcont B.comm B.Glocal B.area Ex z₀
  · intro L hL
    obtain ⟨hm,hE⟩:=actual_ugrad_energy Q B.Fcov T hT B.Gcont B.comm B.Glocal B.area z₀ L hL
    exact ⟨hm,hE.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal Q.Λle) le_rfl)⟩
  · intro L L' hL hL' σ
    exact actual_ugrad_coarea Q B.Fcov T hT B.Gcont B.comm B.Glocal B.area z₀ L L' hL hL'
      (deck hp₀ u σ) (fun x=>congrArg Subtype.val ((GeneralMultibrot.ActualPrimitivePseudoFrameDeck.actual_frame_deck_fiber O₀ hd u σ x)))
end GeneralMultibrot.ActualPrimitivePseudoMeasuredFrameFields
