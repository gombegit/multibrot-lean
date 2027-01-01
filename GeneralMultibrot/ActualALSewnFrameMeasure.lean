/- Recovery reconstruction: true connected regular Galois frame of
the sewn return, its finite proper factor and physical area measure
derived from the existing generic covering measure theorem. -/
module
public import GeneralMultibrot.ActualALSewnUpperFrameLabels
public import GeneralMultibrot.ActualPrimitiveFactorCoverChain
public import GeneralMultibrot.ActualPrimitiveMeasurableLiftChain
public import GeneralMultibrot.GaloisMeasure
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.GaloisFrameCover GeneralMultibrot.GaloisMeasure
open GeneralMultibrot.ActualPrimitivePhysicalFactorCover GeneralMultibrot.ActualPrimitiveFiniteCoverFactorProper
open GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualALSewnFrameMeasure
set_option maxHeartbeats 3000000
variable {d t e:ℕ}{c:ℂ}{Y Y' K K':Set ℂ}
variable {A:FilledEnd Y K}{B:FilledEnd Y' K'}
variable {R:MarkedReturn A B ((criticalIter d c)^[t]) e}(D:RegularData R)(w:target R)

include D in
theorem actual_sewn_whole_frame (he:0<e):
    ∃n:ℕ,∃u:Fin (n+1)≃Sheet w,n+1=e:=by
  letI:Finite (Sheet w):=(D.fiberFinite w).to_subtype
  letI:Fintype (Sheet w):=Fintype.ofFinite _
  have hN:Fintype.card (Sheet w)=e:=by rw[←Nat.card_eq_fintype_card];exact D.fiberCard w
  let n:=e-1
  have hn:n+1=e:=by dsimp[n];omega
  let U:Fin (n+1)≃Fin (Fintype.card (Sheet w)):=finCongr (hn.trans hN.symm)
  exact ⟨n,U.trans (Fintype.equivFin (Sheet w)).symm,hn⟩

variable [LocallyPathConnectedSpace (target R)]
variable {n:ℕ}(u:Fin (n+1)≃Sheet w)
local notation "π"=>GeneralMultibrot.PrimitiveActualGaloisFactor.projection u
def physicalProjection (z:Regular u):ℂ:=(π z).val

include D
theorem actual_frame_projection_finite(x:target R):(π⁻¹'{x}).Finite:=
  actual_regular_frame_finite u D.fiberFinite x

theorem actual_frame_factor_cover:
    IsProperMap (factor u)∧IsCoveringMap (factor u):=
  actual_regular_factor_covering D.cover u D.fiberFinite

theorem actual_frame_projection_proper:IsProperMap π:=
  actual_finite_cover_proper (projection_cover D.cover u) (actual_frame_projection_finite D w u)

theorem actual_frame_polish:PolishSpace (Regular u):=by
  letI:PolishSpace (source R):=D.sourceOpen.polishSpace
  letI:PolishSpace (target R):=D.targetOpen.polishSpace
  exact regular_frame_component_polish D.cover (baseFrame u).val

theorem actual_frame_physical_area :
    letI:PolishSpace (Regular u):=actual_frame_polish D w u
    letI:MeasurableSpace (Regular u):=borel _
    letI:BorelSpace (Regular u):=⟨rfl⟩
    ∃m:Measure (Regular u),∀S:Set (Regular u),MeasurableSet S→
      m S=∫⁻ z:ℂ,((S∩physicalProjection w u ⁻¹' {z}).encard:ℝ≥0∞) ∂volume:=by
  letI:PolishSpace (Regular u):=actual_frame_polish D w u
  letI:MeasurableSpace (Regular u):=borel _
  letI:BorelSpace (Regular u):=⟨rfl⟩
  have hC:Continuous (physicalProjection w u):=continuous_subtypeVal.comp (projection_cover D.cover u).continuous
  have hInj:∀x:Regular u,∃V∈𝓝 x,InjOn (physicalProjection w u) V:=by
    intro x
    obtain ⟨E,hx,hE⟩:=(projection_cover D.cover u).isLocalHomeomorph x
    refine ⟨E.source,E.open_source.mem_nhds hx,?_⟩
    intro a ha b hb he
    apply E.injOn ha hb
    rw[←hE]
    exact Subtype.ext he
  exact exists_area hC hInj volume

end GeneralMultibrot.ActualALSewnFrameMeasure
