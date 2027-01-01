/- Recovery reconstruction: complete physical measured canonical
diagram on the GIVEN marked system, all-index incidence and exact
positive support topology. The identical full marked D/rectangles
can be used both for escape walks and retained H1/H4 selection. -/
module
public import GeneralMultibrot.ActualALChosenFullDiagram
public import GeneralMultibrot.PrimitiveActualCompleteArcsDistinct
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex MeasureTheory
open scoped Classical ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem
open GeneralMultibrot.PrimitiveCanonicalFullDiagram GeneralMultibrot.PrimitiveCanonicalLeafRealization
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitivePhysicalExteriorRank
open GeneralMultibrot.CanonicalActualFullMarkedPhysicalDiagram GeneralMultibrot.PrimitiveActualCompleteArcsDistinct
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.FoliatedRectangleFlow
namespace GeneralMultibrot.ActualALCompleteFixedDiagram
set_option autoImplicit false
set_option maxHeartbeats 2800000

/-- Choose the full marked replacement first, then count genuine
positive-width representatives of this same D. No truncated 3p
list nor independently selected rectangle is used. -/
theorem actual_complete_fixed_diagram {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    (L:PhysicalHoles U K)(B:MarkedSystem U K)
    (hUb:Bornology.IsBounded U)(hUs:IsSimplyConnected U)
    (hConn:∀i,IsPreconnected (K i))(hFull:∀i,IsPreconnected (K i)ᶜ)
    (hNon:∀i,(K i).Nontrivial):
    ∃(m:ℕ)(a:Fin m→Arc B.P B.h)(D:MeasuredCanonicalFamily B.S a),
      m≤14*p∧Fintype.card {i:Fin m//0<D.X i}+3≤3*p∧
      (∀i j,i≠j→¬(a i).Rel B.S.pos (a j))∧
      (∀b:Arc B.P B.h,2<b.wid→∃i,b.Rel B.S.pos (a i)∧0<D.X i)∧
      (∀e,∑k,incid a k e*D.X k≤1/B.h e)∧
      (∑e,(1/B.h e-∑k,incid a k e*D.X k)≤53*p)∧
      ∃M:∀i,FullMarkedFlower B.S (a i),
        (∀i,D.R i=(M i).M.R)∧
        (∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF U K (a i).e,(D.q i)⁻¹'O∈𝓝[Bx (D.X i)] (x:ℂ))∧
        ∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF U K (a i).f,(D.q i)⁻¹'O∈𝓝[Bx (D.X i)] ((x:ℂ)+I):=by
  obtain ⟨m,a,D₀,hm,hneq,hComplete,hInc,hErr⟩:=full_measured_diagram B.S L.openDomain L.two
    (L.core_area B.S B.conn B.exhaust B.outerTurn B.innerTurn)
  obtain ⟨D,M,hX,hR,hLo,hHi⟩:=actual_full_measured_family_preserves_width D₀ hneq
  obtain ⟨S⟩:=actual_low_system L B.S B.exhaust
  have hRank:=actual_exterior_homology_rank L hUb hUs hConn hFull hNon
  have hCard:=complete_positive_card B.S D S L.openDomain (physical_end_avoids_compact L) hneq L.two hRank
  refine ⟨m,a,D,hm,hCard,hneq,?_,?_,?_,M,hR,hLo,hHi⟩
  · intro b hb
    obtain ⟨i,hi,hPos⟩:=hComplete b hb
    exact ⟨i,hi,(hX i).symm ▸ hPos⟩
  · intro e
    simp_rw[hX]
    exact hInc e
  · simp_rw[hX]
    exact hErr

end GeneralMultibrot.ActualALCompleteFixedDiagram
