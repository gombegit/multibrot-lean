/-
SPDX-License-Identifier: Apache-2.0
Actual complete primitive canonical arc diagram: every positive
canonical wide class appears, the positive support cardinal has
the exact topological ≤3(p−1) bound, and actual end incidence and
deficit are certified. No discarded positive-width class remains.
-/
module
public import GeneralMultibrot.PrimitiveCanonicalLeafRealization
public import GeneralMultibrot.PrimitivePhysicalExteriorRank
public import GeneralMultibrot.PrimitiveActualArcBookkeeping

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.PrimitiveCanonicalFullDiagram
open GeneralMultibrot.PrimitiveCanonicalLeafRealization GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.PrimitivePhysicalExteriorRank
open scoped Classical ENNReal Real
namespace GeneralMultibrot.PrimitiveActualCompleteDiagram
noncomputable section
set_option maxHeartbeats 3500000

/-- The complete, rather than truncated, physical canonical diagram
has at most 3(p−1) actual positive-width unoriented classes. This is
an actual exterior theorem for all disjoint nontrivial compact full
connected physical phase sets. -/
theorem actual_complete_diagram {p : ℕ} {U : Set ℂ} {K : Fin p→Set ℂ}
    (L : PhysicalHoles U K) (hUb : Bornology.IsBounded U) (hUs : IsSimplyConnected U)
    (hconn : ∀ i,IsPreconnected (K i)) (hfull : ∀ i,IsPreconnected (K i)ᶜ)
    (hn : ∀ i,(K i).Nontrivial) :
    ∃ (P : Option (Fin p)→ℂ→ℂ) (h : Option (Fin p)→ℝ)
      (H : Sys (physicalDomain U K) (physicalF U K) P h)
      (m : ℕ) (a : Fin m→Arc P h) (D : MeasuredCanonicalFamily H a),
      Fintype.card {i : Fin m // 0<D.X i}+3≤3*p ∧
      (∀ i j,i≠j→¬(a i).Rel H.pos (a j)) ∧
      (∀ b : Arc P h,2<b.wid→∃ i,b.Rel H.pos (a i)∧0<D.X i) ∧
      (∀ e,∑ k,incid a k e*D.X k≤1/h e) ∧
      ∑ e,(1/h e-∑ k,incid a k e*D.X k)≤53*p := by
  obtain ⟨P,h,H,hc,E,hOuter,hInner⟩ := actual_physical_end_system L hUb hUs hconn hfull hn
  obtain ⟨m,a,D,_,hneq,hcomplete,hinc,herr⟩ := full_measured_diagram H L.openDomain L.two
    (L.core_area H hc E hOuter hInner)
  obtain ⟨S⟩ := actual_low_system L H E
  have hRank := actual_exterior_homology_rank L hUb hUs hconn hfull hn
  exact ⟨P,h,H,m,a,D,
    complete_positive_card H D S L.openDomain (physical_end_avoids_compact L) hneq L.two hRank,
    hneq,hcomplete,hinc,herr⟩

end
end GeneralMultibrot.PrimitiveActualCompleteDiagram
