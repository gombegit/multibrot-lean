/-
Private general-degree Multibrot. Actual physical finite measured
canonical diagram with BOTH complete compact ideal approach and
simultaneous residual ideal deficit for the very same retained class
list. Each actual class keeps its intrinsic width under the genuine
choice of completely marked quadrilateral; no artificial geometric
replacement or separate light-class selection.
-/
module
public import GeneralMultibrot.CanonicalActualIdealDeficit
public import GeneralMultibrot.CanonicalFullMeasuredMarkedFamily

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory Bornology
open scoped ENNReal Real
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalCoreArea
noncomputable section
namespace GeneralMultibrot.CanonicalActualFullMarkedPhysicalDiagram
set_option maxHeartbeats 1800000

/-- The genuine fully marked replacement preserves every actual
trimmed intrinsic width. -/
theorem actual_full_measured_family_preserves_width {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}{H:Sys Y N P h}{m:ℕ}{a:Fin m→Arc P h}
    (D₀:MeasuredCanonicalFamily H a)(hneq:∀i j,i≠j→¬(a i).Rel H.pos (a j)):
    ∃D:MeasuredCanonicalFamily H a,∃M:∀i,FullMarkedFlower H (a i),
      (∀i,D.X i=D₀.X i)∧(∀i,D.R i=(M i).M.R)∧
      (∀i x,x∈Ioo 0 (D.X i)→∀O∈N (a i).e,(D.q i)⁻¹'O∈𝓝[Bx (D.X i)] (x:ℂ))∧
      ∀i x,x∈Ioo 0 (D.X i)→∀O∈N (a i).f,(D.q i)⁻¹'O∈𝓝[Bx (D.X i)] ((x:ℂ)+I):=by
  obtain ⟨D,M,hR,hLow,hHigh⟩:=actual_full_measured_marked_family H a hneq
  refine ⟨D,M,?_,hR,hLow,hHigh⟩
  intro i
  rw [D.width_eq,D₀.width_eq,←(D.R i).wid,←(D₀.R i).wid]

/-- A fully actual geometry-to-metric diagram for the physical
bounded multi-hole domain. Counts, complete class incidence, positive
rectangle weights and actual ideal side compact neighborhood limits
all hold simultaneously. No LC and no uniform width assumption. -/
theorem actual_full_marked_physical_diagram {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
    (L:PhysicalHoles U K)(hUb:IsBounded U)(hUs:IsSimplyConnected U)
    (hconn:∀i,IsPreconnected (K i))(hfull:∀i,IsPreconnected (K i)ᶜ)
    (hn:∀i,(K i).Nontrivial):
    ∃ (P:Option (Fin p)→ℂ→ℂ)(h:Option (Fin p)→ℝ)
      (A:Sys (physicalDomain U K) (physicalF U K) P h)
      (m:ℕ)(B:Fin m→Arc P h)(D:MeasuredCanonicalFamily A B)(J:Finset (Fin m)),
      J.card≤3*p ∧ (∀a b,a≠b→¬(B a).Rel A.pos (B b))∧
      (∀b:Arc P h,2<b.wid→∃i,b.Rel A.pos (B i))∧
      (∀e,∑k∈J,incid B k e*D.X k≤1/h e)∧
      (∑e,(1/h e-∑k∈J,incid B k e*D.X k)≤53*p)∧
      (∀e,1/h e-∑k∈J,incid B k e*(B k).ell≤53*p)∧
      (∃M:∀i,FullMarkedFlower A (B i),∀i,D.R i=(M i).M.R)∧
      (∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF U K (B i).e,(D.q i)⁻¹'O∈𝓝[Bx (D.X i)] (x:ℂ))∧
      ∀i x,x∈Ioo 0 (D.X i)→∀O∈physicalF U K (B i).f,(D.q i)⁻¹'O∈𝓝[Bx (D.X i)] ((x:ℂ)+I):=by
  obtain ⟨P,h,A,m,B,D₀,J,hJ,hneq,hComplete,hinc,herr,hIdeal⟩:=
    actual_physical_finite_diagram_with_ideal_deficit L hUb hUs hconn hfull hn
  obtain ⟨D,M,hX,hR,hLow,hHigh⟩:=actual_full_measured_family_preserves_width D₀ hneq
  refine ⟨P,h,A,m,B,D,J,hJ,hneq,hComplete,?_,?_,hIdeal,⟨M,hR⟩,hLow,hHigh⟩
  · intro e;simp_rw [hX];exact hinc e
  · simp_rw [hX];exact herr

end GeneralMultibrot.CanonicalActualFullMarkedPhysicalDiagram
