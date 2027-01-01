/-
SPDX-License-Identifier: Apache-2.0
The exact source Arcs of the planar unicritical primitive model.
The local width scaling and class completeness are derived from the
same genuine canonical measured diagram.
-/
module
public import GeneralMultibrot.PrimitiveActualCycleDiagram

@[expose] public section
open Set Filter Topology
open scoped Classical
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.PrimitiveActualCycleDiagram GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.PrimitiveActualCompleteArcs GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.PrimitiveActualCycleArcs
noncomputable section
set_option maxHeartbeats 2500000

/-- Source Arcs with the exact d-general local width scale and every
actual wide horizontal class, with its actual measured rectangle
index and orientation. This installs the geometric input before
retained-lift flag and flow amplification. -/
theorem actual_cycle_arcs {d p : ℕ} [NeZero p] {c : ℂ} {U : Set ℂ} {K : Fin p→Set ℂ}
    (M : PolynomialPhaseNeighborhoods d p c U K) (hd : 2≤d)
    (L : PhysicalHoles U K) (hUb : Bornology.IsBounded U) (hUs : IsSimplyConnected U)
    (hconn : ∀ i,IsPreconnected (K i)) (hfull : ∀ i,IsPreconnected (K i)ᶜ)
    (hn : ∀ i,(K i).Nontrivial) :
    ∃ (P : Option (Fin p)→ℂ→ℂ) (h : Option (Fin p)→ℝ)
      (H : Sys (physicalDomain U K) (physicalF U K) P h)
      (m : ℕ) (a : Fin m→Arc P h) (D : MeasuredCanonicalFamily H a)
      (A : Arcs p 1 (1/h (some (phase 0))) (1/h none) 53)
      (b : A.Arc→Arc P h) (idx : A.Arc→Fin m) (forward : A.Arc→Bool),
      (∀ i,(1/h (some (phase 0)))/(d:ℝ)≤A.lw i) ∧
      (∀ α,b α=if forward α then a (idx α) else (a (idx α)).rev H.pos) ∧
      (∀ α,idx (A.rev α)=idx α ∧ forward (A.rev α)= !(forward α)) ∧
      (∀ α,A.X α=D.X (idx α) ∧ A.X α=(b α).wid-2) ∧
      (∀ α,(b α).e=some (phase (A.asrc α))) ∧
      (∀ α,(b α).f=some (phase (A.atgt α))) ∧
      (∀ i,A.lw i=1/h (some (phase i))) ∧
      (∀ c : Arc P h,c.e≠none→c.f≠none→2<c.wid→∃ α,c.Eqv (b α) ∧ A.X α=c.wid-2) := by
  obtain ⟨P,h,H,R,φ,θ,k,m,a,D,E,AS,B,hsc,hcard,hneq,hcomplete,hinc,herr⟩ :=
    actual_cycle_complete_diagram M hd L hUb hUs hconn hfull hn
  have hW : 0<1/h (some (phase 0)) := one_div_pos.mpr (H.pos _)
  have hSc : ∀ i,1/h (some i)≤1*(1/h (some (phase 0))) := by
    intro i;simpa only [one_mul] using (hsc i).2
  obtain ⟨A,b,idx,forward,hrep,hrev,hwt,hsrc,htgt,hlw,hall⟩ :=
    actual_complete_arcs H a D hW (show (1:ℝ)≤1 by norm_num)
      (show (1:ℝ)≤1.05 by norm_num) hSc hcard hcomplete hinc herr
  refine ⟨P,h,H,m,a,D,A,b,idx,forward,?_,hrep,hrev,hwt,hsrc,htgt,hlw,hall⟩
  intro i
  rw [hlw i]
  exact (hsc (phase i)).1

end
end GeneralMultibrot.PrimitiveActualCycleArcs
