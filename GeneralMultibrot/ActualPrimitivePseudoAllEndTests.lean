/- Simultaneous physical smoothing for every genuine original disk and
every subset of selected outgoing support orientations. The finite
index set is all subsets of the actual compact finite source Arcs;
there is no assumption of an iterate-dependent uniform minimum. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoSelectedEndTests
public import GeneralMultibrot.ActualPrimitivePseudoNarrowFarCutoff
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.CanonicalPeriodicGapArea GeneralMultibrot.PrimitiveActualEndMetric
open GeneralMultibrot.ActualPrimitivePseudoSelectedEndTests GeneralMultibrot.ActualPrimitivePseudoNarrowFarCutoff
open GeneralMultibrot.ActualPrimitiveCycleIndex
namespace GeneralMultibrot.ActualPrimitivePseudoAllEndTests
set_option maxHeartbeats 3200000

variable {p:ℕ}[NeZero p]{U:Set ℂ}{K:Fin p→Set ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    {κ w Wout Cerr:ℝ}(A:Arcs p κ w Wout Cerr)

/-- Literally every phase/finite selected outgoing support set. -/
def EndTest : Type:={z:ZMod p×Finset A.Arc // ∀α∈z.2,A.asrc α=z.1}

noncomputable instance : Fintype (EndTest A):=by
  classical
  unfold EndTest
  exact Fintype.ofFinite _

def e (j:EndTest A):Option (Fin p):=some (phase j.val.1)
def budget (j:EndTest A):ℝ:=A.lw j.val.1-(∑α∈j.val.2,A.X α)+2*j.val.2.card+1

/-- All exact physical tests are chosen simultaneously before fixing
the common sufficiently thin reference Jordan contours. -/
theorem actual_all_selected_end_tests
    (D:PhysicalHoles U K)(H:Sys (physicalDomain U K) (physicalF U K) P h)
    (L:LowSystem H)(E:EndExhaustion (U:=U) (K:=K) P h)
    (b:A.Arc→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))
    (hWt:∀α,A.X α=(b α).wid-2)(hB:∀α,(b α).e=some (phase (A.asrc α)))
    (hLw:∀i,A.lw i=1/h (some (phase i))):
    ∃ l r:∀j:EndTest A,j.val.2→ℝ,∃ε:EndTest A→ℝ,
      (∀j,0<ε j∧ε j≤1/8∧0≤budget A j∧8*ε j*(budget A j+1)≤1)∧
      (∀j u,l j u<r j u∧Icc (l j u) (r j u)⊆(b u.val).J)∧
      (∀j,let k:=h (e A j);let C:=(·/k) '' Cm (fun u=> -r j u) (fun u=> -l j u)
        (∀x:ℝ,∀n:ℤ,infDist (x+(1/k)*(n:ℝ)) C≤1↔infDist x C≤1)∧
        (∫⁻z,(density (1/k) {x|infDist x C≤1} z)^2)≤ENNReal.ofReal (budget A j))∧
      ∃δ:ℝ,0<δ∧(∀i,δ<h i/2∧δ≤L.k i)∧(∀j,δ≤ε j*h (e A j))∧
      (∀j u,∀z∈S (h (b u.val).e),z.re∈Icc (l j u) (r j u)→h (b u.val).e-δ<z.im→
        (b u.val).T z∈S (L.k (b u.val).f))∧
      ∃Lsmall:LowSystem H,(∀i,Lsmall.k i<δ)∧
      ∀i j z v,z∈S (h i)→v∈S (Lsmall.k j)→P i z=P j v→z.im<δ∨h i-δ<z.im:=by
  classical
  have hTest(j:EndTest A):=(actual_selected_oriented_end_metric H A b hneq hWt hB hLw j.val.1 j.val.2 j.property)
  choose l r ε hε hε8 hL hBnd hInt hPer hEnergy using hTest
  refine ⟨l,r,ε,fun j=>⟨hε j,hε8 j,hL j,hBnd j⟩,hInt,fun j=>⟨hPer j,hEnergy j⟩,?_⟩
  exact actual_finite_uniform_end_cutoffs D H L E (e A) ε hε
    (fun j u=>b u.val) l r (fun j u=>by rw [hB,j.property _ u.property];rfl)
    (fun j u=>(hInt j u).2)

end GeneralMultibrot.ActualPrimitivePseudoAllEndTests
