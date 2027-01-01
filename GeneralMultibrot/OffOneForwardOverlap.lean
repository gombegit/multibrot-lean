/- Actual forward enumeration of the checked branch overlap bound. -/
module
public import GeneralMultibrot.OffOneBranchGeometry

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex
open scoped BigOperators
namespace GeneralMultibrot.UnboundedA2
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)
variable [Deg : CuspDegree]
set_option maxHeartbeats 1000000
variable {c : ℂ} {p : ℕ} [NeZero p] {B : Cycle c p} {k : ZMod p}
variable {α γ : ℂ} {C : ℝ} {x : ℂ} {r : ℝ} {I : ℂ→ℂ}

theorem BD.forward_overlap (h : BD B k α γ C x r I) (hp : 2≤p) (hα : α≠0)
    {v : ℂ} {t τ : ℝ} (ht : 0<t) (hτ : 0<τ)
    (hsub : ball v (t+τ)⊆ball x r)
    (hpole : ∀ z∈ball x r,∀ i,α*z+γ≠B.b i) {ν : ℕ}
    (hν : (1+8*C^3/τ)^2≤ν) :
    ∀ z : ℂ,∑ j∈Finset.Icc 1 p,((fun y=>(f c)^[j] (α*I y+γ)) '' ball v t).indicator (fun _=>(1:ℝ)) z≤ν := by
  classical
  intro z
  have hbound := h.overlap_count hp hα ht hτ hsub hpole hν z
  calc
    _≤∑ j∈Finset.Icc 1 p,((fun y=>(f c)^[j] (α*I y+γ)) '' closedBall v t).indicator (fun _=>(1:ℝ)) z := by
      refine Finset.sum_le_sum fun j hj=>?_
      by_cases he : z∈((fun y=>(f c)^[j] (α*I y+γ)) '' ball v t)
      · have hn := image_mono ball_subset_closedBall he
        simp [he,hn]
      · by_cases ht : z∈((fun y=>(f c)^[j] (α*I y+γ)) '' closedBall v t) <;> simp [he,ht]
    _=∑ j∈Finset.range p,((fun y=>(f c)^[p-j] (α*I y+γ)) '' closedBall v t).indicator (fun _=>(1:ℝ)) z := by
      refine Finset.sum_bij (fun j _=>p-j) ?_ ?_ ?_ ?_
      · intro j hj
        have hh := Finset.mem_Icc.1 hj
        exact Finset.mem_range.2 (by omega)
      · intro i hi j hj he
        have hi' := Finset.mem_Icc.1 hi
        have hj' := Finset.mem_Icc.1 hj
        omega
      · intro j hj
        have hh := Finset.mem_range.1 hj
        refine ⟨p-j,Finset.mem_Icc.2 ⟨by omega,by omega⟩,by omega⟩
      · intro j hj
        have hh := Finset.mem_Icc.1 hj
        rw [show p-(p-j)=j by omega]
    _≤_ := hbound

end GeneralMultibrot.UnboundedA2
