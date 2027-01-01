/- A shrinking family of actual compact narrow copies containing a
fixed pair suffices for pair rigidity. No nesting or tuning
homeomorphism is required for this final step. -/
module
public import GeneralMultibrot.ActualNarrowCopyLocus
public import GeneralMultibrot.ActualLimbRationalFiber
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualNarrowCopyPairRigidity
open ActualNarrowCopyLocus ActualLimbRationalFiber
open ActualRepellingPairFiniteCutReduction RepellingLandingMotion ParameterRaysCore

theorem pair_eq_of_actual_narrow_copy_shrink {d:ℕ}(hd:2≤d)
    (E:ExteriorData d){a b:ℂ}
    (h:∀ ε:ℝ,0<ε→∃ (n:ℕ)(A B:ℝ)(r:ℂ),
      a∈actualNarrowCopy hd E n A B r ∧ b∈actualNarrowCopy hd E n A B r ∧
      ∀ u∈actualNarrowCopy hd E n A B r,∀ v∈actualNarrowCopy hd E n A B r,‖u-v‖≤ε):
    a=b := by
  by_contra hne
  have hD:0<‖a-b‖:=norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨n,A,B,r,ha,hb,hDiam⟩:=h (‖a-b‖/2) (half_pos hD)
  linarith [hDiam a ha b hb]

/-- Actual-copy shrinkage at any sequence of arbitrarily large
relative periods, not necessarily a nested physical copy sequence. -/
theorem pair_eq_of_actual_narrow_copy_rate {d:ℕ}(hd:2≤d)
    (E:ExteriorData d){a b:ℂ}{C:ℝ}(hC:0<C)
    {growth:ℕ→ℝ}(hGrowth:Tendsto growth atTop atTop)
    (h:∀ q₀:ℕ,∃ (q p n:ℕ)(cH:ℂ)(H:HyperbolicMultiplierChart d p cH)(A B:ℝ)(r:ℂ),
      q₀≤q ∧ 0<q ∧
      a∈actualNarrowCopy hd E n A B r ∧ b∈actualNarrowCopy hd E n A B r ∧
      ∀ u∈actualNarrowCopy hd E n A B r,∀ v∈actualNarrowCopy hd E n A B r,
        ‖u-v‖≤C*‖deriv H.ψ 0‖/growth q):
    a=b := by
  apply pair_eq_of_actual_narrow_copy_shrink hd E
  intro ε hε
  obtain ⟨Q,hQ⟩:=eventually_atTop.1 (hGrowth.eventually_gt_atTop (4*C/ε))
  obtain ⟨q,p,n,cH,H,A,B,r,hq,_,ha,hb,hDiam⟩:=h Q
  have hG:4*C/ε<growth q:=hQ q hq
  have hG0:0<growth q:=(by positivity:0<4*C/ε).trans hG
  have hBound:C*‖deriv H.ψ 0‖/growth q≤ε:=by
    have hD:=actual_component_center_derivative_le_four hd H
    rw [div_lt_iff₀ hε] at hG
    rw [div_le_iff₀ hG0]
    nlinarith [mul_le_mul_of_nonneg_left hD hC.le]
  exact ⟨n,A,B,r,ha,hb,fun u hu v hv=>(hDiam u hu v hv).trans hBound⟩

/-- Direct final bridge when the physical case analysis provides
arbitrarily small actual copies for every indistinguishable repelling pair. -/
theorem actual_multibrot_lc_of_pairwise_narrow_copy_shrink {d:ℕ}(hd:2≤d)
    (E:ExteriorData d)
    (h:∀a b:ℂ,a∈RepellingInfinite d→b∈RepellingInfinite d→
      Indistinguishable d a b→a≠b→∀ ε:ℝ,0<ε→∃ (n:ℕ)(A B:ℝ)(r:ℂ),
      a∈actualNarrowCopy hd E n A B r ∧ b∈actualNarrowCopy hd E n A B r ∧
      ∀ u∈actualNarrowCopy hd E n A B r,∀ v∈actualNarrowCopy hd E n A B r,‖u-v‖≤ε):
    LocallyConnectedSpace (multibrotSet d):=by
  apply actual_multibrot_lc_of_repelling_finite_cut_separation hd
  intro a b ha hb hc
  by_contra hn
  exact hn (pair_eq_of_actual_narrow_copy_shrink hd E (h a b ha hb hc hn))

end GeneralMultibrot.ActualNarrowCopyPairRigidity
