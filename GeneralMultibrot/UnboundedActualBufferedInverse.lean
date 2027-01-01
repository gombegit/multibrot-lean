/- Actual buffered inverse family of an arbitrary-degree polynomial
return on a marked vertex's based disk. Critical-value avoidance and
the near-identity estimate at full return are the only quantitative
inputs; complementary inverse composition follows from true roots. -/
module
public import GeneralMultibrot.UnboundedActualTailRootHolo
public import GeneralMultibrot.UnboundedTransport122Inverse
public import GeneralMultibrot.UnboundedPunctureCharts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedActualTailRootHolo GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedPunctureCharts
open GeneralMultibrot.UnboundedTransport122Inverse
namespace GeneralMultibrot.UnboundedActualBufferedInverse
set_option maxHeartbeats 1800000

theorem actual_buffered_inverse {d:ℕ}(hd:0<d)(c:ℂ){W:Set ℂ}
    (hW:IsOpen Wᶜ)(hWd:MapsTo (criticalIter d c) W W)
    {P:ℂ→ℂ}(B:Univ Wᶜ P) {ε:ℝ}(hε:0<ε)(hε1:ε≤1/32)
    {m:ℕ}(hP:(criticalIter d c)^[m] (P 0)=P 0)
    (hAvoid:∀u∈ball (0:ℂ) (1-ε),P u∉criticalValueSet d c m):
    ∃ J:ℂ→ℂ,DifferentiableOn ℂ J (ball 0 (1-ε)) ∧
      MapsTo J (ball 0 (1-ε)) (ball 0 1)∧J 0=0∧
      ∀u∈ball (0:ℂ) (1-ε),(criticalIter d c)^[m] (P (J u))=P u:=by
  have hρ:0<1-ε:=by linarith
  have hSub:ball (0:ℂ) (1-ε)⊆ball 0 1:=ball_subset_ball (by linarith)
  obtain ⟨R,hRd,hR0,hRe⟩:=actual_holomorphic_iterate_root_convex hd m isOpen_ball
    (convex_ball _ _) (differentiableOn_const c) (B.diff.mono hSub) hAvoid
    (mem_ball_self hρ) hP
  have hRm:MapsTo R (ball 0 (1-ε)) Wᶜ:=by
    intro u hu hRW
    have hh: P u∈W:=(hRe u hu) ▸ hWd.iterate m hRW
    exact B.maps (hSub hu) hh
  obtain ⟨J,hJc,hJm,hJe,hJ0⟩:=B.lift_convex hW isOpen_ball (convex_ball _ _) hRd hRm
    (mem_ball_self hρ) (by simp:‖(0:ℂ)‖<1) hR0.symm
  have hJmap:MapsTo J (ball 0 (1-ε)) (ball 0 1):=fun u hu=>mem_ball_zero_iff.2 (hJm u hu)
  have hJd:DifferentiableOn ℂ J (ball 0 (1-ε)):=
    differentiableOn_of_lift isOpen_ball hRd hJc hJe
      (fun u hu=>⟨_,B.deriv_ne _ (hJmap hu),(B.diff.analyticAt (isOpen_ball.mem_nhds (hJmap hu))).hasStrictDerivAt⟩)
  exact ⟨J,hJd,hJmap,hJ0,fun u hu=>by rw [hJe u hu,hRe u hu]⟩

/-- Uniqueness of two genuine marked inverse lifts on a preconnected
part of the disk where the projection avoids all critical values. -/
theorem actual_buffered_inverse_unique {d:ℕ}(hd:0<d)(c:ℂ){W:Set ℂ}
    {P:ℂ→ℂ}(B:Univ Wᶜ P){S:Set ℂ}(hS:IsPreconnected S)
    {m:ℕ}{J I:ℂ→ℂ}
    (hJ:ContinuousOn J S)(hI:ContinuousOn I S)
    (hJm:MapsTo J S (ball 0 1))(hIm:MapsTo I S (ball 0 1))
    (hJe:∀u∈S,(criticalIter d c)^[m] (P (J u))=P u)
    (hIe:∀u∈S,(criticalIter d c)^[m] (P (I u))=P u)
    (hAvoid:∀u∈S,P u∉criticalValueSet d c m)
    {a:ℂ}(ha:a∈S)(h0:J a=I a):EqOn J I S:=by
  have hPJ:=B.diff.continuousOn.comp hJ hJm
  have hPI:=B.diff.continuousOn.comp hI hIm
  have hEq:=moving_iterate_roots_eqOn hd m (c:=fun _=>c) (g:=P) hS
    continuousOn_const hPJ hPI hJe hIe hAvoid ha (congrArg P h0)
  exact lift_eq hS hJ hI (fun u hu=>B.inj_near (mem_ball_zero_iff.1 (hJm hu))) hEq ha h0

theorem actual_buffered_inverse_family {d k p:ℕ}(hd:0<d)(hk:0<k)(hp:0<p)
    (c:ℂ){W:Set ℂ}(hW:IsOpen Wᶜ)(hWd:MapsTo (criticalIter d c) W W)
    {P:ℂ→ℂ}(B:Univ Wᶜ P)(hP:(criticalIter d c)^[p] (P 0)=P 0)
    {ε:ℝ}(hε:0<ε)(hε1:ε≤1/32)
    (hAvoid:∀u∈ball (0:ℂ) (1-ε),P u∉criticalValueSet d c (k*p))
    {I:ℂ→ℂ}(hId:DifferentiableOn ℂ I (ball 0 (1-ε)))
    (hIm:MapsTo I (ball 0 (1-ε)) (ball 0 1))(hI0:I 0=0)
    (hIe:∀u∈ball (0:ℂ) (1-ε),(criticalIter d c)^[k*p] (P (I u))=P u):
    ∃ J C:Fin k→ℂ→ℂ,
      (∀ j,DifferentiableOn ℂ (J j) (ball 0 (1-ε)))∧
      (∀ j,MapsTo (J j) (ball 0 (1-ε)) (ball 0 1))∧
      (∀ j,J j 0=0)∧
      (∀ j,∀u∈ball (0:ℂ) (1-ε),(criticalIter d c)^[j.val*p] (P (J j u))=P u)∧
      (∀ j,DifferentiableOn ℂ (C j) (ball 0 (1-ε)))∧
      (∀ j,MapsTo (C j) (ball 0 (1-ε)) (ball 0 1))∧
      ∀ j,∀v∈ball (0:ℂ) (1-8*ε),C j (J j v)=I v:=by
  have hPj (j:ℕ):(criticalIter d c)^[j*p] (P 0)=P 0:=by
    rw [Nat.mul_comm,iterate_mul]
    exact (show IsFixedPt ((criticalIter d c)^[p]) (P 0) from hP).iterate j
  have hAvoidj {j:ℕ}(hj:j≤k):∀u∈ball (0:ℂ) (1-ε),P u∉criticalValueSet d c (j*p):=by
    intro u hu
    apply not_mem_criticalValueSet_iff.2
    intro l hl hlj
    exact not_mem_criticalValueSet_iff.1 (hAvoid u hu) l hl (hlj.trans (Nat.mul_le_mul_right _ hj))
  have hJ (j:Fin k):∃ J:ℂ→ℂ,DifferentiableOn ℂ J (ball 0 (1-ε)) ∧
      MapsTo J (ball 0 (1-ε)) (ball 0 1) ∧ J 0=0 ∧
      ∀u∈ball (0:ℂ) (1-ε),(criticalIter d c)^[j.val*p] (P (J u))=P u:=
    actual_buffered_inverse hd c hW hWd B hε hε1 (hPj j) (hAvoidj j.isLt.le)
  have hC (j:Fin k):∃ C:ℂ→ℂ,DifferentiableOn ℂ C (ball 0 (1-ε)) ∧
      MapsTo C (ball 0 (1-ε)) (ball 0 1) ∧ C 0=0 ∧
      ∀u∈ball (0:ℂ) (1-ε),(criticalIter d c)^[(k-j.val)*p] (P (C u))=P u:=
    actual_buffered_inverse hd c hW hWd B hε hε1 (hPj (k-j.val)) (hAvoidj (Nat.sub_le _ _))
  choose J hJd hJm hJ0 hJe using hJ
  choose C hCd hCm hC0 hCe using hC
  refine ⟨J,C,hJd,hJm,hJ0,hJe,hCd,hCm,?_⟩
  intro j
  let V:=ball (0:ℂ) (1-8*ε)
  have hVS:V⊆ball 0 (1-ε):=ball_subset_ball (by linarith)
  have hJV:MapsTo (J j) V (ball 0 (1-ε)):=by
    intro u hu
    have hJu:=truncated_inverse_norm hε hε1 (hJd j) (hJm j) (hJ0 j) (hVS hu)
    have huR:=mem_ball_zero_iff.1 hu
    apply mem_ball_zero_iff.2
    nlinarith [mul_nonneg hε.le (show 0≤1-‖u‖ by linarith),norm_nonneg u]
  have hCv:DifferentiableOn ℂ (C j ∘ J j) V:=(hCd j).comp ((hJd j).mono hVS) hJV
  have hCmV:MapsTo (C j ∘ J j) V (ball 0 1):=(hCm j).comp hJV
  have hSum:j.val*p+(k-j.val)*p=k*p:=by rw [←add_mul,Nat.add_sub_of_le j.isLt.le]
  have hCvE:∀ u∈V,(criticalIter d c)^[k*p] (P (C j (J j u)))=P u:=by
    intro u hu
    rw [←hSum,iterate_add_apply,hCe j _ (hJV hu),hJe j _ (hVS hu)]
  exact actual_buffered_inverse_unique hd c B (convex_ball _ _).isPreconnected
    hCv.continuousOn (hId.continuousOn.mono hVS) hCmV (hIm.mono_left hVS)
    hCvE (fun u hu=>hIe u (hVS hu)) (fun u hu=>hAvoid u (hVS hu))
    (mem_ball_self (by linarith)) (by simp [hJ0,hC0,hI0])

end GeneralMultibrot.UnboundedActualBufferedInverse
