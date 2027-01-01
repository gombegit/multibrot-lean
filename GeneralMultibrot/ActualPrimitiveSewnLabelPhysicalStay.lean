/- Literal fixed-root sewn label criterion: connected marked
straightening forces the critical orbit to remain in the SAME
physical raw return. Uses the actual Green collar, not an
assumed stable filled set or a selected connected approximant. -/
module
public import GeneralMultibrot.ActualPrimitiveFixedRootSewnSequence
public import GeneralMultibrot.ActualPrimitiveRawMovingReturn
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot NoWanderingDomains
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPrimitiveFixedRootSewnSequence
open GeneralMultibrot.QCPowerInvariantHolomorphy
namespace GeneralMultibrot.ActualPrimitiveSewnLabelPhysicalStay

theorem actual_sewn_label_implies_normalized_stay
    {d:ℕ}(hd:2≤d){m:ℂ→ℂ}{s ρ k:ℝ}{ω «λ» α:ℂ}
    (Q:SewnFor d m s ρ k ω «λ» α)(hLabel:Q.D.c∈multibrotSet d):
    ∀n:ℕ,(qcPower d Q.H)^[n] (m 0)∈m ''ball (0:ℂ) 1:=by
  have h0:Q.D.S (m 0)=0:=by
    rw[Q.D.form,Q.anchor,sub_self,mul_zero]
  have hIter(n:ℕ):Q.D.S ((qcPower d Q.H)^[n] (m 0))=(criticalIter d Q.D.c)^[n] 0:=by
    induction n with
    |zero=>simpa using h0
    |succ n ih=>rw[iterate_succ_apply',iterate_succ_apply',Q.D.conjugate,ih]
  intro n
  let w:ℂ:=(qcPower d Q.H)^[n] (m 0)
  have hFill:Q.D.S w∈filledJuliaSet d Q.D.c:=by
    change Q.D.S ((qcPower d Q.H)^[n] (m 0))∈_
    rw[hIter n,mem_filledJuliaSet_iff_green hd,greenPotential_iterate d hd,
      greenPotential_zero_of_mem_filled hd ((mem_multibrotSet_iff_zero_mem_filled d Q.D.c).1 hLabel),mul_zero]
  have hGreen:greenPotential d Q.D.c (Q.D.S w)<4:=by rw[greenPotential_zero_of_mem_filled hd hFill];norm_num
  obtain ⟨z,hz,he⟩:=Q.collar hGreen
  have he':z=w:=Q.D.S.injective he
  change w ∈ m '' ball (0:ℂ) 1
  rwa [←he']

/-- The same label precludes physical escape of the critical point
from the literal moving source selected by its analytic embedding. -/
theorem actual_sewn_label_implies_physical_stay
    {d p:ℕ}(hd:2≤d){c:ℂ}{V:Set ℂ}
    (D:DiskCoordinates V (orbitPoint d c 0 p))
    {m:ℂ→ℂ}{s ρ k:ℝ}{ω «λ» α:ℂ}
    (Q:SewnFor d m s ρ k ω «λ» α)(hm0:D.φ (m 0)=0)
    (hPow:∀w∈closedBall (0:ℂ) 1,orbitPoint d c (D.φ (m w)) p=D.φ (ω*((s:ℂ)*w)^d))
    (hLabel:Q.D.c∈multibrotSet d):
    ∀n:ℕ,((criticalIter d c)^[p])^[n] 0∈(D.φ∘m) ''ball (0:ℂ) 1:=by
  let f:ℂ→ℂ:=(criticalIter d c)^[p]
  let q:=qcPower d Q.H
  have hStay:=actual_sewn_label_implies_normalized_stay hd Q hLabel
  have hEq(n:ℕ):f^[n] 0=D.φ (q^[n] (m 0)):=by
    induction n with
    |zero=>simpa using hm0.symm
    |succ n ih=>
      rw[iterate_succ_apply',iterate_succ_apply',ih]
      obtain ⟨w,hw,he⟩:=hStay n
      change m w=q^[n] (m 0) at he
      rw[←he,show q (m w) = ω*((s:ℂ)*w)^d from Q.inside w (ball_subset_closedBall hw)]
      exact hPow w (ball_subset_closedBall hw)
  intro n
  rw[hEq n]
  obtain ⟨w,hw,he⟩:=hStay n
  exact ⟨w,hw,congrArg D.φ he⟩

/-- Conversely, critical trapping in that exact physical source
forces the actual selected global monic label to belong to M. -/
theorem actual_physical_stay_implies_sewn_label
    {d p:ℕ}(hd:2≤d){c:ℂ}{V:Set ℂ}
    (D:DiskCoordinates V (orbitPoint d c 0 p))
    {m:ℂ→ℂ}{s ρ k:ℝ}{ω «λ» α:ℂ}
    (hs:s∈Ioo (0:ℝ) 1)(hρs:ρ<s^d)(hω:‖ω‖=1)
    (hm:MapsTo m (ball (0:ℂ) 1) (ball 0 ρ))
    (Q:SewnFor d m s ρ k ω «λ» α)(hm0:D.φ (m 0)=0)
    (hPow:∀w∈closedBall (0:ℂ) 1,orbitPoint d c (D.φ (m w)) p=D.φ (ω*((s:ℂ)*w)^d))
    (hStay:∀n:ℕ,((criticalIter d c)^[p])^[n] 0∈(D.φ∘m) ''ball (0:ℂ) 1):
    Q.D.c∈multibrotSet d:=by
  let f:ℂ→ℂ:=(criticalIter d c)^[p]
  let q:=qcPower d Q.H
  have hsD:s^d<1:=pow_lt_one₀ hs.1.le hs.2 (by omega:d≠0)
  have hρ1:ρ<1:=hρs.trans hsD
  have hA:∀n:ℕ,q^[n] (m 0)∈m ''ball (0:ℂ) 1∧f^[n] 0=D.φ (q^[n] (m 0)):=by
    intro n
    induction n with
    |zero=>exact  ⟨mem_image_of_mem m (mem_ball_self one_pos),hm0.symm⟩
    |succ n ih=>
      obtain ⟨w,hw,he⟩:=ih.1
      have hq: q^[n+1] (m 0)=ω*((s:ℂ)*w)^d:=by
        rw[iterate_succ_apply',←he]
        exact Q.inside w (ball_subset_closedBall hw)
      have hPhys:f^[n+1] 0=D.φ (q^[n+1] (m 0)):=by
        rw[iterate_succ_apply',ih.2,←he,hq]
        exact hPow w (ball_subset_closedBall hw)
      obtain ⟨v,hv,hvEq⟩:=hStay (n+1)
      have hqIn:q^[n+1] (m 0)∈ball (0:ℂ) 1:=by
        rw[hq,mem_ball_zero_iff,norm_mul,hω,one_mul,norm_pow,norm_mul,Complex.norm_real,
          Real.norm_of_nonneg hs.1.le]
        have hProd:s*‖w‖<1:=(mul_lt_of_lt_one_right hs.1 (mem_ball_zero_iff.1 hw)).trans hs.2
        exact pow_lt_one₀ (mul_nonneg hs.1.le (norm_nonneg _)) hProd (by omega:d≠0)
      have heq:m v=q^[n+1] (m 0):=D.φb.injOn (ball_subset_ball hρ1.le (hm hv)) hqIn (hvEq.trans hPhys)
      exact ⟨⟨v,hv,heq⟩,hPhys⟩
  have h0:Q.D.S (m 0)=0:=by rw[Q.D.form,Q.anchor,sub_self,mul_zero]
  have hIter(n:ℕ):Q.D.S (q^[n] (m 0))=(criticalIter d Q.D.c)^[n] 0:=by
    induction n with
    |zero=>simpa using h0
    |succ n ih=>rw[iterate_succ_apply',iterate_succ_apply',Q.D.conjugate,ih]
  have hOrbit:Bornology.IsBounded (range fun n:ℕ=>(criticalIter d Q.D.c)^[n] 0):=by
    have hK:=((isCompact_closedBall (0:ℂ) ρ).image Q.D.S.continuous).isBounded
    apply hK.subset
    rintro _ ⟨n,rfl⟩
    change (criticalIter d Q.D.c)^[n] 0 ∈ Q.D.S '' closedBall 0 ρ
    rw[←hIter n]
    obtain ⟨w,hw,he⟩:=(hA n).1
    exact ⟨m w,ball_subset_closedBall (hm hw),congrArg Q.D.S he⟩
  exact (mem_multibrotSet_iff_zero_mem_filled d Q.D.c).2 hOrbit
end GeneralMultibrot.ActualPrimitiveSewnLabelPhysicalStay
