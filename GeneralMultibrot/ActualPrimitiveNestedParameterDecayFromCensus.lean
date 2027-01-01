/- Source-only bridge from actual normalized parameter root isolation
to quantitative decay of literal nested copies. The degree-family
constant is uniform, while every center and period is actual.
The new root-isolation certificate must still be obtained globally. -/
module
public import GeneralMultibrot.ActualPrimitiveParameterRootCertificate
public import GeneralMultibrot.PrimitiveQuantitative
public import GeneralMultibrot.KoebeQuarter
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.ActualPrimitiveCenterRadius
open GeneralMultibrot.ActualPrimitiveParameterDomain
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveParameterRootCertificate
namespace GeneralMultibrot.ActualPrimitiveNestedParameterDecayFromCensus
set_option maxHeartbeats 3500000

/-- All-degree actual hyperbolic center radii give genuine pairwise
disjoint quarter disks for distinct absolute periods. No primitive
copy diameter estimate has been used. -/
theorem actual_hyperbolic_distinct_period_disks {d:ℕ}(hd:2≤d)
    {n:ℕ→ℕ}(hn:Injective n){c:ℕ→ℂ}
    (H:∀i,HyperbolicMultiplierChart d (n i+1) (c i)):
    (∀i,ball (H i).center (‖deriv (H i).ψ 0‖/4)⊆
      connectedComponentIn (hyperbolicLocus d) (c i))∧
    Pairwise (fun i j=>Disjoint
      (ball (H i).center (‖deriv (H i).ψ 0‖/4))
      (ball (H j).center (‖deriv (H j).ψ 0‖/4))):=by
  have hInner(i:ℕ):ball (H i).center (‖deriv (H i).ψ 0‖/4)⊆
      connectedComponentIn (hyperbolicLocus d) (c i):=by
    have hi:InjOn (H i).ψ (ball (0:ℂ) 1):=(H i).left_inverse.injOn
    have hK:=GeneralMultibrot.KoebeQuarter.quarter (H i).ψ_analytic.differentiableOn hi
    rw[(H i).ψ_zero] at hK
    exact hK.trans (H i).ψ_maps.image_subset
  refine ⟨hInner,?_⟩
  intro i j hij
  have hPer(k:ℕ):connectedComponentIn (hyperbolicLocus d) (c k)⊆
      attractingPeriodLocus d (n k+1):=
    attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (H k).center_mem
      ⟨0,(H k).center_exact,by rw[(H k).center_exact.multiplier_zero hd,norm_zero];norm_num⟩
  have hn':n i+1≠n j+1:=by
    intro h
    exact hij (hn (by omega))
  exact (attractingPeriodLocus_disjoint hd hn').mono
    ((hInner i).trans (hPer i)) ((hInner j).trans (hPer j))

/-- Actual center conformal radii alone are square summable, regardless
of whether the whole copy is known to shrink. -/
theorem actual_hyperbolic_radii_square_summable {d:ℕ}(hd:2≤d)
    {n:ℕ→ℕ}(hn:Injective n){c:ℕ→ℂ}
    (H:∀i,HyperbolicMultiplierChart d (n i+1) (c i)):
    Summable (fun i=>‖deriv (H i).ψ 0‖^2):=by
  obtain ⟨hI,hDis⟩:=actual_hyperbolic_distinct_period_disks hd hn H
  apply summable_of_sum_range_le (c:=64) (fun _=>by positivity)
  intro m
  have h:=finite_planar_radius_packing (Finset.range m)
    (fun i=>(H i).center) (fun i=>‖deriv (H i).ψ 0‖) (0:ℂ) (R:=2)
    (by norm_num) (fun _ _=>norm_nonneg _) (fun i _ j _ hij=>hDis hij)
    (fun i _=>(hI i).trans (subset_closure.trans
      ((hyperbolicComponent_closure_subset_multibrot hd (c i)).trans
        (multibrotSet_subset_closedBall hd))))
  norm_num at h
  exact h

/-- A zero-count certificate at the actual normalized component for
every copy yields the actual nested quantitative decay estimate.
The bound depends only on the uniform value/cutoff data and d, not
on n, the position of a child inside a copy, or any center separation
constant. The actual return period is never replaced by a sampled
critical orbit. -/
theorem actual_primitive_nested_decay_from_root_census {d:ℕ}(hd:2≤d)
    {n:ℕ→ℕ}(hn:Injective n){c:ℕ→ℂ}
    (H:∀i,HyperbolicMultiplierChart d (n i+1) (c i))
    {σ:ℕ→ℂ}(hσ:∀i,σ i^(d-1)=(d:ℂ)^(n i))
    {B L:ℝ}(hB:0≤B)(hBL:B<L)(N:ℕ→Set ℂ)
    (hN:∀i,IsCompact (N i))(hConn:∀i,IsPreconnected (N i))
    (hH:∀i,connectedComponentIn (hyperbolicLocus d) (c i)⊆N i)
    (hM:∀i,N i⊆multibrotSet d)(hNest:Antitone N)
    (hVal:∀i z,z∈N i→‖(normalizedCriticalPolynomial d (n i) (σ i)).eval z‖≤B)
    (hAd:∀i z,z∈domain (normalizedCriticalPolynomial d (n i) (σ i)) L (H i).center→
      (normalizedCriticalPolynomial d (n i) (σ i)).eval z=0→
      Nonempty (AdmissibleSource d (n i+1) z))
    (hCensus:∀i z,z∈domain (normalizedCriticalPolynomial d (n i) (σ i)) L (H i).center→
      IsCenter d z (n i+1)→z=(H i).center):
    let C:=max 1 (2*(d:ℝ)*L*Real.exp (((1+B/L)/(1-B/L))*(1-Real.log (1/4:ℝ))))
    ∀j l,Metric.diam (N (j+l))≤
      8*C*(Real.sqrt (1-1/(64*C^2)))^l*Metric.diam (N j):=by
  let C:=max 1 (2*(d:ℝ)*L*Real.exp (((1+B/L)/(1-B/L))*(1-Real.log (1/4:ℝ))))
  have hC:1≤C:=le_max_left _ _
  obtain ⟨hI,hDis⟩:=actual_hyperbolic_distinct_period_disks hd hn H
  have hCent(i:ℕ):(H i).center∈N i:=hH i (H i).center_mem
  have hOuter(i:ℕ):N i⊆closedBall (H i).center (C*‖deriv (H i).ψ 0‖):=by
    intro z hz
    have h:=actual_copy_size_from_admissible_root_census hd (H i) (hσ i) hB hBL
      (hN i) (hConn i) (hCent i) (hVal i) (hAd i) (hCensus i) z hz _ (hCent i)
    rw[mem_closedBall,dist_eq_norm]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  exact planar_nested_copy_decay N (fun i=>(H i).center)
    (fun i=>‖deriv (H i).ψ 0‖) C hC (fun _=>norm_nonneg _)
    hDis (fun i=>(hI i).trans (hH i)) hOuter
    (fun i=>(hM i).trans (multibrotSet_subset_closedBall hd)) hCent hNest

end GeneralMultibrot.ActualPrimitiveNestedParameterDecayFromCensus
