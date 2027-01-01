module

public import GeneralMultibrot.WholeCopy
public import GeneralMultibrot.ParameterRaysCore

@[expose] public section

/-! The degree-independent rectangle barrier and whole-copy transfer.
This isolates and proves the actual topological and analytic closing
argument of the unbounded satellite proof (Kurik pinned MLC/Crossing.lean
and MLC/Record.lean, Apache-2.0). Construction of the barrier in physical
parameter coordinates is a separate input, not asserted by this module. -/

open Set Filter Topology Metric Complex

namespace GeneralMultibrot.SatelliteBarrierCore
open GeneralMultibrot.PlaneCrossing GeneralMultibrot.WholeCopy

/-- A compact connected set crossing a vertical strip in a continuing
chart must meet any joining barrier inside the rectangle. The entire
continuum need not be confined to the horizontal interval: two
boundary-bumping steps construct an actual crossing subcontinuum. -/
theorem continuum_crosses_barrier {K S : Set ℂ} (hK : IsCompact K)
    (hconn : IsPreconnected K) {T : ℂ → ℂ} (hT : ContinuousOn T K)
    {a b lo hi : ℝ} (hab : a ≤ b)
    (hstrip : ∀ c ∈ K, lo ≤ (T c).im ∧ (T c).im ≤ hi)
    {p q : ℂ} (hp : p ∈ K) (hq : q ∈ K)
    (hpl : (T p).re ≤ a) (hqr : b ≤ (T q).re)
    (hS : S ⊆ Icc a b ×ℂ Icc lo hi)
    {x y : ℂ} (hx : x.im = lo) (hy : y.im = hi) (hxy : JoinedIn S x y) :
    ((T '' K) ∩ S).Nonempty := by
  have hreal : ContinuousOn (fun c => (T c).re) K := Complex.continuous_re.comp_continuousOn hT
  obtain ⟨K₁,hK₁K,hK₁c,hK₁p,hq₁,hbound₁,p₁,hp₁,he₁⟩ :=
    bump hK hconn hreal.neg hq hp (ρ := -a) (by change -(T q).re ≤ -a; linarith) (by change -a ≤ -(T p).re; linarith)
  change -(T p₁).re = -a at he₁
  have hleft : (T p₁).re = a := by linarith
  obtain ⟨K₂,hK₂K₁,hK₂c,hK₂p,hp₂,hbound₂,q₂,hq₂,he₂⟩ :=
    bump hK₁c hK₁p (hreal.mono hK₁K) hp₁ hq₁ (ρ := b) (by linarith) hqr
  have hK₂K := hK₂K₁.trans hK₁K
  obtain ⟨z,hz,hzS⟩ := crossing (hK₂p.image _ (hT.mono hK₂K)) (by
    rintro _ ⟨c,hc,rfl⟩
    have hlow := hbound₁ c (hK₂K₁ hc)
    change -(T c).re ≤ -a at hlow
    exact ⟨⟨by linarith,hbound₂ c hc⟩,hstrip c (hK₂K hc)⟩)
    ⟨_,mem_image_of_mem _ hp₂,hleft⟩ ⟨_,mem_image_of_mem _ hq₂,he₂⟩ hS hx hy hxy
  exact ⟨z,image_mono hK₂K hz,hzS⟩

/-- General whole-copy barrier theorem. The hypotheses state exactly what
the geometric construction must supply in the component of the small
multiplier disk: bounded strip, right-hand root, a left-hand boundary
condition, and a physical barrier avoiding N. The conclusion bounds the
diameter of the whole copy, not merely its hyperbolic component. -/
theorem whole_copy_diameter_from_barrier {N S : Set ℂ} (hN : IsCompact N)
    (hconn : IsPreconnected N) {root ζ : ℂ} (hroot : root ∈ N)
    {μ ψ T χ : ℂ → ℂ} (hμ : ContinuousOn μ N) {ρ B a b lo hi : ℝ}
    (hρ : 0 < ρ) (hrootρ : ‖μ root-ζ‖ < ρ) (hab : a ≤ b)
    (hψd : ∀ w ∈ closedBall ζ ρ, DifferentiableAt ℂ ψ w)
    (hψ : ∀ w ∈ closedBall ζ ρ, ‖deriv ψ w‖ ≤ B)
    (hchart : let K := connectedComponentIn {c ∈ N | ‖μ c-ζ‖ ≤ ρ} root
      ; ContinuousOn T K ∧
       (∀ c ∈ K, lo ≤ (T c).im ∧ (T c).im ≤ hi) ∧
       b ≤ (T root).re ∧
       (∀ c ∈ K, ‖μ c-ζ‖ = ρ → (T c).re ≤ a) ∧
       (∀ c ∈ K, χ (T c) = c) ∧
       (∀ c ∈ K, ψ (μ c) = c))
    (hS : S ⊆ Icc a b ×ℂ Icc lo hi)
    (havoid : ∀ z ∈ S, χ z ∉ N)
    {x y : ℂ} (hx : x.im = lo) (hy : y.im = hi) (hxy : JoinedIn S x y) :
    (∀ c ∈ N, ‖μ c-ζ‖ < ρ) ∧
      ∀ c ∈ N, ∀ c' ∈ N, ‖c-c'‖ ≤ 2*B*ρ := by
  let K := connectedComponentIn {c ∈ N | ‖μ c-ζ‖ ≤ ρ} root
  obtain ⟨hT,hstrip,hright,hleft,hχ,hψchart⟩ := hchart
  have hrootK : root ∈ K := mem_connectedComponentIn ⟨hroot,hrootρ.le⟩
  have hKN : K ⊆ N := fun c hc => (connectedComponentIn_subset _ _ hc).1
  have hnorm : ContinuousOn (fun c => ‖μ c-ζ‖) N := (hμ.sub continuousOn_const).norm
  have hKc : IsCompact K :=
    isCompact_component (hN.of_isClosed_subset (hnorm.preimage_isClosed_of_isClosed hN.isClosed isClosed_Iic)
      fun c hc => hc.1) ⟨hroot,hrootρ.le⟩
  have hno : ∀ c ∈ K, ‖μ c-ζ‖ ≠ ρ := by
    intro c hc he
    obtain ⟨w,⟨z,hz,rfl⟩,hwS⟩ :=
      continuum_crosses_barrier hKc isPreconnected_connectedComponentIn hT hab hstrip hc hrootK
        (hleft c hc he) hright hS hx hy hxy
    apply havoid _ hwS
    rw [hχ z hz]
    exact hKN hz
  obtain ⟨hh,hKN'⟩ := lt_of_component hN hconn hnorm hroot hrootρ.le hno
  refine ⟨hh,fun c hc c' hc' => ?_⟩
  have hBc : 0 ≤ B := (norm_nonneg _).trans (hψ ζ (mem_closedBall_self hρ.le))
  have hcK : c ∈ K := by change c ∈ connectedComponentIn _ root; rwa [hKN']
  have hc'K : c' ∈ K := by change c' ∈ connectedComponentIn _ root; rwa [hKN']
  have hm : μ c ∈ closedBall ζ ρ := mem_closedBall_iff_norm.2 (hh c hc).le
  have hm' : μ c' ∈ closedBall ζ ρ := mem_closedBall_iff_norm.2 (hh c' hc').le
  have he := (convex_closedBall ζ ρ).norm_image_sub_le_of_norm_deriv_le hψd hψ hm' hm
  have hn : ‖μ c-μ c'‖ ≤ 2*ρ := by
    have h := norm_sub_le (μ c-ζ) (μ c'-ζ)
    have hrew : μ c-ζ-(μ c'-ζ) = μ c-μ c' := by ring
    rw [hrew] at h
    linarith [hh c hc,hh c' hc']
  calc
    ‖c-c'‖ = ‖ψ (μ c)-ψ (μ c')‖ := by rw [hψchart c hcK,hψchart c' hc'K]
    _ ≤ B*‖μ c-μ c'‖ := he
    _ ≤ 2*B*ρ := by nlinarith [mul_le_mul_of_nonneg_left hn hBc]

end GeneralMultibrot.SatelliteBarrierCore
