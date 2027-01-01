/- Source-only. The difference between two exact integer shifts
of one retained native outer strip is uniformly bounded if their
actual images both stay in a bounded hyperbolic ball. Choose the
omitted point from a true normalized child hole of diameter δ.
The physical outer winding about EACH such point is -1.
The bound uses the same genuine analytic log, not circular
angle representative matching or a global inverse of the disk. -/
module
public import GeneralMultibrot.ActualChildRoundCommonLog
public import GeneralMultibrot.ActualMarkedTurnCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3500000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_native_outer_two_near_integer_shifts_bound
    {q:ℕ}{K:Set ℂ}{Z:Fin q→Set ℂ}
    (A:RingCoordinates 𝔻 K)(hK:K⊆𝔻)(hZ:∀i,Z i⊆K)
    {p:ℂ→ℂ}(hp:Univ (physicalDomain 𝔻 Z) p)
    {δ C:ℝ}(hδ:0<δ)(hC:0≤C){j:Fin q}(hBig:δ≤Metric.diam (Z j))
    {h:ℝ}{ξ l:ℂ→ℂ}{κ:ℝ→ℂ}
    (hξd:DifferentiableOn ℂ ξ (S h))(hξm:MapsTo ξ (S h) (S A.h))
    (hξp:∀z∈S h,ξ (z+1)=ξ z+1)
    (L:OuterAccessLift p A.P A.h κ l)
    {z:ℂ}(hz:z∈S h)(k₀ k₁:ℤ)
    (hNear₀:dd 0 (l (ξ (z+k₀)))≤C)(hNear₁:dd 0 (l (ξ (z+k₁)))≤C):
    |(k₁:ℝ)-(k₀:ℝ)|≤max 0 (2*(Real.log 2+1-Real.log (δ/4))*Real.exp C)/π:=by
  obtain ⟨w,hw,N,hNd,hNExp,hBound,hStep⟩:=
    actual_child_round_common_log A hK hZ hp hδ hBig hC
  let Q:=max 0 (2*(Real.log 2+1-Real.log (δ/4))*Real.exp C)
  let F:ℂ→ℂ:=fun z=>N (l (ξ z))
  have hPer:∀z∈S h,F (z+1)=F z-2*π*I:=hStep hξd hξm hξp L
  let u₀:=l (ξ (z+k₀))
  let u₁:=l (ξ (z+k₁))
  have hu₀:‖u₀‖<1:=mem_ball_zero_iff.1 (L.maps (hξm (add_mem hz k₀)))
  have hu₁:‖u₁‖<1:=mem_ball_zero_iff.1 (L.maps (hξm (add_mem hz k₁)))
  have hM₀:‖N u₀-N 0‖≤Q:=hBound _ hu₀ hNear₀
  have hM₁:‖N u₁-N 0‖≤Q:=hBound _ hu₁ hNear₁
  have hEq:F (z+k₁)=F (z+k₀)-((k₁-k₀:ℤ):ℂ)*(2*π*I):=by
    have H:=actual_marked_log_integer_shift hPer (k₁-k₀) (z+(k₀:ℂ)) (add_mem hz k₀)
    have he:z+(k₀:ℂ)+((k₁-k₀:ℤ):ℂ)=z+k₁:=by push_cast;ring
    rwa[he] at H
  have hN:(N u₀-N 0)-(N u₁-N 0)=((k₁-k₀:ℤ):ℂ)*(2*π*I):=by
    change (F (z+k₀)-N 0)-(F (z+k₁)-N 0)=_
    rw[hEq]
    ring
  have hNorm:‖((k₁-k₀:ℤ):ℂ)*(2*π*I)‖≤Q+Q:=by
    rw[←hN]
    exact (norm_sub_le _ _).trans (add_le_add hM₀ hM₁)
  rw[norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_intCast,
    Complex.norm_ofNat,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le,mul_one] at hNorm
  have hK:|((k₁-k₀:ℤ):ℝ)|≤Q/π:=by
    apply (le_div_iff₀ Real.pi_pos).2
    nlinarith
  simpa[Q,Int.cast_sub] using hK

end GeneralMultibrot.ActualNormalizedFilledEnd
