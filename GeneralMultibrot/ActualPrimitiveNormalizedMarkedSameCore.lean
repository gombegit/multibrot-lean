/- Exact normalization adapter: the Weak corridor retains the common
physical scaling A(c), and its normalized hybrid chart is converted
into a global chart of the original polynomial return. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkedSameCoreFromHybrid
public import GeneralMultibrot.ActualPrimitiveWeakFixedTrap
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPrimitiveWeakFixedTrap
open GeneralMultibrot.ActualPrimitiveMarkedSameCoreFromHybrid
namespace GeneralMultibrot.ActualPrimitiveNormalizedMarkedSameCore
set_option maxHeartbeats 2000000

theorem actual_normalized_marked_same_core {d p:ℕ}(hd:2≤d)(hp:0<p){c y:ℂ}
    (hc:c∈multibrotSet d)(hy:y∈multibrotSet d)
    (R₁ R₂:MarkedReturnData d p c){A:ℂ→ℂ}(hA:A c≠0)
    {K₁ K₂:Set ℂ}
    (hK₁:(fun z:ℂ=>A c*z) ''littleFill R₁.L=K₁)
    (hK₂:(fun z:ℂ=>A c*z) ''littleFill R₂.L=K₂)
    (J:ℂ≃ₜℂ)(hJ:J ''K₁=filledJuliaSet d y)
    {N:Set ℂ}(hN:IsOpen N)(hKN:K₁⊆N)
    (hConj:∀z∈N,J (normalizedReturn d p A c z)=criticalIter d y (J z)) :
    K₁=K₂:=by
  let S:ℂ≃ₜℂ:=Homeomorph.mulLeft₀ (A c) hA
  let H:=S.trans J
  let O:=S⁻¹'N
  have hO:IsOpen O:=hN.preimage S.continuous
  have hKO:littleFill R₁.L⊆O:=fun z hz=>hKN (hK₁ ▸ mem_image_of_mem (fun z:ℂ=>A c*z) hz)
  have hH:H ''littleFill R₁.L=filledJuliaSet d y:=by
    change (fun z=>J (S z)) ''littleFill R₁.L=_
    rw [←image_image (f:=⇑S) (g:=⇑J)]
    change J ''((fun z:ℂ=>A c*z) ''littleFill R₁.L)=_
    rw [hK₁,hJ]
  have hEq:∀z∈O,H (((criticalIter d c)^[p]) z)=criticalIter d y (H z):=by
    intro z hz
    have h:=hConj (S z) hz
    change J (A c*((criticalIter d c)^[p]) ((A c*z)/A c))=criticalIter d y (J (A c*z)) at h
    have he:(A c*z)/A c=z:=by rw [mul_comm,mul_div_cancel_right₀ _ hA]
    rw [he] at h
    exact h
  have hSame:=actual_same_marked_core_from_one_hybrid hd hp hc hy R₁ R₂ H hH hO hKO hEq
  calc
    K₁=(fun z:ℂ=>A c*z) ''littleFill R₁.L:=hK₁.symm
    _=(fun z:ℂ=>A c*z) ''littleFill R₂.L:=congrArg (fun K:Set ℂ=>(fun z:ℂ=>A c*z) ''K) hSame
    _=K₂:=hK₂
end GeneralMultibrot.ActualPrimitiveNormalizedMarkedSameCore
