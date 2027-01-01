/- The based point on the marked lift fixes all integer deck
coordinates under a new, arbitrarily small genuine petal ring.
Physical paths exist in that small ring, without modifying any
of the original B8 coordinates or their metric estimates. -/
module
public import GeneralMultibrot.ActualB13BasedPetalInverseInjectivity
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2200000
local notation "𝔻" => ball (0:ℂ) 1

theorem actual_same_based_line_integer_points {p P:ℂ→ℂ}{h:ℝ}
    (L M:ActualLiftedEnd p P h){k:ℤ}
    (hLine:∀z∈S h,L.T' z=M.T' (z+k)):
    ∀j:ℤ,L.T' (L.T 0+j)=M.T' (M.T 0+j):=by
  have h0:(0:ℂ)∈𝔻:=mem_ball_self one_pos
  have hL0:L.T 0∈S h:=L.maps h0
  have hM0:M.T 0∈S h:=M.maps h0
  have hEq:M.T' (L.T 0+k)=M.T' (M.T 0):=by rw[←hLine _ hL0,L.left _ h0,M.left _ h0]
  have hT:L.T 0+k=M.T 0:=by
    rw[←M.right _ (add_mem hL0 k),hEq,M.right _ hM0]
  intro j
  rw[hLine _ (add_mem hL0 j)]
  congr 1
  rw[←hT]
  ring

theorem actual_small_petal_deck_path {Y Q K:Set ℂ}
    {p P:ℂ→ℂ}{h:ℝ}(M:BasedPetalMark Y Q K p P h)
    (L:ActualLiftedEnd p P h){k:ℤ}
    (hLine:∀z∈S h,L.T' z=M.L.T' (z+k))(j:ℤ):
    ∃γ:ℝ→ℂ,ContinuousOn γ (Icc 0 1)∧MapsTo γ (Icc 0 1) 𝔻∧
      γ 0=0∧γ 1=L.T' (L.T 0+j)∧
      (∀t∈Icc 0 1,p (γ t)∈M.W\K)∧
      ∀t∈Icc 0 1,γ t∈(M.L.T'∘M.R.T) '' S M.A.h:=by
  let U:=M.L.T'∘M.R.T
  let ψ:=fun t:ℝ=>M.a+(t:ℂ)*j
  let γ:=U∘ψ
  obtain ⟨hUd,hUm,hUi,hUP,hU0,hUj⟩:=actual_based_petal_ring_lift_injective M
  have hψ:∀t:ℝ,ψ t∈S M.A.h:=by
    intro t
    have he:(ψ t).im=M.a.im:=by simp[ψ,mul_im]
    simpa[S,he] using M.ma
  have hψc:Continuous ψ:=by dsimp[ψ];fun_prop
  have hψ0:ψ 0=M.a:=by simp[ψ]
  have hψ1:ψ 1=M.a+j:=by simp[ψ]
  refine ⟨γ,hUd.continuousOn.comp hψc.continuousOn (fun t _=>hψ t),
    fun t _=>hUm (hψ t),?_,?_,?_,?_⟩
  · change U (ψ 0)=0
    rw [hψ0]
    exact hU0
  · change U (ψ 1)=L.T' (L.T 0+j)
    rw [hψ1,actual_same_based_line_integer_points L M.L hLine j]
    exact hUj j
  · intro t ht
    change p (U (ψ t))∈M.W\K
    rw[hUP _ (hψ t)]
    exact M.A.chart.af.maps (hψ t)
  · intro t ht
    exact ⟨ψ t,hψ t,rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
