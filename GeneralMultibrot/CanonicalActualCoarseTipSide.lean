/-
Private general-degree Multibrot AL6.3 fan prefix/suffix. A true
nonperiodic attachment tip and actual periodic-petal endpoint
in the SAME genuine coarse petal sector determine ordinary marks
inside the SAME translated coarse side. The tip phase is derived
from the actual continuously landed ray, not prescribed. This is
exactly the real-side input of the verified fan prefix splice.
-/
module
public import GeneralMultibrot.CanonicalActualFanIntervalGeometry
public import GeneralMultibrot.CanonicalLandedArcMark

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot
noncomputable section
namespace GeneralMultibrot.CanonicalActualCoarseTipSide
set_option maxHeartbeats 1200000

/-- The actual tip approach in a true periodic-petal sector gives
one phase in the very translated coarse side of the original
periodic access. The real deck turn is chosen by the original
coarse mark and cannot be confused with another period. -/
theorem actual_same_coarse_sector_tip_side {d:ℕ}(hd:2≤d){c a:ℂ}{K M U:Set ℂ}
    {φ θ P:ℂ→ℂ}{h:ℝ}(E:ExteriorPair K φ θ)(hK:IsCompact K)(R:ReflectedOrdinaryEnd θ P h)
    (B:PhysicalFanInterval hd c K M U (φ:=φ) R a)
    {α γ:ℝ→ℂ}(hα:Continuous α)(hγ:Continuous γ)
    (hαU:α 0∈U)(hαa:α 0≠a)(hαout:∀t∈Ioc 0 1,α t∈Kᶜ)
    (hγK:γ 0∈K)(hγU:γ 0∈U)(hγa:γ 0≠a)(hγout:∀t∈Ioc 0 1,γ t∈Kᶜ)
    {x:ℝ}(hx:Tendsto (θ∘α) (𝓝[>] 0) (𝓝 (R.axisPhase x))):
    ∃n:ℤ,x∈Ioo (B.lo+n) (B.hi+n)∧∃q:ℂ,‖q‖=1∧
      Tendsto (θ∘γ) (𝓝[>] 0) (𝓝 q)∧q∈R.axisPhase '' Ioo (B.lo+n) (B.hi+n):=by
  obtain ⟨n,hn⟩:=B.landed α hα hαU hαa hαout x hx
  obtain ⟨q,hq,hγq,_⟩:=actual_landed_arc_direction E hK hγ hγK hγout
  obtain ⟨y,hy⟩:=R.axisPhase_onto_sphere hq
  obtain ⟨m,hm⟩:=B.landed γ hγ hγU hγa hγout y (hy.symm ▸ hγq)
  let z:=y+((n-m:ℤ):ℝ)
  have hz:z∈Ioo (B.lo+n) (B.hi+n):=by
    dsimp [z];push_cast;exact ⟨by linarith [hm.1],by linarith [hm.2]⟩
  have hqz:R.axisPhase z=q:=by dsimp [z];rw [R.axisPhase_period,hy]
  exact ⟨n,hn,q,hq,hγq,⟨z,hz,hqz⟩⟩

end GeneralMultibrot.CanonicalActualCoarseTipSide
