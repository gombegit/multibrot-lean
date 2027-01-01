/-
Private general-degree Multibrot AL6.3: the two time-1 endpoint
collars for an essential-gap replacement are real, not just
abstract end labels. If the old nonperiodic contact selects a
true fan block and the replacement ends on its very same
consecutive side, the whole side lies in that true translated
fan block. A shared physical avoiding low rectangle therefore
contains the two exact marked coordinates. For an isolated
nonperiodic component its actual AF low property suffices.
-/
module
public import GeneralMultibrot.CanonicalActualFanLowRectangle
public import GeneralMultibrot.CanonicalActualInternalGapReplacement

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1600000

lemma actual_mark_free_side_inside_block {M:Set ℝ}{a b l u x:ℝ}
    (hl:l∈M)(hu:u∈M)(hFree:Disjoint M (Ioo a b))
    (hx:x∈Ioo a b)(hxb:x∈Ioo l u) : Ioo a b⊆Ioo l u:=by
  intro y hy
  refine ⟨?_,?_⟩
  · by_contra! hn
    have hL:l∈Ioo a b:=⟨hy.1.trans_le hn,hxb.1.trans hx.2⟩
    exact disjoint_left.1 hFree hl hL
  · by_contra! hn
    have hU:u∈Ioo a b:=⟨hx.1.trans hxb.2,lt_of_le_of_lt hn hy.2⟩
    exact disjoint_left.1 hFree hu hU

/-- One true fan endpoint, and two actual coordinates on its same
fine marked side, give one common physical avoiding low rectangle.
This removes the low-rectangle premise whenever the source essential
gap has a nonperiodic endpoint in an attached inverse fan. -/
theorem actual_AL_same_marked_fan_side_collar {d:ℕ}(hd:2≤d){c p:ℂ}
    {K M U Y D:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}
    (E:ExteriorPair K φ θ)(hKF:K⊆filledJuliaSet d c)(hYK:Y⊆Kᶜ)(A:AF Y (𝓝ˢ K) P h)
    (R:ReflectedOrdinaryEnd θ P h)(I:PhysicalFanInterval hd c K M U (φ:=φ) R p)
    {ε H:ℝ}(hε:0<ε)(hH:0<H)
    (hD:∀w∈exterior,‖w‖<Real.exp ε→φ w∈U→ greenPotential d c (φ w)<H→φ w∈D)
    {n:ℤ}{a b x y:ℝ}
    (hFree:Disjoint (actualRealRayMarks hd c M R) (Ioo a b))
    (hx:x∈Ioo a b)(hy:y∈Ioo a b)(hxb:x∈Ioo (I.lo+n) (I.hi+n)):
    ∃l u τ:ℝ,0<τ∧x∈Ioo l u∧y∈Ioo l u∧
      ∀z∈S h,z∈lowRect l u τ→P z∈D:=by
  have hL : I.lo+n∈actualRealRayMarks hd c M R:=by
    obtain ⟨u,p,hu,hp,hLand,hPhase⟩:=I.leftMark
    exact ⟨u,p,hu,hp,hLand,by rw [R.axisPhase_period];exact hPhase⟩
  have hU : I.hi+n∈actualRealRayMarks hd c M R:=by
    obtain ⟨u,p,hu,hp,hLand,hPhase⟩:=I.rightMark
    exact ⟨u,p,hu,hp,hLand,by rw [R.axisPhase_period];exact hPhase⟩
  have hyb:=actual_mark_free_side_inside_block hL hU hFree hx hxb hy
  let l:ℝ:=(I.lo+n+min x y)/2
  let u:ℝ:=(I.hi+n+max x y)/2
  have hl:I.lo+(n:ℝ)<l:=by dsimp[l];linarith[lt_min hxb.1 hyb.1]
  have hu:u<I.hi+(n:ℝ):=by dsimp[u];linarith[max_lt hxb.2 hyb.2]
  have hx':x∈Ioo l u:=by
    dsimp[l,u]
    exact ⟨by linarith[min_le_left x y,hxb.1],by linarith[le_max_left x y,hxb.2]⟩
  have hy':y∈Ioo l u:=by
    dsimp[l,u]
    exact ⟨by linarith[min_le_right x y,hyb.1],by linarith[le_max_right x y,hyb.2]⟩
  obtain ⟨τ,hτ,hLow⟩:=actual_fan_interval_avoiding_rectangle hd E hKF hYK A R I hε hH hD hl hu
  exact ⟨l,u,τ,hτ,hx',hy',hLow⟩

/-- Isolated nonperiodic compact holes admit a true common
avoiding low rectangle for any two chosen real lifted marks. -/
theorem actual_AL_isolated_side_collar {K Y D:Set ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:AF Y (𝓝ˢ K) P h)(hD:IsOpen D)(hKD:K⊆D)(x y:ℝ):
    ∃l u τ:ℝ,0<τ∧x∈Ioo l u∧y∈Ioo l u∧
      ∀z∈S h,z∈lowRect l u τ→P z∈D:=by
  obtain ⟨τ,hτ,hLow⟩:=A.low D (hD.mem_nhdsSet.mpr hKD)
  let l:=min x y-1
  let u:=max x y+1
  exact ⟨l,u,τ,hτ,
    ⟨(sub_lt_self _ one_pos).trans_le (min_le_left _ _),(le_max_left _ _).trans_lt (lt_add_one _)⟩,
    ⟨(sub_lt_self _ one_pos).trans_le (min_le_right _ _),(le_max_right _ _).trans_lt (lt_add_one _)⟩,
    fun z hz hw=>hLow z hz hw.2.2⟩

end GeneralMultibrot.CanonicalFullContinuum
