/-
Private general-degree Multibrot AL6.3 r=0. The two genuine
fan-tip approach paths in the SAME lifted avoiding component
have exactly the same REAL lower mark, not merely one circular
phase. If both original coarse side classes admit sliding to
that mark inside their actual side intervals, the intervals are
identical with the SAME deck turn. This excludes a hidden
coarse essential return in the zero-essential-piece case.
-/
module
public import GeneralMultibrot.CanonicalActualFanNoEssential
public import GeneralMultibrot.CanonicalActualPairedMarksNoCross

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.CanonicalActualNoEssentialDeck
set_option maxHeartbeats 1300000

/-- Actual same lifted fan component and physical ordinary tip
phase force equality of the finite real tip mark. -/
theorem actual_no_essential_same_real_tip {K Y D:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (E:ExteriorPair K φ θ)(hYK:Y⊆Kᶜ)(hY:IsOpen Y)(A:AF Y N P h)(R:ReflectedOrdinaryEnd θ P h)
    (hD:IsOpen D)(hDs:IsSimplyConnected D)(hDY:D⊆Y)
    {x y δ:ℝ}(hδ:0<δ)(hCap:φ '' (ball (R.axisPhase x) δ\closedBall (0:ℂ) 1)⊆D)
    {u:S h}(hu:P u∈D){ζ η:ℝ→ℂ}
    (hζL:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)))
    (hηL:Tendsto η (𝓝[>] (0:ℝ)) (𝓝[S h] (y:ℂ)))
    (hζ:∀ᶠ t in 𝓝[>] (0:ℝ),∃ ht:ζ t∈S h,JoinedIn (Subtype.val ⁻¹' (P⁻¹' D):Set (S h)) u ⟨ζ t,ht⟩)
    (hη:∀ᶠ t in 𝓝[>] (0:ℝ),∃ ht:η t∈S h,JoinedIn (Subtype.val ⁻¹' (P⁻¹' D):Set (S h)) u ⟨η t,ht⟩)
    (hPhase:R.axisPhase y=R.axisPhase x):x=y:=by
  have hηq:Tendsto (θ∘P∘η) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x)):=hPhase ▸ ((actual_reflected_general_phase R y).comp hηL)
  have hηX:=actual_fan_same_component_tip_limit E hYK hY A R hD hDs hDY hδ hCap hu hζL hζ hη hηq
  have he:(x:ℂ)=(y:ℂ):=tendsto_nhds_unique (hηX.mono_right nhdsWithin_le_nhds) (hηL.mono_right nhdsWithin_le_nhds)
  exact_mod_cast he

/-- If the two exact tip coordinates are the same, their genuine
strictly sorted one-turn side labels agree. This is the final
non-circular mark/deck conclusion in the no-essential fan case. -/
theorem actual_no_essential_same_coarse_side {m:ℕ}(r:ℕ→ℝ)
    (hlt:∀j<m,r j<r (j+1))(hper:r m=r 0+1)
    {i j:Fin m}{n l:ℤ}{x y:ℝ}(hxy:x=y)
    (hx:x∈Ioo (r i+n) (r (i.val+1)+n))
    (hy:y∈Ioo (r j+l) (r (j.val+1)+l)):
    r i+n=r j+l∧r (i.val+1)+n=r (j.val+1)+l:=by
  subst y
  let D:=actualIncreasingSidePartition (ι:=Unit) (fun _=>m) (fun _=>r)
    (fun _=>hlt) (fun _=>hper)
  exact D.overlap () i j n l ⟨x,hx,hy⟩

end GeneralMultibrot.CanonicalActualNoEssentialDeck
