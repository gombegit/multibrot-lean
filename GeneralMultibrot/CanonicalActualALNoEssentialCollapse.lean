/-
Private general-degree Multibrot AL6.3 r=0. If all nonperiodic
junctions stay in one actual attached fan, the two avoiding
coarse prefix/suffix representatives approach the same tip
ordinary phase through one actual simply connected avoiding
fan component. The complete spliced actual path has the SAME
real ideal endpoints, not merely equal phases modulo a turn.
Consequently such a coarse class is genuinely side-trivial.
-/
module
public import GeneralMultibrot.CanonicalActualNoEssentialDeck
public import GeneralMultibrot.CanonicalActualContactGlobalSplice
public import GeneralMultibrot.CanonicalActualALClassType

@[expose] public section
open Set Filter Topology Complex Function unitInterval Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualNoEssentialDeck GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalActualALNoEssentialCollapse
set_option maxHeartbeats 1900000

/-- A complete actual coarse lower-lower proper path in one
simply connected physical fan domain cannot reach the same
ordinary tip with different real deck marks. Both approaches
are physically joined by THE SAME actual lifted path. -/
theorem actual_AL_one_fan_path_same_real_tip {K Y D:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (E:ExteriorPair K φ θ)(hYK:Y⊆Kᶜ)(hY:IsOpen Y)(A:AF Y N P h)
    (R:ReflectedOrdinaryEnd θ P h)(hD:IsOpen D)(hDs:IsSimplyConnected D)(hDY:D⊆Y)
    {J K':Set ℝ}(β:ProperIdealPath h 0 0 J K')
    (hβ:∀t∈Ioo (0:I) 1,P (β.path t)∈D)
    (hPhase:R.axisPhase (β.path 1).re=R.axisPhase (β.path 0).re)
    {δ:ℝ}(hδ:0<δ)
    (hCap:φ '' (ball (R.axisPhase (β.path 0).re) δ\closedBall (0:ℂ) 1)⊆D):
    (β.path 0).re=(β.path 1).re:=by
  let c:I:=⟨1/2,by norm_num,by norm_num⟩
  have hc:c∈Ioo (0:I) 1:=by
    constructor
    · change (0:ℝ)<1/2;norm_num
    · change (1/2:ℝ)<1;norm_num
  let u:S h:=⟨β.path c,β.interior c hc⟩
  have hu:P u∈D:=hβ c hc
  have hJoin(t:I)(ht:t∈Ioo (0:I) 1):
      JoinedIn (Subtype.val ⁻¹' (P ⁻¹'D):Set (S h)) u ⟨β.path t,β.interior t ht⟩:=by
    have hTime(v:I):Icc.convexComb c t v∈Ioo (0:I) 1:=by
      have h₀: (0:ℝ)<min (c:ℝ) (t:ℝ):=lt_min hc.1 ht.1
      have h₁:max (c:ℝ) (t:ℝ)<1:=max_lt hc.2 ht.2
      change (0:ℝ)<(Icc.convexComb c t v:I).1∧(Icc.convexComb c t v:I).1<1
      rw [Icc.coe_convexComb]
      constructor
      · nlinarith [v.2.1,v.2.2,min_le_left (c:ℝ) (t:ℝ),min_le_right (c:ℝ) (t:ℝ),
          mul_nonneg (sub_nonneg.mpr v.2.2) (sub_nonneg.mpr (min_le_left (c:ℝ) (t:ℝ))),
          mul_nonneg v.2.1 (sub_nonneg.mpr (min_le_right (c:ℝ) (t:ℝ)))]
      · nlinarith [v.2.1,v.2.2,le_max_left (c:ℝ) (t:ℝ),le_max_right (c:ℝ) (t:ℝ),
          mul_nonneg (sub_nonneg.mpr v.2.2) (sub_nonneg.mpr (le_max_left (c:ℝ) (t:ℝ))),
          mul_nonneg v.2.1 (sub_nonneg.mpr (le_max_right (c:ℝ) (t:ℝ)))]
    let μ:Path u (⟨β.path t,β.interior t ht⟩:S h):=
      ⟨⟨fun v=>⟨β.path (Icc.convexComb c t v),β.interior _ (hTime v)⟩,
        (β.path.continuous.comp (Icc.continuous_convexComb c t)).subtype_mk _⟩,
        by apply Subtype.ext;change β.path (Icc.convexComb c t 0)=β.path c;simp,
        by apply Subtype.ext;change β.path (Icc.convexComb c t 1)=β.path t;simp⟩
    exact ⟨μ,fun v=>hβ _ (hTime v)⟩
  let ζ:ℝ→ℂ:=(actualProperPath β).extend
  let η:ℝ→ℂ:=fun t=>ζ (1-t)
  have hζL:=actual_proper_lower_start_limit β
  have hFlip:Tendsto (fun t:ℝ=>1-t) (𝓝[>] (0:ℝ)) (𝓝[<] 1):=approach_flip_zero
  have hηL:= (actual_proper_lower_finish_limit β).comp hFlip
  have hζ:∀ᶠ t in 𝓝[>] (0:ℝ),∃ht:ζ t∈S h,
      JoinedIn (Subtype.val ⁻¹' (P ⁻¹'D):Set (S h)) u ⟨ζ t,ht⟩:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    dsimp [ζ]
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact ⟨β.interior _ ⟨ht.1,ht.2⟩,hJoin _ ⟨ht.1,ht.2⟩⟩
  have hη:∀ᶠ t in 𝓝[>] (0:ℝ),∃ht:η t∈S h,
      JoinedIn (Subtype.val ⁻¹' (P ⁻¹'D):Set (S h)) u ⟨η t,ht⟩:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have h':1-t∈Ioo (0:ℝ) 1:=⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    dsimp [η,ζ]
    rw [Path.extend_apply _ ⟨h'.1.le,h'.2.le⟩]
    exact ⟨β.interior _ ⟨h'.1,h'.2⟩,hJoin _ ⟨h'.1,h'.2⟩⟩
  exact actual_no_essential_same_real_tip E hYK hY A R hD hDs hDY hδ hCap hu hζL hηL hζ hη hPhase

/-- Same original active translated side on the two ends of a
zero-essential actual coarse fan path. The proof excludes a
nontrivial relative turn, even when every original intervening
junction excursion was only a hop. -/
theorem actual_AL_one_fan_path_side_trivial {K Y D:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (E:ExteriorPair K φ θ)(hYK:Y⊆Kᶜ)(hY:IsOpen Y)(A:AF Y N P h)
    (R:ReflectedOrdinaryEnd θ P h)(hD:IsOpen D)(hDs:IsSimplyConnected D)(hDY:D⊆Y)
    {m:ℕ}(r:ℕ→ℝ)(hlt:∀j<m,r j<r (j+1))(hper:r m=r 0+1)
    {i j:Fin m}{n l:ℤ}
    (β:ProperIdealPath h 0 0 (Ioo (r i+n) (r (i.val+1)+n)) (Ioo (r j+l) (r (j.val+1)+l)))
    (hβ:∀t∈Ioo (0:I) 1,P (β.path t)∈D)
    (hPhase:R.axisPhase (β.path 1).re=R.axisPhase (β.path 0).re)
    {δ:ℝ}(hδ:0<δ)
    (hCap:φ '' (ball (R.axisPhase (β.path 0).re) δ\closedBall (0:ℂ) 1)⊆D):
    r i+n=r j+l∧r (i.val+1)+n=r (j.val+1)+l:=
  actual_no_essential_same_coarse_side r hlt hper
    (actual_AL_one_fan_path_same_real_tip E hYK hY A R hD hDs hDY β hβ hPhase hδ hCap)
    β.start.1 β.finish.1

end GeneralMultibrot.CanonicalActualALNoEssentialCollapse
