/- Private general-degree AL6.3. Same marked fine side retains
periodic landing for genuine completed physical inverse paths.
The path may return to its original island at time 1; only its
initial accessible germ is used. -/
module
public import GeneralMultibrot.ActualALPeriodicFineSide
public import GeneralMultibrot.CanonicalActualGapPhase

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.ActualALRelativeFanPresetMark GeneralMultibrot.ActualALPeriodicFineSide
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALPeriodicFineCompletedSide
set_option maxHeartbeats 1800000

theorem actual_periodic_completed_same_fine_side {d m:ℕ}{hd:2≤d}{c:ℂ}{K E M W:Set ℂ}
    {F:Fin m→Set ℂ}{tip:Fin m→ℂ}{η:ℝ→ℂ}{ψ ξ P:ℂ→ℂ}{h e f:ℝ}
    {R:ReflectedOrdinaryEnd ξ P h}
    (G:RelativeFanMarkedConfiguration hd c K E M W F tip η (ψ:=ψ) R)
    (E':ExteriorPair E ψ ξ){Y:Set ℂ}(A:AF Y (𝓝ˢ E) P h)(hYE:Y⊆Eᶜ)
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 e J L)(β:ProperIdealPath h 0 f J' L')
    {p q p' q':ℂ}(old:Path p q)(new:Path p' q')
    (hOld:∀v∈Ioo (0:I) 1,old v=P (α.path v))(hNew:∀v∈Ioo (0:I) 1,new v=P (β.path v))
    (hp:p∈K)(hp':p'∈E)(hNe:∀i,p≠tip i)
    {l u:ℝ}(hFree:Disjoint (actualRealRayMarks hd c M R) (Ioo l u))
    (hx:(α.path 0).re∈Ioo l u)(hy:(β.path 0).re∈Ioo l u):p'∈K:=by
  let a:ℝ→ℂ:=fun t=>old.extend (t/2)
  let b:ℝ→ℂ:=fun t=>new.extend (t/2)
  have ha:Continuous a:=old.continuous_extend.comp (continuous_id.div_const _)
  have hb:Continuous b:=new.continuous_extend.comp (continuous_id.div_const _)
  have ha0:a 0=p:=by simp[a,Path.extend_zero]
  have hb0:b 0=p':=by simp[b,Path.extend_zero]
  have hScale:Tendsto (fun t:ℝ=>t/2) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    simpa [div_eq_mul_inv,mul_comm] using actual_positive_scale_lower_nhds (show (0:ℝ)<2⁻¹ by norm_num)
  have hAOut:∀t∈Ioc (0:ℝ) 1,a t∈Eᶜ:=by
    intro t ht
    have ht':t/2∈Ioo (0:ℝ) 1:=⟨by positivity [ht.1],by linarith [ht.2]⟩
    change old.extend (t/2)∈Eᶜ
    rw [Path.extend_apply _ ⟨ht'.1.le,ht'.2.le⟩,hOld _ ht']
    exact hYE (A.maps (α.interior _ ht'))
  have hBOut:∀t∈Ioc (0:ℝ) 1,b t∈Eᶜ:=by
    intro t ht
    have ht':t/2∈Ioo (0:ℝ) 1:=⟨by positivity [ht.1],by linarith [ht.2]⟩
    change new.extend (t/2)∈Eᶜ
    rw [Path.extend_apply _ ⟨ht'.1.le,ht'.2.le⟩,hNew _ ht']
    exact hYE (A.maps (β.interior _ ht'))
  have hAL:Tendsto (ξ∘a) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase (α.path 0).re)):=by
    refine (((actual_reflected_general_phase R _).comp (actual_proper_lower_start_limit α)).comp hScale).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have ht':t/2∈Ioo (0:ℝ) 1:=⟨by positivity [ht.1],by linarith [ht.2]⟩
    change ξ (P ((actualProperPath α).extend (t/2)))=ξ (old.extend (t/2))
    rw [Path.extend_apply _ ⟨ht'.1.le,ht'.2.le⟩,Path.extend_apply _ ⟨ht'.1.le,ht'.2.le⟩,hOld _ ht']
    rfl
  have hBL:Tendsto (ξ∘b) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase (β.path 0).re)):=by
    refine (((actual_reflected_general_phase R _).comp (actual_proper_lower_start_limit β)).comp hScale).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    have ht':t/2∈Ioo (0:ℝ) 1:=⟨by positivity [ht.1],by linarith [ht.2]⟩
    change ξ (P ((actualProperPath β).extend (t/2)))=ξ (new.extend (t/2))
    rw [Path.extend_apply _ ⟨ht'.1.le,ht'.2.le⟩,Path.extend_apply _ ⟨ht'.1.le,ht'.2.le⟩,hNew _ ht']
    rfl
  have hpK:=actual_same_fine_side_lands_periodic G E' a b ha hb (ha0.symm ▸ hp) (hb0.symm ▸ hp')
    (fun i he=>hNe i (ha0.symm.trans he)) hAOut hBOut hFree hx hy hAL hBL
  rwa [hb0] at hpK

end GeneralMultibrot.ActualALPeriodicFineCompletedSide
