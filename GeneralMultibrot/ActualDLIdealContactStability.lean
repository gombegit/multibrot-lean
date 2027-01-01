/-
DL5 endpoint label stability at ideal old-strip points. A compact
added continuum can approach a lower mark only on its own side of
an actual free vertical cut. This proves the closed-label crossing
also for arcs having one/both ideal old endpoints, without assuming
a Jordan boundary or locally connected physical continuum.
-/
module
public import GeneralMultibrot.ActualDLNestedVerticalCut
public import GeneralMultibrot.ActualDLAttachedLiftContinuum

@[expose] public section
open Set Filter Topology Function Complex Metric unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

/-- Uniform neighborhood of any old lower real point on one side
of a true free cut cannot meet an actual compact added component
attached strictly on the OTHER side. -/
theorem actual_ideal_contact_stability {h k:ℝ}(hh:0<h)(hk:0<k){J:ℂ→ℂ}
    (Jd:DifferentiableOn ℂ J (S k))(Jm:MapsTo J (S k) (S h))(Ji:InjOn J (S k))
    (hTop:∀r∈Ioo 0 h,∃ δ > 0, ∀ z ∈ S k, k - δ < z.im → r < (J z).im)
    {a c x:ℝ}(hc:Tendsto J (𝓝[S k] (a:ℂ)) (𝓝 (c:ℂ)))(hxc:x≠c):
    ∃ε>0,∀ {C:Set ℂ}{y:ℝ}{w:ℂ},IsCompact C→IsPreconnected C→(y:ℂ)∈C→w∈C→
      w∈ball (x:ℂ) ε→(∀z∈C,z=(y:ℂ)∨(z∈S h∧z∉J '' S k))→
      ¬((x<c∧c<y)∨(y<c∧c<x)):=by
  obtain ⟨η,hη,hAvoid⟩:=actual_nested_vertical_avoids_other_axis hk Jd Jm hc hxc.symm hh
    (hTop (h/2) ⟨half_pos hh,half_lt_self hh⟩)
  let ε:=min η (dist (x:ℂ) (c:ℂ)/2)
  have hdist:0<dist (x:ℂ) (c:ℂ):=dist_pos.mpr (fun he=>hxc (ofReal_injective he))
  have hε:0<ε:=lt_min hη (half_pos hdist)
  refine ⟨ε,hε,?_⟩
  intro C y w hCc hCp hy hw hwB hC hord
  let L:=segment ℝ (x:ℂ) w
  have hLc:IsCompact L:=TauCeti.isCompact_segment _ _ _
  have hLp:IsPreconnected L:=(convex_segment (𝕜:=ℝ) (x:ℂ) w).isPreconnected
  have hxL:(x:ℂ)∈L:=left_mem_segment _ _ _
  have hwL:w∈L:=right_mem_segment _ _ _
  have hLB:L⊆ball (x:ℂ) ε:=(convex_ball _ _).segment_subset (mem_ball_self hε) hwB
  have hwH:0≤w.im∧w.im<h:=by
    rcases hC w hw with he|he
    · simp [he,hh]
    · exact ⟨he.1.1.le,he.1.2⟩
  have hLH:∀z∈L,0≤z.im∧z.im<h:=by
    have hConv:Convex ℝ {z:ℂ|0≤z.im∧z.im<h}:=by
      intro z hz w hw p q hp hq hpq
      have he:p•z.im+q•w.im∈Ico 0 h:=convex_Ico (0:ℝ) h hz hw hp hq hpq
      simpa [Complex.real_smul,smul_eq_mul,mul_im] using he
    exact fun z hz=>hConv.segment_subset (by simp [hh]) hwH hz
  let Z:=L∪C
  have hZc:IsCompact Z:=hLc.union hCc
  have hZp:IsPreconnected Z:=hLp.union w hwL hw hCp
  have hZH:∀z∈Z,0≤z.im∧z.im<h:=by
    intro z hz
    rcases hz with hz|hz
    · exact hLH _ hz
    · rcases hC z hz with rfl|he
      · simp [hh]
      · exact ⟨he.1.1.le,he.1.2⟩
  have hZx:(x:ℂ)∈Z:=Or.inl hxL
  have hZy:(y:ℂ)∈Z:=Or.inr hy
  have hyc:y≠c:=by rcases hord with h|h;exact h.2.ne';exact h.1.ne
  have hZA:∀z∈Z,z≠(c:ℂ)∧∀t∈Ioo 0 k,z≠J (vert a t):=by
    intro z hz
    rcases hz with hz|hz
    · have hzB:=hLB hz
      refine ⟨fun he=>?_ ,fun t ht he=>hAvoid t ht (mem_ball.mpr ?_)⟩
      · have h:=mem_ball.mp hzB
        rw [he,dist_comm] at h
        dsimp [ε] at h
        linarith [min_le_right η (dist (x:ℂ) (c:ℂ)/2)]
      · rw [←he]
        exact (mem_ball.mp hzB).trans_le (min_le_left _ _)
    · rcases hC _ hz with rfl|he
      · exact ⟨fun he=>hyc (ofReal_injective he),fun t ht he=>by
          have hpos:0<(J (vert a t)).im:=(Jm (vert_mem ht)).1
          rw [←he] at hpos;simp at hpos⟩
      · exact ⟨fun e=>by have hp:0<z.im:=he.1.1;rw [e] at hp;simp at hp,
          fun t ht e=>he.2 ⟨_,vert_mem ht,e.symm⟩⟩
  obtain ⟨z,hz,hMax⟩:=hZc.exists_isMaxOn ⟨_,hZx⟩ continuous_im.continuousOn
  let r:ℝ:=(z.im+h)/2
  have hr:0<r:=by dsimp [r];linarith [(hZH z hz).1]
  have hrh:r<h:=by dsimp [r];linarith [(hZH z hz).2]
  have hZr:∀z'∈Z,0≤z'.im∧z'.im<r:=fun z' hz'=>⟨(hZH _ hz').1,by
    have hh':z'.im≤z.im:=hMax hz';dsimp [r];linarith [(hZH z hz).2]⟩
  obtain ⟨α,hα0,hαI,hαP⟩:=actual_nested_vertical_cut hk Jd Jm Ji hc hr hrh (hTop _ ⟨hr,hrh⟩)
  have hHit:(Z∩range α.path).Nonempty:=by
    rcases hord with h|h
    · apply actual_vertical_cut_blocks_attached_continuum hr α hαI hZc hZp hZr hZx hZy
      rw [hα0];simpa using h
    · apply actual_vertical_cut_blocks_attached_continuum hr α hαI hZc hZp hZr hZy hZx
      rw [hα0];simpa using h
  obtain ⟨z',hz',t,rfl⟩:=hHit
  by_cases ht:t=0
  · rw [ht,hα0] at hz'
    exact (hZA _ hz').1 rfl
  · obtain ⟨s,hs,he⟩:=hαP t (lt_of_le_of_ne t.2.1 (Ne.symm ht))
    exact (hZA _ hz').2 s hs he

end GeneralMultibrot.ActualDLRealAttachment
