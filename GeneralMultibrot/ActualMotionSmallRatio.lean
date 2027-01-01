/- Uniform weak quasisymmetry of actual holomorphic-motion time
maps on a compact parameter disk, directly from the verified
Schottky theorem and logarithmic Harnack, without assuming QC distortion. -/
module
public import GeneralMultibrot.ActualMotionQuasisymmetry
public import GeneralMultibrot.UnboundedDelaySchottky
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ElementarySchottkyConsequences
open GeneralMultibrot.UnboundedDelaySchottky
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1200000

theorem omitted_arbitrarily_small_uniform (ε:ℝ) (hε:0<ε) :
    ∃ δ:ℝ,0<δ∧δ≤1 ∧ ∀ g:ℂ→ℂ,DifferentiableOn ℂ g (ball 0 1)→
      (∀ z∈ball (0:ℂ) 1,g z≠0∧g z≠1)→‖g 0‖≤δ→
      ∀ s:ℂ,‖s‖≤1/2→‖g s‖≤ε:=by
  obtain ⟨S,hS⟩:=schottky.along 1 (1/8:ℝ) (3/4:ℝ) (by norm_num)
  obtain ⟨T,hT,hH⟩:=harnack_log (R:=3/4) (ρ:=1/2) (by norm_num) (by norm_num)
  let M:=max 1 S+1
  have hM1:1≤M:=by dsimp [M];linarith [le_max_left (1:ℝ) S]
  have hM:0<M:=by linarith
  let δ:=min 1 (M/Real.exp (T*(Real.log (M/ε)+1)))
  have hδ:0<δ:=by dsimp [δ];positivity
  have hδ1:δ≤1:=min_le_left _ _
  refine ⟨δ,hδ,hδ1,?_⟩
  intro g hg h01 hg0 s hs
  have hBg:∀ z∈ball (0:ℂ) (3/4),‖g z‖<M:=by
    intro z hz
    have hz1:‖z‖≤3/4:=(mem_ball_zero_iff.1 hz).le
    have hgB:∀ x∈segment ℝ (0:ℂ) z,ball x (1/8)⊆ball 0 1:=by
      intro x hx w hw
      rw [segment_eq_image'] at hx
      obtain ⟨t,ht,rfl⟩:=hx
      simp only [sub_zero,zero_add] at hw
      rw [mem_ball_iff_norm] at hw
      have htN:‖(t:ℝ) • z‖≤3/4:=by
        rw [norm_smul,Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz1
      rw [mem_ball_zero_iff]
      linarith [norm_le_norm_sub_add w (t•z)]
    have hh:=hS g 0 z (by simpa using hz1)
      (fun x hx=>⟨hg.mono (hgB x hx),fun v hv=>h01 v (hgB x hx hv)⟩) (hg0.trans hδ1)
    exact hh.trans_lt (by dsimp [M];linarith [le_max_right (1:ℝ) S])
  have hg' := hg.mono (ball_subset_ball (by norm_num : (3/4:ℝ)≤1))
  have hN:∀ z∈ball (0:ℂ) (3/4),g z≠0∧‖g z‖<M:=fun z hz=>
    ⟨(h01 z (ball_subset_ball (by norm_num : (3/4:ℝ)≤1) hz)).1,hBg z hz⟩
  have h0B:(0:ℂ)∈ball (0:ℂ) (3/4):=mem_ball_self (by norm_num)
  have hsB:s∈ball (0:ℂ) (3/4):=mem_ball_zero_iff.2 (hs.trans_lt (by norm_num))
  have h0pos:0<‖g 0‖:=norm_pos_iff.2 (hN 0 h0B).1
  have hspos:0<‖g s‖:=norm_pos_iff.2 (hN s hsB).1
  have hHH:=hH g M hM hg' hN 0 s (by simp) hs (Or.inl rfl)
  have hStart:T*(Real.log (M/ε)+1)≤Real.log (M/‖g 0‖):=by
    rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ h0pos]
    have he:‖g 0‖≤M/Real.exp (T*(Real.log (M/ε)+1)):=hg0.trans (min_le_right _ _)
    have :=(le_div_iff₀ (Real.exp_pos _)).1 he
    nlinarith
  have hLog:Real.log (M/ε)≤Real.log (M/‖g s‖):=by
    have h:=hStart.trans hHH
    nlinarith
  have he:M/ε≤M/‖g s‖:=(Real.log_le_log_iff (by positivity) (by positivity)).1 hLog
  exact (div_le_div_iff_of_pos_left hM hε hspos).1 he

/-- Actual Słodkowski motion time maps satisfy the weak
quasisymmetry used in the physical passage. -/
theorem actual_motion_arbitrarily_small_time_ratio (ε:ℝ) (hε:0<ε) :
    ∃ δ:ℝ,0<δ∧δ≤1∧∀ M:GeneralMultibrot.Slod.Motion,∀ a b z:ℂ,
      ‖z-a‖≤δ*‖b-a‖→∀ s:ℂ,‖s‖≤1/2→
      ‖M.H s z-M.H s a‖≤ε*‖M.H s b-M.H s a‖:=by
  obtain ⟨δ,hδ,hδ1,hSmall⟩:=omitted_arbitrarily_small_uniform ε hε
  refine ⟨min δ (1/2),by positivity,(min_le_left _ _).trans hδ1,?_⟩
  intro M a b z hz s hs
  by_cases hab:b=a
  · rw [hab,sub_self,norm_zero,mul_zero] at hz
    have he:z=a:=sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hz (norm_nonneg _)))
    simp [he,hab]
  by_cases hza:z=a
  · simp [hza];positivity
  have hzb:z≠b:=by
    intro he
    rw [he] at hz
    have hp:0<‖b-a‖:=norm_pos_iff.2 (sub_ne_zero.2 hab)
    have hh:=mul_le_mul_of_nonneg_right (min_le_right δ (1/2:ℝ)) hp.le
    linarith
  let g:ℂ→ℂ:=fun t=>(M.H t z-M.H t a)/(M.H t b-M.H t a)
  have hDen:∀ t:ℂ,M.H t b-M.H t a≠0:=fun t he=>hab ((M.H t).injective (sub_eq_zero.1 he))
  have hg:DifferentiableOn ℂ g (ball 0 1):=
    ((M.hol z).sub (M.hol a)).div ((M.hol b).sub (M.hol a)) fun t _=>hDen t
  have h01:∀ t∈ball (0:ℂ) 1,g t≠0∧g t≠1:=by
    intro t ht
    have he:M.H t z-M.H t a≠0:=fun hh=>hza ((M.H t).injective (sub_eq_zero.1 hh))
    refine ⟨div_ne_zero he (hDen t),fun h=>hzb ((M.H t).injective ?_)⟩
    have hh:=(div_eq_one_iff_eq (hDen t)).1 h
    linear_combination hh
  have hg0:‖g 0‖≤δ:=by
    dsimp [g]
    rw [M.start,M.start,M.start,norm_div,div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hab))]
    exact hz.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have hgS:=hSmall g hg h01 hg0 s hs
  dsimp [g] at hgS
  rw [norm_div,div_le_iff₀ (norm_pos_iff.2 (hDen s))] at hgS
  linarith
end GeneralMultibrot.ActualMotionQuasisymmetry
