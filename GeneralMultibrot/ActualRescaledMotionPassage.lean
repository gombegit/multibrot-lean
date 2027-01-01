/- Actual holomorphic motions on arbitrary parameter disks and
physical relative passage with uniform length cost. Rescaling adapted
from Kaarel Kurik MLC/SlodE.lean Apache-2.0 pinned
1927e00ddc59c199d6968d699b3ab8f20c5e8296. -/
module
public import GeneralMultibrot.ActualMotionRelativePassage
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real ENNReal
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedDiskMetric
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1400000

/-- the motion of `Centers.MotionExt`, with the parameter `μ = μ₀ + R s` -/
theorem rescaled_ext {A : Set ℂ} {μ₀ : ℂ} {R : ℝ} {F : ℂ → ℂ → ℂ} (hR : 0 < R) (h1 : ∀ a ∈ A, DifferentiableOn ℂ (fun μ => F μ a) (ball μ₀ R))
    (h2 : ∀ μ ∈ ball μ₀ R, InjOn (F μ) A) (h3 : ∀ a ∈ A, F μ₀ a = a) :
    ∃ M : GeneralMultibrot.Slod.Motion, ∀ a ∈ A, ∀ μ ∈ ball μ₀ R, M.H ((μ - μ₀) / R) a = F μ a := by
  have hR' : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
  have hmem : ∀ s ∈ ball (0 : ℂ) 1, μ₀ + R * s ∈ ball μ₀ R := fun s hs => by
    rw [mem_ball_zero_iff] at hs
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hR.le]; exact mul_lt_of_lt_one_right hR hs
  obtain ⟨M, hM⟩ := GeneralMultibrot.Slod.exists_motion (A := A) (m := fun s a => F (μ₀ + R * s) a)
    ⟨fun a ha => by simpa using h3 a ha, fun a ha => (h1 a ha).comp (by fun_prop) hmem, fun s hs => h2 _ (hmem s hs)⟩
  refine ⟨M, fun a ha μ hμ => ?_⟩
  rw [mem_ball, dist_eq_norm] at hμ
  rw [hM _ (by rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact hμ) a ha, mul_div_cancel₀ _ hR', add_sub_cancel]

lemma rescale_cont (μ₀ : ℂ) (R : ℝ) : Continuous fun p : ℂ × ℂ => ((p.1 - μ₀) / (R : ℂ), p.2) := by
  have h : Continuous fun p : ℂ × ℂ => (p.1 - μ₀) * (R : ℂ)⁻¹ := (continuous_fst.sub continuous_const).mul continuous_const
  simp only [div_eq_mul_inv]
  exact h.prodMk continuous_snd

lemma rescale_maps {μ₀ : ℂ} {R : ℝ} (hR : 0 < R) : MapsTo (fun p : ℂ × ℂ => ((p.1 - μ₀) / (R : ℂ), p.2)) (ball μ₀ R ×ˢ univ) (ball 0 1 ×ˢ univ) := fun p hp => by
  have := hp.1
  rw [mem_ball, dist_eq_norm] at this
  exact ⟨by rw [mem_ball_zero_iff, norm_div, norm_real, Real.norm_of_nonneg hR.le, div_lt_one hR]; exact this, trivial⟩

lemma rescale_motion (M : GeneralMultibrot.Slod.Motion) {μ₀ : ℂ} {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun p : ℂ × ℂ => M.H ((p.1 - μ₀) / R) p.2) (ball μ₀ R ×ˢ univ) ∧ ContinuousOn (fun p : ℂ × ℂ => (M.H ((p.1 - μ₀) / R)).symm p.2) (ball μ₀ R ×ˢ univ) := by
  have h1 := M.cont.comp (rescale_cont μ₀ R).continuousOn (rescale_maps hR)
  have h2 := M.cont_symm.comp (rescale_cont μ₀ R).continuousOn (rescale_maps hR)
  exact ⟨h1, h2⟩


/-- True motion on a parameter disk, normalized at its center.
Every half-radius time map extends the given physical motion and
has bounded hyperbolic path-lift cost. -/
theorem actual_rescaled_motion_passage :
    ∃ C:ℝ,0<C∧∀ (A:Set ℂ)(μ₀:ℂ)(R:ℝ)(F:ℂ→ℂ→ℂ),0<R→
      (∀ a∈A,DifferentiableOn ℂ (fun μ=>F μ a) (ball μ₀ R))→
      (∀ μ∈ball μ₀ R,InjOn (F μ) A)→(∀ a∈A,F μ₀ a=a)→
      ∃ H:ℂ → (ℂ ≃ₜ ℂ),
      (∀ a∈A,∀ μ∈ball μ₀ R,H μ a=F μ a) ∧ H μ₀=Homeomorph.refl ℂ ∧
      ContinuousOn (fun p : ℂ × ℂ => H p.1 p.2) (ball μ₀ R ×ˢ univ) ∧
      ContinuousOn (fun p : ℂ × ℂ => (H p.1).symm p.2) (ball μ₀ R ×ˢ univ) ∧
      ∀ μ:ℂ,‖μ-μ₀‖≤R/2→∀ E:Set ℂ,E.Finite→E.Nonempty→
      ∀ Q:ℂ→ℂ,Univ (H μ '' E)ᶜ Q→
      ∀ γ:ℝ→ℂ,LocallyLipschitz γ→(∀ t∈Icc (0:ℝ) 1,γ t∉E)→
      ∀ ℓ:ℝ,0≤ℓ→len (ed E) γ 0 1≤ENNReal.ofReal ℓ→
      ∀ U:ℝ→ℂ,ContinuousOn U (Icc (0:ℝ) 1)→
        (∀ t∈Icc (0:ℝ) 1,‖U t‖<1∧Q (U t)=H μ (γ t))→
      dd (U 0) (U 1)≤C*(1+ℓ):=by
  obtain ⟨C,hC,hPass⟩:=actual_motion_relative_passage
  refine ⟨C,hC,?_⟩
  intro A μ₀ R F hR h1 h2 h3
  obtain ⟨M,hM⟩:=rescaled_ext hR h1 h2 h3
  let H:ℂ → (ℂ ≃ₜ ℂ):=fun μ=>M.H ((μ-μ₀)/R)
  have hH0:H μ₀=Homeomorph.refl ℂ:=by
    dsimp [H];rw [sub_self,zero_div];exact Homeomorph.ext M.start
  have hcont:=rescale_motion (μ₀:=μ₀) M hR
  refine ⟨H,hM,hH0,hcont.1,hcont.2,?_⟩
  intro μ hμ E hEf hEn Q hQ γ hγ hAvoid ℓ hℓ hLen U hUc hU
  have hsmall:‖(μ-μ₀)/(R:ℂ)‖≤1/2:=by
    rw [norm_div,norm_real,Real.norm_of_nonneg hR.le,div_le_iff₀ hR]
    linarith
  exact hPass M E hEf hEn ((μ-μ₀)/R) hsmall Q hQ γ hγ hAvoid ℓ hℓ hLen U hUc hU
end GeneralMultibrot.ActualMotionQuasisymmetry
