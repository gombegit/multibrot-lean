/- Degree-neutral short-loop topology adapted from Kaarel Kurik,
MLC/Shorten.lean 190, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0. Proof is for the actual universal disk covering, not an
abelian winding-number criterion (every subloop must have index zero). -/
module
public import GeneralMultibrot.UnboundedPLYLoopMetric
public import GeneralMultibrot.UnboundedPunctureCharts
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Basic
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.Ball.Exterior
public import GeneralMultibrot.TauCeti.Geometry.Manifold.Connected

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ComplexConjugate ENNReal
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts
open GeneralMultibrot.UnboundedPLYLoopMetric (lift_continuous_convex)
namespace GeneralMultibrot.UnboundedShorten
set_option maxHeartbeats 2000000
lemma bump_homeo {a b : ℂ} {r : ℝ} (hb : b ∈ ball a r) :
    ∃ h : ℂ ≃ₜ ℂ, h a = b ∧ ∀ x ∉ ball a r, h x = x := by
  have hr : 0 < r := pos_of_mem_ball hb
  have hd : ‖b - a‖ < r := mem_ball_iff_norm.1 hb
  set c : NNReal := ⟨‖b - a‖ / r, by positivity⟩ with hc
  set f : ℂ → ℂ := fun x => x + (max 0 (1 - ‖x - a‖ / r) : ℝ) * (b - a) with hf
  have h1 : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ c := by
    intro x _ y _
    have e : f x - f y - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (x - y) =
        ((max 0 (1 - ‖x - a‖ / r) - max 0 (1 - ‖y - a‖ / r) : ℝ) : ℂ) * (b - a) := by
      simp [hf]; ring
    rw [e, norm_mul, norm_real, Real.norm_eq_abs]
    have h2 : |max 0 (1 - ‖x - a‖ / r) - max 0 (1 - ‖y - a‖ / r)| ≤ ‖x - y‖ / r := by
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      · have : (1 - ‖x - a‖ / r) - (1 - ‖y - a‖ / r) = (‖y - a‖ - ‖x - a‖) / r := by ring
        rw [this, abs_div, abs_of_pos hr]
        gcongr
        refine (abs_norm_sub_norm_le _ _).trans ?_
        rw [sub_sub_sub_cancel_right, norm_sub_rev]
    calc _ ≤ ‖x - y‖ / r * ‖b - a‖ := by gcongr
      _ = _ := by rw [hc]; change _ = ‖b - a‖ / r * ‖x - y‖; ring
  have h3 : c < ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      ext; simp
    rw [this, inv_one, ← NNReal.coe_lt_coe]
    change ‖b - a‖ / r < 1
    rwa [div_lt_one hr]
  refine ⟨h1.toHomeomorph f (Or.inr h3), ?_, fun x hx => ?_⟩
  · change f a = b; simp [hf]
  · change f x = x
    have : 1 ≤ ‖x - a‖ / r := by
      rw [one_le_div hr]; rw [mem_ball_iff_norm, not_lt] at hx; exact hx
    simp only [hf]; rw [max_eq_left (by linarith)]; simp

/-- Points of a connected open set can be exchanged by homeomorphisms that fix the complement. -/
lemma homogeneous {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
    ∃ h : ℂ ≃ₜ ℂ, h a = b ∧ ∀ x ∉ U, h x = x := by
  refine hc.induction₂' (fun a b => ∃ h : ℂ ≃ₜ ℂ, h a = b ∧ ∀ x ∉ U, h x = x) (fun x hx => ?_)
    (fun x y z _ _ _ => ?_) ha hb
  · obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x hr)] with y hy
    obtain ⟨h, h1, h2⟩ := bump_homeo hy
    exact ⟨⟨h, h1, fun z hz => h2 z fun hz' => hz (hrU hz')⟩, h.symm, by rw [← h1, h.symm_apply_apply],
      fun z hz => by rw [h.symm_apply_eq, h2 z fun hz' => hz (hrU hz')]⟩
  · rintro ⟨h, h1, h2⟩ ⟨k, k1, k2⟩
    exact ⟨h.trans k, by simp [h1, k1], fun w hw => by simp [h2 w hw, k2 w hw]⟩

lemma move_out {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) (hVu : ¬ Bornology.IsBounded V) (R : ℝ)
    (S : Finset ℂ) (hS : ∀ w ∈ S, w ∈ V) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ x ∉ V, h x = x) ∧ ∀ w ∈ S, h w ∉ ball (0 : ℂ) R := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl ℂ, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨h, h1, h2⟩ := ih fun w hw => hS w (Finset.mem_insert_of_mem hw)
    have hmaps : ∀ x ∈ V, h x ∈ V := fun x hx => by
      by_contra hc
      have := h1 _ hc
      exact hc (by rwa [h.injective this])
    set T := S.image h
    have hU : IsOpen (V \ T) := hV.sdiff T.finite_toSet.isClosed
    have hUc : IsPreconnected (V \ T) := TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank (E:=ℂ) (by simp [Complex.rank_real_complex]) hV hVc T.finite_toSet.isClosed T.finite_toSet.isDiscrete
    have haU : h a ∈ V \ T := ⟨hmaps a (hS a (Finset.mem_insert_self _ _)), fun hc => by
      obtain ⟨w, hw, hwa⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
      exact ha (h.injective hwa ▸ hw)⟩
    obtain ⟨b, hbV, hb⟩ : ∃ b ∈ V \ T, b ∉ ball (0 : ℂ) R := by
      by_contra! hc
      refine hVu (((isBounded_ball (x := (0 : ℂ)) (r := R)).union T.finite_toSet.isBounded).subset fun x hx => ?_)
      by_cases hxT : x ∈ (T : Set ℂ)
      · exact Or.inr hxT
      · exact Or.inl (hc x ⟨hx, hxT⟩)
    obtain ⟨k, k1, k2⟩ := homogeneous hU hUc haU hbV
    refine ⟨h.trans k, fun x hx => ?_, fun w hw => ?_⟩
    · simp [h1 x hx, k2 x fun hx' => hx hx'.1]
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · simpa [k1] using hb
      · have := h2 w hw
        have h3 : h w ∉ V \ T := fun hc => hc.2 (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hw))
        simpa [k2 _ h3] using this

lemma compl_ball_preconnected {r:ℝ}(hr:0<r) : IsPreconnected (ball (0:ℂ) r)ᶜ := by
  rw [←interior_closedBall (0:ℂ) hr.ne',←closure_compl]
  exact (TauCeti.isPathConnected_compl_closedBall (by simp [Complex.rank_real_complex]) (0:ℂ) r).isConnected.isPreconnected.closure

theorem closed_lift {S : Finset ℂ} {p : ℂ → ℂ} (hp : Univ ((S : Set ℂ)ᶜ) p) {γ : C(unitInterval, ℂ)}
    (h01 : γ 0 = γ 1) (hS : ∀ t, γ t ∉ S)
    (hw : ∀ w ∈ S, ∃ θ : unitInterval → ℝ, Continuous θ ∧ (∀ t, γ t - w = ‖γ t - w‖ * exp (θ t * Complex.I)) ∧
      ∀ s t, γ s = γ t → θ s = θ t)
    {Γ : C(unitInterval, ℂ)} (hΓB : ∀t, ‖Γ t‖<1) (hΓ : ∀ t, p (Γ t) = γ t) : Γ 0 = Γ 1 := by
  set K : Set ℂ := range γ
  have hK : IsCompact K := isCompact_range γ.continuous
  have hSK : ∀ w ∈ S, w ∉ K := by rintro w hw ⟨t, rfl⟩; exact hS t hw
  -- all points of `S` lie in unbounded components
  have hunb : ∀ w ∈ S, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ w) := by
    intro w hwS
    obtain ⟨θ, h1, h2, h3⟩ := hw w hwS
    choose! τ hτ using fun x (hx : x ∈ K) => hx
    intro hb
    refine (TauCeti.hasContinuousLogOn_sub_iff_notMem_filledHull hK.isClosed hK.isBounded).1
      (TauCeti.hasContinuousLogOn_iff.2 ⟨fun x => (Real.log ‖x - w‖ : ℂ) + θ (τ x) * Complex.I, ?_, ?_⟩)
      (TauCeti.mem_filledHull_iff.2 hb)
    · have hθ : ContinuousOn (fun x => θ (τ x)) K := by
        rw [continuousOn_iff_isClosed]
        intro F hF
        refine ⟨γ '' (θ ⁻¹' F), ((hF.preimage h1).isCompact.image γ.continuous).isClosed, ?_⟩
        ext x; constructor
        · rintro ⟨hx, hxK⟩; exact ⟨⟨τ x, hx, hτ x hxK⟩, hxK⟩
        · rintro ⟨⟨t, ht, rfl⟩, hxK⟩
          refine ⟨?_, hxK⟩
          change θ (τ (γ t)) ∈ F
          rw [h3 _ t (hτ (γ t) hxK)]; exact ht
      have hlog : ContinuousOn (fun x : ℂ => Real.log ‖x - w‖) K := by
        refine ContinuousOn.log (by fun_prop) fun x hx => ?_
        rw [norm_ne_zero_iff, sub_ne_zero]; rintro rfl; exact hSK _ hwS hx
      exact (continuous_ofReal.comp_continuousOn hlog).add ((continuous_ofReal.comp_continuousOn hθ).mul continuousOn_const)
    · intro x hx
      have hx0 : 0 < ‖x - w‖ := by rw [norm_pos_iff, sub_ne_zero]; rintro rfl; exact hSK _ hwS hx
      have := h2 (τ x)
      rw [hτ x hx] at this
      rw [exp_add, ← ofReal_exp, Real.exp_log hx0, ← this]
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_ball_lt 0 0
  -- the unbounded component is unique
  have hRK : (R : ℂ) ∈ Kᶜ := fun h => by
    have := hR h; rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hR0.le] at this; exact lt_irrefl _ this
  set V := connectedComponentIn Kᶜ (R : ℂ)
  have hout : (ball (0 : ℂ) R)ᶜ ⊆ V := (compl_ball_preconnected hR0).subset_connectedComponentIn
    (by simp [abs_of_pos hR0]) (compl_subset_compl.2 hR)
  have hSV : ∀ w ∈ S, w ∈ V := by
    intro w hwS
    obtain ⟨x, hx, hxR⟩ : ∃ x ∈ connectedComponentIn Kᶜ w, x ∉ ball (0 : ℂ) R := by
      by_contra! hc; exact hunb w hwS (isBounded_ball.subset hc)
    have h1 : connectedComponentIn Kᶜ w = V :=
      (connectedComponentIn_eq hx).trans (connectedComponentIn_eq (hout hxR)).symm
    exact h1 ▸ mem_connectedComponentIn (hSK w hwS)
  have hVo : IsOpen V := hK.isClosed.isOpen_compl.connectedComponentIn
  have hVu : ¬ Bornology.IsBounded V := fun hb => by
    obtain ⟨r, hr0, hr⟩ := hb.subset_ball_lt R 0
    have h1 : (r : ℂ) ∈ V := hout (by simp [abs_of_pos (hR0.trans hr0), hr0.le])
    have := hr h1
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (hR0.trans hr0).le] at this; exact lt_irrefl _ this
  obtain ⟨h, h1, h2⟩ := move_out hVo isPreconnected_connectedComponentIn hVu R S hSV
  have hfix : ∀ x ∈ K, h.symm x = x := fun x hx => by
    rw [h.symm_apply_eq, h1 x fun hxV => connectedComponentIn_subset _ _ hxV hx]
  -- a retraction to a smaller disk
  obtain ⟨r, hr0, hrR, hr⟩ : ∃ r, 0 < r ∧ r < R ∧ K ⊆ closedBall (0 : ℂ) r := by
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn (range_nonempty _) continuous_norm.continuousOn
    have hxR : ‖x‖ < R := by simpa using hR hx
    refine ⟨(‖x‖ + R) / 2, by positivity, by linarith, fun y hy => ?_⟩
    have : ‖y‖ ≤ ‖x‖ := hmax hy
    rw [mem_closedBall_zero_iff]; linarith
  set ρ : ℂ → ℂ := fun x => (r / max r ‖x‖ : ℝ) * x with hρ
  have hρc : Continuous ρ := by
    refine (continuous_ofReal.comp ?_).mul continuous_id
    exact continuous_const.div (continuous_const.max continuous_norm) fun x => (lt_max_of_lt_left hr0).ne'
  have hρR : ∀ x, ‖ρ x‖ < R := fun x => by
    have h3 : 0 < max r ‖x‖ := lt_max_of_lt_left hr0
    refine lt_of_le_of_lt ?_ hrR
    rw [hρ, norm_mul, norm_real, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ h3]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr0.le
  have hρK : ∀ x ∈ K, ρ x = x := fun x hx => by
    have := hr hx
    rw [mem_closedBall_zero_iff] at this
    rw [hρ]; simp only; rw [max_eq_left this, div_self hr0.ne']; simp
  have hmem : ∀ x, h.symm (ρ x) ∈ ((S : Set ℂ)ᶜ) := fun x hx => by
    refine h2 _ hx ?_
    rw [h.apply_symm_apply, mem_ball_zero_iff]; exact hρR x
  let G:ℂ→ℂ:=fun x=>h.symm (ρ x)
  have hG:Continuous G:=h.symm.continuous.comp hρc
  have hG0:p (Γ 0)=G (γ 0):=by
    dsimp [G]
    rw [hρK _ (mem_range_self 0),hfix _ (mem_range_self 0),hΓ]
  obtain ⟨F,hF,hFB,hFe,hF0⟩:=lift_continuous_convex hp S.finite_toSet.isClosed.isOpen_compl
    (Ω:=univ) convex_univ hG.continuousOn (fun x _=>hmem x) (mem_univ (γ 0)) (hΓB 0) hG0
  have hEq:=lift_eq (S:=univ) (q:=p) (f:=fun t:unitInterval=>Γ t) (g:=fun t=>F (γ t))
    isPreconnected_univ Γ.continuous.continuousOn
    (((continuousOn_univ.1 hF).comp γ.continuous).continuousOn)
    (fun t _=>by obtain ⟨V,hVo,hVt,_,hVi⟩:=hp.local_inj (mem_ball_zero_iff.2 (hΓB t));exact ⟨V,hVo,hVt,hVi⟩)
    (fun t _=>by rw [hΓ,hFe _ (mem_univ _)];dsimp [G];rw [hρK _ (mem_range_self t),hfix _ (mem_range_self t)])
    (mem_univ (0:unitInterval)) hF0.symm
  rw [hEq _ (mem_univ _),hEq _ (mem_univ _),h01]

end GeneralMultibrot.UnboundedShorten
