/-
Private general-degree Multibrot. Every true periodic annular strip cover
factors through the ordinary round annulus by a genuine holomorphic local
immersion, even if the full strip cover has additional deck transforms.
This permits the flat peripheral metric in flower-trivial families.
-/
module
public import GeneralMultibrot.CanonicalActualAnnularChart
public import GeneralMultibrot.SmoothPhysicalOverflow

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.AnnularCollarCover (annularExp roundAnnulus annularExp_image annularExp_maps annularExp_eq_imp_deck annularExp_deriv_ne annularExp_deriv annularExp_period)
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.AnnularMarking (strip_add_int_deck)
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.BoundedLocalBranches (strip_open)

lemma peripheral_period_int {h : ℝ} {P : ℂ→ℂ} {z : ℂ} (hz : z∈verticalStrip h)
    (hp : ∀ z∈verticalStrip h,P (z+I)=P z) (n : ℤ) : P (z+(n:ℂ)*I)=P z := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have e := hp _ (strip_add_int_deck hz n)
    push_cast at e ih ⊢
    rw [ih] at e
    rw [show z+((n:ℂ)+1)*I=z+(n:ℂ)*I+I by ring,e]
  | pred n ih =>
    have e := hp _ (strip_add_int_deck hz (-(n:ℤ)-1))
    push_cast at e ih ⊢
    rw [show z+(-(n:ℂ)-1)*I+I=z+ -(n:ℂ)*I by ring,ih] at e
    exact e.symm

lemma round_annulus_open (h : ℝ) : IsOpen (roundAnnulus h) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- Actual peripheral quotient: complete integer period suffices to
descend, even when the annular strip is a universal cover of a multiply
holed flower and the descended annulus is merely immersed. -/
theorem peripheral_descended_immersion {h : ℝ} {Y : Set ℂ} {P : ℂ→ℂ}
    (A : AnnularStripCover h Y P) :
    ∃ Q : ℂ→ℂ,DifferentiableOn ℂ Q (roundAnnulus h) ∧
      MapsTo Q (roundAnnulus h) Y ∧ (∀ w∈roundAnnulus h,deriv Q w≠0) ∧
      ∀ z∈verticalStrip h,Q (annularExp z)=P z := by
  classical
  have hs : ∀ w∈roundAnnulus h,∃ z∈verticalStrip h,annularExp z=w := fun w hw=>by
    rwa [← annularExp_image] at hw
  let Q : ℂ→ℂ := fun w=>if hw : w∈roundAnnulus h then P (Classical.choose (hs w hw)) else 0
  have hQm : MapsTo Q (roundAnnulus h) Y := fun w hw=>by
    dsimp [Q]; rw [dif_pos hw]; exact A.maps (Classical.choose_spec (hs w hw)).1
  have hQP : ∀ z∈verticalStrip h,Q (annularExp z)=P z := by
    intro z hz
    have hw := annularExp_maps hz
    dsimp [Q]; rw [dif_pos hw]
    obtain ⟨n,hn⟩ := annularExp_eq_imp_deck (Classical.choose_spec (hs (annularExp z) hw)).2.symm
    have he := (Classical.choose_spec (hs (annularExp z) hw)).1
    rw [hn]
    exact peripheral_period_int hz A.period n
  have core : ∀ w∈roundAnnulus h,DifferentiableAt ℂ Q w ∧ deriv Q w≠0 := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := hs w hw
    set w₀ := annularExp z with hw₀
    have hw0 : w₀≠0 := exp_ne_zero _
    -- Use the real normalization 2π, making the logarithmic inverse explicit.
    let F : ℂ→ℂ := fun w=>z+log (w/w₀)/(2*π)
    have hF0 : F w₀=z := by dsimp [F]; rw [div_self hw0,log_one,zero_div,add_zero]
    have hsli : w₀/w₀∈slitPlane := by rw [div_self hw0]; exact one_mem_slitPlane
    have Fd : DifferentiableAt ℂ F w₀ := by
      have fd : DifferentiableAt ℂ (fun w : ℂ=>w/w₀) w₀ := by fun_prop
      exact ((fd.clog hsli).div_const _).const_add _
    have hFne : ∀ᶠ w in 𝓝 w₀,w≠0 := isClosed_singleton.isOpen_compl.mem_nhds hw0
    have hzF : ∀ᶠ w in 𝓝 w₀,F w∈verticalStrip h := by
      exact Fd.continuousAt.eventually_mem (hF0 ▸ (strip_open h).mem_nhds hz)
    have hfInv : ∀ᶠ w in 𝓝 w₀,annularExp (F w)=w := by
      filter_upwards [hFne] with w hw
      have hd : (2*π:ℂ)≠0 := by exact_mod_cast Real.two_pi_pos.ne'
      change exp ((2*π)*(z+log (w/w₀)/(2*π)))=w
      rw [mul_add,mul_div_cancel₀ _ hd,exp_add,exp_log (div_ne_zero hw hw0)]
      change w₀*(w/w₀)=w
      field_simp
    have hQ : Q=ᶠ[𝓝 w₀] P ∘ F := by
      filter_upwards [hfInv,hzF] with w hw hz'
      calc
        Q w=Q (annularExp (F w)) := congrArg Q hw.symm
        _=P (F w) := hQP _ hz'
    have hP : DifferentiableAt ℂ P (F w₀) := by rw [hF0]; exact A.holo.differentiableAt ((strip_open h).mem_nhds hz)
    have hD : DifferentiableAt ℂ Q w₀ := (hP.comp w₀ Fd).congr_of_eventuallyEq hQ
    have hFun : deriv F w₀≠0 := by
      have he : annularExp ∘ F=ᶠ[𝓝 w₀] id := hfInv
      have e := he.deriv_eq
      rw [deriv_id,((annularExp_deriv _).comp w₀ Fd.hasDerivAt).deriv] at e
      intro h0; rw [h0,mul_zero] at e; exact zero_ne_one e
    have hDne : deriv Q w₀≠0 := by
      rw [hQ.deriv_eq,(hP.hasDerivAt.comp w₀ Fd.hasDerivAt).deriv,hF0]
      exact mul_ne_zero (A.deriv_ne _ hz) hFun
    exact ⟨hD,hDne⟩
  exact ⟨Q,fun z hz=>(core z hz).1.differentiableWithinAt,hQm,fun z hz=>(core z hz).2,hQP⟩

end GeneralMultibrot.CanonicalIdeal
