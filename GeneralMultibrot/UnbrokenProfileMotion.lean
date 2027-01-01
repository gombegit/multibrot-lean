/-
Joint finite-pullback continuity of escaping periodic profiles in parameter
and actual dynamic coordinate, on precritical-free convex domains.
-/
module

public import GeneralMultibrot.UnbrokenPeriodicLanding

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.PowerCovering
open GeneralMultibrot.ParameterRayClassification GeneralMultibrot.PrecriticalFreeProfiles
open GeneralMultibrot.PeriodicParameterExclusion

namespace GeneralMultibrot.UnbrokenPeriodicProfile

set_option maxHeartbeats 1000000

section
variable {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ→ℂ} (C : GlobalChart d φ χ)
include hd C

/-- Joint continuity of a high profile wherever its genuine critical-height
condition holds; no fixed escaping parameter is assumed. -/
theorem continuousOn_profile_high_joint {u : ℂ} (hu : ‖u‖=1) (n : ℕ)
    {A D : Set ℂ} (hTop : ∀ c∈A,D⊆profileHigh d c n) :
    ContinuousOn (fun v : ℂ × ℂ=>profile d χ v.1 u n v.2) (A ×ˢ D) := by
  have hH : Continuous (profileHeight d · n) := by
    unfold profileHeight
    exact continuous_const.mul (continuous_parameterPotential d hd)
  have hInput : Continuous (fun v : ℂ × ℂ=>(v.1,profileCoordinate d v.1 u n v.2)) := by
    unfold profileCoordinate
    fun_prop
  exact C.chi_cont.comp hInput.continuousOn
    (fun v hv=>profile_target_high hu n (hTop v.1 hv.1 hv.2))

/-- Uniform actual finite holomorphic pullback across any escaping parameter set
with uniform avoidance on the chosen convex complex coordinate domain. Joint
continuity is obtained by the true d-power covering along a straight segment,
not by selecting unrelated branch roots at different parameters. -/
theorem exists_joint_extended_profile {A D : Set ℂ} (hA : A⊆(multibrotSet d)ᶜ)
    (hDo : IsOpen D) (hDc : Convex ℝ D) (hD1 : (1:ℂ)∈D)
    {u : ℂ} (hu : ‖u‖=1) (n k : ℕ)
    (hTop : ∀ c∈A,D⊆profileHigh d c (n+k))
    (hAvoid : ∀ c∈A,∀ i : ℕ,n < i → i ≤ n+k → ∀ w∈D,profileCoordinate d c u i w≠φ (c,c)) :
    ∃ F : ℂ × ℂ→ℂ,ContinuousOn F (A ×ˢ D) ∧
      (∀ c∈A,DifferentiableOn ℂ (fun w=>F (c,w)) D) ∧
      (∀ c∈A,∀ w∈D,greenPotential d c (F (c,w))=profileHeight d c n*w.re) ∧
      (∀ c∈A,EqOn (fun w=>F (c,w)) (profile d χ c u n) (D∩profileHigh d c n)) ∧
      ∀ c∈A,∀ w∈D,(criticalIter d c)^[k] (F (c,w))=profile d χ c u (n+k) w := by
  induction k generalizing n with
  | zero =>
    have hTop' : ∀ c∈A,D⊆profileHigh d c n := by simpa only [add_zero] using hTop
    refine ⟨fun v=>profile d χ v.1 u n v.2,continuousOn_profile_high_joint hd C hu n hTop',
      ?_,?_,?_,?_⟩
    · exact fun c hc=>(profile_holo_high hd C hu n).mono (hTop' c hc)
    · exact fun c hc w hw=>profile_green_high C hu n (hTop' c hc hw)
    · exact fun _ _ _ _=>rfl
    · simp
  | succ k ih =>
    obtain ⟨G,hGc,hGh,hGgreen,hGeq,hGiter⟩ := ih (n+1)
      (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hTop)
      (fun c hc i hi hi' w hw=>hAvoid c hc i (by omega) (by omega) w hw)
    have hG0 : ∀ c∈A,∀ w∈D,G (c,w)-c≠0 := by
      intro c hc w hw he
      have he' := sub_eq_zero.mp he
      have hg := hGgreen c hc w hw
      rw [he',show greenPotential d c c=(d:ℝ)*greenPotential d c 0 from by
        simpa [criticalIter,zero_pow (show d≠0 by omega)] using greenPotential_step d hd c 0] at hg
      have hwHigh : w∈profileHigh d c (n+1) := by
        change greenPotential d c 0<profileHeight d c (n+1)*w.re
        rw [← hg]
        have h := greenPotential_pos_of_not_mem hd (hA hc)
        have hdR : (2:ℝ)≤d := by exact_mod_cast hd
        nlinarith
      have hEq := hGeq c hc ⟨hw,hwHigh⟩
      change G (c,w)=profile d χ c u (n+1) w at hEq
      have hphi := C.phi_chi _ (profile_target_high hu (n+1) hwHigh)
      change φ (c,profile d χ c u (n+1) w)=profileCoordinate d c u (n+1) w at hphi
      rw [← hEq,he'] at hphi
      exact hAvoid c hc (n+1) (by omega) (by omega) w hw hphi.symm
    have hHigh1 (c : ℂ) (hc : c∈A) : (1:ℂ)∈profileHigh d c n := by
      change greenPotential d c 0<profileHeight d c n*(1:ℂ).re
      have h := greenPotential_pos_of_not_mem hd (hA hc)
      have hp : 1<(d:ℝ)^(n+1) := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) (by omega)
      unfold profileHeight
      rw [Complex.one_re,mul_one]
      exact lt_mul_of_one_lt_left h hp
    have hAnchor (c : ℂ) (hc : c∈A) : (profile d χ c u n 1)^d=G (c,1)-c := by
      have hg := hGeq c hc ⟨hD1,profileHigh_mono_succ hd n (hHigh1 c hc)⟩
      change G (c,1)=profile d χ c u (n+1) 1 at hg
      rw [hg,← profile_step_high hd C hu n (hHigh1 c hc)]
      simp [criticalIter]
    let J : ℝ × (ℂ × ℂ)→ℂ × ℂ := fun v=>(v.2.1,(1-v.1)•(1:ℂ)+v.1•v.2.2)
    have hJc : Continuous J := by unfold J;fun_prop
    have hJmaps : MapsTo J (Icc 0 1 ×ˢ (A ×ˢ D)) (A ×ˢ D) := by
      intro v hv
      refine ⟨hv.2.1,?_⟩
      exact hDc hD1 hv.2.2 (sub_nonneg.mpr hv.1.2) hv.1.1 (by ring)
    let K : ℝ × (ℂ × ℂ)→ℂ := fun v=>G (J v)-v.2.1
    have hKc : ContinuousOn K (Icc 0 1 ×ˢ (A ×ˢ D)) :=
      (hGc.comp hJc.continuousOn hJmaps).sub (continuous_fst.comp continuous_snd).continuousOn
    have hK0 : ∀ v∈Icc (0:ℝ) 1 ×ˢ (A ×ˢ D),K v≠0 :=
      fun v hv=>hG0 v.2.1 hv.2.1 (J v).2 (hJmaps hv).2
    let r0 : ℂ × ℂ→ℂ := fun v=>profile d χ v.1 u n 1
    have hr0c : ContinuousOn r0 (A ×ˢ D) := by
      have he := continuousOn_profile_high_joint hd C hu n (A:=A) (D:=({1}:Set ℂ))
        (fun c hc w hw=>by rw [mem_singleton_iff.1 hw];exact hHigh1 c hc)
      exact he.comp (continuous_fst.prodMk continuous_const).continuousOn (fun v hv=>⟨hv.1,rfl⟩)
    have hr0 : ∀ v∈A ×ˢ D,r0 v^d=K (0,v) := by
      intro v hv
      simpa [r0,K,J] using hAnchor v.1 hv.1
    obtain ⟨r,hr,hrpow,hrinit⟩ := lift_npow (by omega : 0<d) hKc hK0 hr0c hr0
    let R : ℂ × ℂ→ℂ := fun v=>r (1,v)
    have hRc : ContinuousOn R (A ×ˢ D) :=
      hr.comp (continuous_const.prodMk continuous_id).continuousOn (fun v hv=>⟨by norm_num,hv⟩)
    have hRpow (c : ℂ) (hc : c∈A) (w : ℂ) (hw : w∈D) : R (c,w)^d=G (c,w)-c := by
      have he := hrpow (1,(c,w)) ⟨by norm_num,⟨hc,hw⟩⟩
      simpa [R,K,J] using he
    have hRanchor (c : ℂ) (hc : c∈A) : R (c,1)=profile d χ c u n 1 := by
      have hconst : ∀ t∈Icc (0:ℝ) 1,r (t,(c,1))^d=(r0 (c,1))^d := by
        intro t ht
        rw [hrpow _ ⟨ht,⟨hc,hD1⟩⟩,hr0 _ ⟨hc,hD1⟩]
        dsimp [K,J]
        have he : (((1-t:ℝ):ℂ)*1+(t:ℂ)*1)=1 := by push_cast;ring
        rw [he];simp
      have hconst0 : r0 (c,1)≠0 := by
        intro he
        have h := hr0 (c,1) ⟨hc,hD1⟩
        rw [he,zero_pow (by omega)] at h
        exact hK0 (0,(c,1)) ⟨by norm_num,⟨hc,hD1⟩⟩ h.symm
      have hRcont : ContinuousOn (fun t : ℝ=>r (t,(c,1))) (Icc 0 1) :=
        hr.comp (continuous_id.prodMk continuous_const).continuousOn (fun t ht=>⟨ht,⟨hc,hD1⟩⟩)
      have he := eq_of_npow_eq (by omega : 0<d) isPreconnected_Icc hRcont continuousOn_const hconst
        (fun _ _=>hconst0) (y:=0) (by norm_num) (hrinit (c,1) ⟨hc,hD1⟩) (x:=1) (by norm_num)
      exact he
    have hRh (c : ℂ) (hc : c∈A) : DifferentiableOn ℂ (fun w=>R (c,w)) D := by
      intro w hw
      have hRcont := hRc.comp (continuous_const.prodMk continuous_id).continuousOn (fun w hw=>⟨hc,hw⟩)
      have hRne : R (c,w)≠0 := by
        intro he
        have h := hRpow c hc w hw
        rw [he,zero_pow (by omega)] at h
        exact hG0 c hc w hw h.symm
      have hDer := hasDerivAt_pow d (R (c,w))
      have hne : (d:ℂ)*R (c,w)^(d-1)≠0 := mul_ne_zero (by exact_mod_cast (show d≠0 by omega)) (pow_ne_zero _ hRne)
      have hpow : ∀ᶠ v in 𝓝 w,(R (c,v))^d=G (c,v)-c := by
        filter_upwards [hDo.mem_nhds hw] with v hv
        exact hRpow c hc v hv
      exact (HasDerivAt.of_comp_left (hRcont.continuousAt (hDo.mem_nhds hw)) hDer
        (((hGh c hc).sub_const c).differentiableAt (hDo.mem_nhds hw)).hasDerivAt hne hpow).differentiableAt.differentiableWithinAt
    have hRmap (c : ℂ) (hc : c∈A) (w : ℂ) (hw : w∈D) : criticalIter d c (R (c,w))=G (c,w) := by
      rw [criticalIter,hRpow c hc w hw,sub_add_cancel]
    refine ⟨R,hRc,hRh,?_,?_,?_⟩
    · intro c hc w hw
      have he := greenPotential_step d hd c (R (c,w))
      rw [hRmap c hc w hw,hGgreen c hc w hw] at he
      have hs : profileHeight d c (n+1)=(d:ℝ)*profileHeight d c n := by unfold profileHeight;rw [pow_succ'];ring
      rw [hs,mul_assoc] at he
      exact (mul_left_cancel₀ (by exact_mod_cast (show d≠0 by omega)) he).symm
    · intro c hc
      have hComp : IsPreconnected (D∩profileHigh d c n) :=
        (hDc.inter (profileHigh_convex d c n)).isPreconnected
      have hg0 : ∀ w∈D∩profileHigh d c n,profile d χ c u n w≠0 := by
        intro w hw he
        have hg := profile_green_high C hu n hw.2
        rw [he] at hg
        exact not_lt_of_ge hg.ge hw.2
      have hpow : ∀ w∈D∩profileHigh d c n,R (c,w)^d=(profile d χ c u n w)^d := by
        intro w hw
        have hg := hGeq c hc ⟨hw.1,profileHigh_mono_succ hd n hw.2⟩
        change G (c,w)=profile d χ c u (n+1) w at hg
        rw [hRpow c hc w hw.1,hg,← profile_step_high hd C hu n hw.2]
        simp [criticalIter]
      exact eq_of_npow_eq (by omega : 0<d) hComp ((hRh c hc).continuousOn.mono inter_subset_left)
        ((profile_holo_high hd C hu n).continuousOn.mono inter_subset_right) hpow hg0
        ⟨hD1,hHigh1 c hc⟩ (hRanchor c hc)
    · intro c hc w hw
      rw [Function.iterate_succ_apply,hRmap c hc w hw]
      simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hGiter c hc w hw

end
end GeneralMultibrot.UnbrokenPeriodicProfile
