/-
Private GeneralMultibrot research development.
The exact periodic shift of the normalized inverse cusp return follows
from the actual coherent power-rescaled lifted arm, by analytic
continuation; the associated bounded quotient descends holomorphically.
-/
module
public import GeneralMultibrot.UnboundedActualArmCusp
public import GeneralMultibrot.ElementarySchottkyConsequences

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualCuspPeriod
open UnboundedActualArmCusp
open Function.Periodic (qParam)
set_option maxHeartbeats 1500000

abbrev U : Set ℂ := {z : ℂ | 0<z.im}
lemma U_open : IsOpen U := isOpen_lt continuous_const continuous_im
lemma U_conn : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
lemma I_mem : Complex.I∈U := by simp [U]
lemma shift_mem {z : ℂ} (hz : z∈U) (r : ℝ) : z+(r:ℂ)∈U := by simpa [U] using hz
lemma scale_mem {z : ℂ} (hz : z∈U) {r : ℝ} (hr : 0<r) : (r:ℂ)*z∈U := by
  change 0<((r:ℂ)*z).im
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact mul_pos hr hz
lemma imag_mem {s : ℝ} (hs : 0<s) : Complex.I*s∈U := by simpa [U] using hs

def φ (τ : ℂ→ℂ) (z : ℂ) : ℂ := z+τ (qParam 1 z)
lemma φ_diff {τ : ℂ→ℂ} (hτ : DifferentiableOn ℂ τ (ball 0 1)) :
    DifferentiableOn ℂ (φ τ) U := by
  apply differentiableOn_id.add
  exact hτ.comp (by fun_prop : DifferentiableOn ℂ (qParam 1) U)
    (fun z hz=>mem_ball_zero_iff.2 (Function.Periodic.norm_qParam_lt_one one_pos hz))
lemma φ_mem {τ : ℂ→ℂ} (hτ : ∀ t∈ball (0:ℂ) 1,0≤(τ t).im) :
    MapsTo (φ τ) U U := by
  intro z hz
  change 0<(φ τ z).im
  rw [φ,Complex.add_im]
  exact add_pos_of_pos_of_nonneg hz (hτ _ (mem_ball_zero_iff.2 (Function.Periodic.norm_qParam_lt_one one_pos hz)))
lemma φ_shift (τ : ℂ→ℂ) (z : ℂ) : φ τ (z+1)=φ τ z+1 := by
  have h : qParam 1 (z+1)=qParam 1 z := by
    unfold qParam
    push_cast
    rw [div_one,div_one,mul_add,mul_one,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  unfold φ
  rw [h]
  ring
lemma φ_imag (τ : ℂ→ℂ) (s : ℝ) : φ τ (Complex.I*s)=Complex.I*s+τ (tReal s) := by
  unfold φ qParam
  push_cast
  rw [div_one,exp_imaginary_time]

/-- Equality of holomorphic functions on positive imaginary axis
implies their equality throughout the upper half-plane. -/
lemma eqOn_imaginary_axis {F G : ℂ→ℂ} (hF : DifferentiableOn ℂ F U)
    (hG : DifferentiableOn ℂ G U) (h : ∀ s : ℝ,0<s→F (Complex.I*s)=G (Complex.I*s)) :
    EqOn F G U := by
  apply (hF.analyticOnNhd U_open).eqOn_of_preconnected_of_frequently_eq
    (hG.analyticOnNhd U_open) U_conn I_mem
  by_contra hnot
  have hbad := eventually_nhdsWithin_iff.1 (Filter.not_frequently.1 hnot)
  obtain ⟨ε,hε,Hε⟩ := Metric.eventually_nhds_iff_ball.1 hbad
  let s : ℝ := 1+ε/2
  have hs : 0<s := by unfold s;positivity
  have hs' : s≠1 := by unfold s;intro he;linarith
  have hz : Complex.I*(s:ℂ)∈ball Complex.I ε := by
    rw [mem_ball_iff_norm,←mul_sub_one,norm_mul,norm_I,one_mul]
    change ‖((s:ℂ)-1)‖<ε
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    unfold s
    rw [show 1+ε/2-1=ε/2 by ring,abs_of_pos (half_pos hε)]
    linarith
  exact Hε _ hz (by
    intro hh
    apply hs'
    have he := congrArg Complex.im hh
    simpa using he) (h s hs)

theorem actual_arm_period {e : ℕ} (he : 0<e) {Φ τ₀ τ₁ : ℂ→ℂ}
    (hΦ : DifferentiableOn ℂ Φ U) (hΦm : MapsTo Φ U U)
    (hτ₀ : DifferentiableOn ℂ τ₀ (ball 0 1)) (hτ₁ : DifferentiableOn ℂ τ₁ (ball 0 1))
    (hτ₀im : ∀ t∈ball (0:ℂ) 1,0≤(τ₀ t).im)
    (hτ₁im : ∀ t∈ball (0:ℂ) 1,0≤(τ₁ t).im)
    (hArm : ∀ s : ℝ,0<s→Φ (Complex.I*(e*s:ℝ)+τ₀ (tReal (e*s)))=Complex.I*s+τ₁ (tReal s)) :
    (∀ z∈U,Φ (φ τ₀ ((e:ℂ)*z))=φ τ₁ z) ∧
      (∀ z∈U,Φ (z+(e:ℂ))=Φ z+1) := by
  have heR : 0<(e:ℝ) := Nat.cast_pos.mpr he
  have hd₀ := φ_diff hτ₀
  have hd₁ := φ_diff hτ₁
  have hm₀ := φ_mem hτ₀im
  have hm₁ := φ_mem hτ₁im
  have hscale : MapsTo (fun z : ℂ=>(e:ℂ)*z) U U := fun z hz=>scale_mem hz heR
  have hD : DifferentiableOn ℂ (fun z : ℂ=>φ τ₀ ((e:ℂ)*z)) U :=
    hd₀.comp (by fun_prop) hscale
  have hM : MapsTo (fun z : ℂ=>φ τ₀ ((e:ℂ)*z)) U U := hm₀.comp hscale
  have hEq : EqOn (fun z : ℂ=>Φ (φ τ₀ ((e:ℂ)*z))) (φ τ₁) U := by
    apply eqOn_imaginary_axis (hΦ.comp hD hM) hd₁
    intro s hs
    change Φ (φ τ₀ ((e:ℂ)*(Complex.I*s)))=φ τ₁ (Complex.I*s)
    rw [show (e:ℂ)*(Complex.I*s)=Complex.I*(e*s:ℝ) by push_cast;ring,φ_imag,φ_imag]
    exact hArm s hs
  refine ⟨hEq,?_⟩
  have hEq' : ∀ z∈U,Φ (φ τ₀ ((e:ℂ)*z)+(e:ℂ))=Φ (φ τ₀ ((e:ℂ)*z))+1 := by
    intro z hz
    have h1 := hEq hz
    have hz' : (z+1)∈U := by simpa using shift_mem hz 1
    have heShift : ∀ (n : ℕ) w,φ τ₀ (w+n)=φ τ₀ w+n := by
      intro n
      induction n with
      | zero => intro w;simp
      | succ n ih => intro w;rw [Nat.cast_succ,←add_assoc,φ_shift,ih,add_assoc]
    have h2 := hEq hz'
    change Φ (φ τ₀ ((e:ℂ)*(z+1)))=φ τ₁ (z+1) at h2
    rw [mul_add,mul_one,heShift,φ_shift,←h1] at h2
    exact h2
  have hOpen : IsOpen ((fun z : ℂ=>φ τ₀ ((e:ℂ)*z)) '' U) := by
    rcases (hD.analyticOnNhd U_open).is_constant_or_isOpen U_conn with ⟨w,hw⟩ | h
    · exfalso
      have h1 := hw Complex.I I_mem
      have h2 := hw (Complex.I+1) (by simpa using shift_mem I_mem 1)
      have heShift : ∀ (n : ℕ) w,φ τ₀ (w+n)=φ τ₀ w+n := by
        intro n
        induction n with
        | zero => intro w;simp
        | succ n ih => intro w;rw [Nat.cast_succ,←add_assoc,φ_shift,ih,add_assoc]
      rw [mul_add,mul_one,heShift,h1] at h2
      have he0 : (e:ℂ)≠0 := Nat.cast_ne_zero.mpr he.ne'
      apply he0
      linear_combination h2
    · exact h U subset_rfl U_open
  have hImg : ((fun z : ℂ=>φ τ₀ ((e:ℂ)*z)) '' U)⊆U := by
    rintro _ ⟨z,hz,rfl⟩
    exact hM hz
  let L := fun z : ℂ=>Φ (z+(e:ℂ))
  let R := fun z : ℂ=>Φ z+1
  have hLd : DifferentiableOn ℂ L U :=
    hΦ.comp (by fun_prop) (fun z hz=>by simpa using shift_mem hz e)
  have hRd : DifferentiableOn ℂ R U := hΦ.add_const _
  have hbase : φ τ₀ ((e:ℂ)*Complex.I)∈((fun z : ℂ=>φ τ₀ ((e:ℂ)*z)) '' U) :=
    mem_image_of_mem _ I_mem
  have hh : L=ᶠ[𝓝 (φ τ₀ ((e:ℂ)*Complex.I))] R := by
    filter_upwards [hOpen.mem_nhds hbase] with z hz
    obtain ⟨u,hu,rfl⟩ := hz
    exact hEq' u hu
  exact (hLd.analyticOnNhd U_open).eqOn_of_preconnected_of_eventuallyEq
    (hRd.analyticOnNhd U_open) U_conn (hImg hbase) hh

/-- Bounded periodic holomorphic function on U descends to the genuine
holomorphic disk quotient, with an actual removable singularity. -/
theorem bounded_periodic_descend {e : ℝ} (he : 0<e) {G : ℂ→ℂ}
    (hG : DifferentiableOn ℂ G U) (hper : ∀ z∈U,G (z+(e:ℂ))=G z)
    (hB : ∀ z∈U,‖G z‖≤1) :
    ∃ g : ℂ→ℂ,DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ z∈U,g (qParam e z)=G z) ∧
      ∀ t∈ball (0:ℂ) 1,t≠0→‖g t‖≤1 := by
  let F : ℂ→ℂ := fun z=>if z∈U then G z else 0
  have hF : Function.Periodic F e := by
    intro z
    have h : z+(e:ℂ)∈U ↔ z∈U := by simp [U]
    simp only [F,h]
    split_ifs with hz
    · exact hper z hz
    · rfl
  have hFd : ∀ z∈U,DifferentiableAt ℂ F z := by
    intro z hz
    refine (hG.differentiableAt (U_open.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [U_open.mem_nhds hz] with w hw
    simp [F,if_pos hw]
  have hE : ∀ᶠ z : ℂ in comap im atTop,z∈U := tendsto_comap.eventually_gt_atTop 0
  have hFe : ∀ᶠ z : ℂ in comap im atTop,DifferentiableAt ℂ F z := hE.mono hFd
  have hFb : BoundedAtFilter (comap im atTop) F := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [hE] with z hz
    simpa [F,if_pos hz] using hB z hz
  let g := Function.Periodic.cuspFunction e F
  have hgEq : ∀ z∈U,g (qParam e z)=G z := by
    intro z hz
    change Function.Periodic.cuspFunction e F (qParam e z)=G z
    rw [Function.Periodic.eq_cuspFunction he.ne' hF]
    change (if z∈U then G z else 0)=G z; exact if_pos hz
  have h0 := Function.Periodic.differentiableAt_cuspFunction_zero he hF hFe hFb
  have hInv : ∀ t∈ball (0:ℂ) 1,t≠0→Function.Periodic.invQParam e t∈U := by
    intro t ht ht0
    change 0<(Function.Periodic.invQParam e t).im
    rw [Function.Periodic.im_invQParam]
    have hh := Real.log_neg (norm_pos_iff.2 ht0) (mem_ball_zero_iff.1 ht)
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_neg_of_pos he) (by positivity)) hh
  refine ⟨g,?_,hgEq,?_⟩
  · intro t ht
    rcases eq_or_ne t 0 with rfl|ht0
    · exact h0.differentiableWithinAt
    · have hd := Function.Periodic.differentiableAt_cuspFunction he.ne' hF (hFd _ (hInv t ht ht0))
      rw [Function.Periodic.qParam_right_inv he.ne' ht0] at hd
      exact hd.differentiableWithinAt
  · intro t ht ht0
    have hh := hB _ (hInv t ht ht0)
    rw [←hgEq _ (hInv t ht ht0),Function.Periodic.qParam_right_inv he.ne' ht0] at hh
    exact hh

end GeneralMultibrot.UnboundedActualCuspPeriod
