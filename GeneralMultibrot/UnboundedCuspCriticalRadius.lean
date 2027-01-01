/-
Private GeneralMultibrot research development.
Generalization of the critical-point cusp radius identity from Kurik
MLC/LemmaA2.lean, pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0. License retained in ported/LICENSE-Kurik-Apache-2.0.
The p-chart is an actual d-fold critical covering, not a quadratic
substitution: use the analytic quotient by t^d and a d-th logarithmic
root of the nonvanishing chart slope.
-/
module
public import GeneralMultibrot.UnboundedCuspTransport
public import GeneralMultibrot.UnboundedPuncturedArea

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedCuspTheory
open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
variable [Deg : CuspDegree]
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

theorem rad_critical {c : ℂ} {F : Set ℂ} (hc : c∈F)
    {p q : ℂ→ℂ} (h : CuspChart (pre c F) 0 p) (h' : CuspChart F c q) :
    rad (pre c F) 0 ^ Deg.d = rad F c := by
  have hd : 0<Deg.d := by have := Deg.hd;omega
  have hdC : (Deg.d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hcp : (0:ℂ)∈pre c F := by simpa [pre,zero_pow hd.ne'] using hc
  rw [h.rad_eq hcp,h'.rad_eq hc]
  let u := dslope q 0
  let v := dslope p 0
  have hu : DifferentiableOn ℂ u (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 h'.diff
  have hv : DifferentiableOn ℂ v (ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 h.diff
  have hqu : ∀ x,q x=c+x*u x := fun x=>by
    have hh := sub_smul_dslope q 0 x
    rw [h'.zero,sub_zero,smul_eq_mul] at hh
    rw [hh];ring
  have hpv : ∀ x,p x=x*v x := fun x=>by
    have hh := sub_smul_dslope p 0 x
    rw [h.zero,sub_zero,sub_zero,smul_eq_mul] at hh
    exact hh.symm
  have hu0 : u 0=deriv q 0 := dslope_same _ _
  have hv0 : v 0=deriv p 0 := dslope_same _ _
  have hune : ∀ x∈ball (0:ℂ) 1,u x≠0 := fun x hx e=>by
    by_cases hx0 : x=0
    · rw [hx0,hu0] at e;exact h'.deriv_ne e
    · exact h'.maps x hx hx0 (by rw [hqu,e,mul_zero,add_zero];exact hc)
  refine le_antisymm ?_ ?_
  · obtain ⟨F₀,h1,h2,h3,h4,h5,_,_,_⟩ :=
      h'.compare hc (f:=fun t=>p t^Deg.d+c) ((h.diff.pow Deg.d).add_const _)
        (by simp [h.zero,zero_pow hd.ne']) (fun z hz hne hm=>h.maps z hz hne hm)
    let g := fun x=>v x^Deg.d/u (F₀ x)
    have hg : DifferentiableOn ℂ g (ball 0 1) := (hv.pow Deg.d).div (hu.comp h1 h2)
      (fun x hx=>hune _ (h2 hx))
    have heq : ∀ x∈ball (0:ℂ) 1,F₀ x=x^Deg.d*g x := by
      intro x hx
      have he := h4 x hx
      rw [hqu (F₀ x),hpv,mul_pow] at he
      unfold g
      rw [←mul_div_assoc,eq_div_iff (hune _ (h2 hx))]
      linear_combination he
    have hbound (r : ℝ) (hr : 0<r) (hr1 : r<1) : ‖g 0‖≤1/r^Deg.d := by
      have hcb : closedBall (0:ℂ) r⊆ball 0 1 := closedBall_subset_ball hr1
      have hC : ∀ x∈sphere (0:ℂ) r,‖g x‖≤1/r^Deg.d := by
        intro x hx
        have hxD := hcb (sphere_subset_closedBall hx)
        have hnorm : ‖x‖=r := mem_sphere_zero_iff_norm.1 hx
        have hne := mem_ball_zero_iff.1 (h2 hxD)
        rw [heq x hxD,norm_mul,norm_pow,hnorm] at hne
        exact (le_div_iff₀ (pow_pos hr _)).2 (by linarith [hne])
      have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 0 hr
        ((hg.mono hcb).diffContOnCl_ball subset_rfl) hC
      simpa using hh
    have ht : Tendsto (fun r : ℝ=>1/r^Deg.d) (𝓝[<] 1) (𝓝 1) := by
      have hc : ContinuousAt (fun r : ℝ=>1/r^Deg.d) 1 :=
        continuousAt_const.div (continuousAt_id.pow _) (by simp)
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hg0 : ‖g 0‖≤1 := ge_of_tendsto ht (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one),self_mem_nhdsWithin]
        with r hr hr' using hbound r hr hr')
    unfold g at hg0
    rw [h5,hu0,hv0,norm_div,norm_pow,div_le_one (norm_pos_iff.2 h'.deriv_ne)] at hg0
    exact hg0
  · obtain ⟨l,hl0,hld,hle⟩ := KoebeQuarter.exists_log hu hune
    let g := fun x=>l x+Complex.log (u 0)
    have hg : DifferentiableOn ℂ g (ball 0 1) := fun x hx=>
      ((hld x hx).add_const _).differentiableAt.differentiableWithinAt
    have hgu : ∀ x∈ball (0:ℂ) 1,exp (g x)=u x := fun x hx=>by
      unfold g
      rw [exp_add,exp_log (hune 0 h00),hle x hx,div_mul_cancel₀ _ (hune 0 h00)]
    have hpow : ∀ s∈ball (0:ℂ) 1,s^Deg.d∈ball (0:ℂ) 1 := fun s hs=>by
      rw [mem_ball_zero_iff] at *
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hs hd.ne'
    let k := fun s : ℂ=>s*exp (g (s^Deg.d)/(Deg.d:ℂ))
    have hk : ∀ s∈ball (0:ℂ) 1,k s^Deg.d+c=q (s^Deg.d) := by
      intro s hs
      unfold k
      rw [hqu,←hgu _ (hpow s hs),mul_pow,←exp_nat_mul,mul_div_cancel₀ _ hdC]
      ring
    have hkd : DifferentiableOn ℂ k (ball 0 1) :=
      differentiableOn_id.mul ((hg.comp (differentiableOn_id.pow Deg.d) hpow).div_const _).cexp
    obtain ⟨H,_,_,_,_,_,_,h7,h8⟩ :=
      h.compare hcp hkd (by simp [k]) (fun z hz hne hm=>by
        have hh : k z^Deg.d+c∈F := hm
        rw [hk z hz] at hh
        exact h'.maps _ (hpow z hz) (pow_ne_zero _ hne) hh)
    have hk0 : ‖deriv k 0‖^Deg.d=‖deriv q 0‖ := by
      have e1 : DifferentiableAt ℂ (fun s : ℂ=>exp (g (s^Deg.d)/(Deg.d:ℂ))) 0 :=
        ((hg.comp (differentiableOn_id.pow Deg.d) hpow).div_const _).cexp.differentiableAt
          (isOpen_ball.mem_nhds h00)
      have e2 := (hasDerivAt_id' (0:ℂ)).fun_mul e1.hasDerivAt
      have e3 : deriv k 0=exp (g 0/(Deg.d:ℂ)) := by
        have hh : HasDerivAt k _ 0 := e2
        rw [hh.deriv]
        simp [zero_pow hd.ne']
      rw [e3,←norm_pow,←exp_nat_mul,mul_div_cancel₀ _ hdC,←hu0,hgu 0 h00]
    rw [←hk0,h8,norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) h7) _
end GeneralMultibrot.UnboundedCuspTheory
