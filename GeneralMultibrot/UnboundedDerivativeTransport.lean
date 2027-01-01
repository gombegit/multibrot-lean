/-
Actual forward and inverse derivative transport (Jaswal Prop.5.1
analytic interface), all d. Derivative bounds derive directly from
the already proved actual cusp transport and Koebe distortion.
-/
module
public import GeneralMultibrot.UnboundedA2CaseGeometry
public import GeneralMultibrot.UnboundedKoebeGrowth

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedA2
open Set Filter Topology Metric Complex Function
open scoped Real ComplexConjugate
open GeneralMultibrot.UnboundedCuspTheory (CuspDegree)

set_option maxHeartbeats 2000000
variable [Deg : CuspDegree]

/-- A radial two-sided length comparison on a true holomorphic
injection gives normalized derivative bounds on its half disk. -/
theorem radial_derivative_transport {g : ℂ→ℂ} {a : ℂ} {R s t C : ℝ}
    (hR : 0<R) (hs : 0<s) (ht : 0<t) (hC : 1≤C)
    (hg : DifferentiableOn ℂ g (ball a R)) (hi : InjOn g (ball a R))
    (hb : ∀ z∈ball a R,C⁻¹*(‖z-a‖/s)≤‖g z-g a‖/t ∧ ‖g z-g a‖/t≤C*(‖z-a‖/s)) :
    ∀ z∈ball a (R/2),(16*C)⁻¹≤s/t*‖deriv g z‖ ∧ s/t*‖deriv g z‖≤16*C := by
  have hCenter : C⁻¹≤s/t*‖deriv g a‖ ∧ s/t*‖deriv g a‖≤C := by
    have hlim := ((hg.differentiableAt (ball_mem_nhds a hR)).hasDerivAt.tendsto_slope.norm).const_mul (s/t)
    have hev : ∀ᶠ z : ℂ in 𝓝[≠] a,C⁻¹≤s/t*‖slope g a z‖ ∧ s/t*‖slope g a z‖≤C := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (ball_mem_nhds a hR)] with z hne hz
      have hh := hb z hz
      have hd : 0<‖z-a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      rw [slope_def_field,norm_div]
      constructor
      · rw [←mul_div_assoc,le_div_iff₀ hd]
        have he := mul_le_mul_of_nonneg_left hh.1 hs.le
        have e : s*(C⁻¹*(‖z-a‖/s))=C⁻¹*‖z-a‖ := by field_simp
        rw [e] at he
        rw [show s*(‖g z-g a‖/t)=s/t*‖g z-g a‖ by ring] at he
        exact he
      · rw [←mul_div_assoc,div_le_iff₀ hd]
        have he := mul_le_mul_of_nonneg_left hh.2 hs.le
        have e : s*(C*(‖z-a‖/s))=C*‖z-a‖ := by field_simp
        rw [e] at he
        rw [show s*(‖g z-g a‖/t)=s/t*‖g z-g a‖ by ring] at he
        exact he
    exact ⟨ge_of_tendsto hlim (hev.mono fun _ h=>h.1),le_of_tendsto hlim (hev.mono fun _ h=>h.2)⟩
  let F : ℂ→ℂ := fun w=>g (a+(R:ℂ)*w)
  have hAffine (w : ℂ) (hw : w∈ball (0:ℂ) 1) : a+(R:ℂ)*w∈ball a R := by
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.1 hw)
  have hF : DifferentiableOn ℂ F (ball 0 1) :=
    hg.comp (by fun_prop) hAffine
  have hFc : (R:ℂ)≠0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hFI : InjOn F (ball 0 1) := by
    intro w hw v hv he
    have ee := hi (hAffine w hw) (hAffine v hv) he
    exact mul_left_cancel₀ hFc (add_left_cancel ee)
  have hDer (w : ℂ) (hw : w∈ball (0:ℂ) 1) :
      ‖deriv F w‖=R*‖deriv g (a+(R:ℂ)*w)‖ := by
    have hlin : HasDerivAt (fun w : ℂ=>a+(R:ℂ)*w) (R:ℂ) w := by
      simpa only [mul_one] using ((hasDerivAt_id' w).const_mul (R:ℂ)).const_add a
    have hd : HasDerivAt F (deriv g (a+(R:ℂ)*w)*(R:ℂ)) w :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (hAffine w hw))).hasDerivAt.comp w hlin
    rw [hd.deriv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le,mul_comm]
  intro z hz
  let w := (z-a)/(R:ℂ)
  have hw : ‖w‖<1/2 := by
    unfold w
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,div_lt_iff₀ hR]
    have h := mem_ball_iff_norm.1 hz; linarith
  have hwD : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (hw.trans (by norm_num))
  have he : a+(R:ℂ)*w=z := by dsimp [w]; field_simp; ring
  have hKoebe := UnboundedKoebeGrowth.distortion hF hFI (mem_ball_zero_iff.1 hwD)
  rw [hDer w hwD,he,hDer 0 (mem_ball_self one_pos)] at hKoebe
  simp only [mul_zero,add_zero] at hKoebe
  have hUp : ‖deriv g z‖≤16*‖deriv g a‖ := by
    have h := hKoebe.1
    rw [le_div_iff₀ (pow_pos (by linarith : 0<1-‖w‖) _)] at h
    have hden : (1/2:ℝ)^3≤(1-‖w‖)^3 := by gcongr <;> linarith
    have hnum : 1+‖w‖≤(3/2:ℝ) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hden (mul_nonneg hR.le (norm_nonneg (deriv g z)))
    have h2 := mul_le_mul_of_nonneg_left hnum (mul_nonneg hR.le (norm_nonneg (deriv g a)))
    have h3 : R*‖deriv g z‖≤16*(R*‖deriv g a‖) := by nlinarith [h1,h2,h]
    exact le_of_mul_le_mul_left (by simpa [mul_assoc,mul_left_comm,mul_comm] using h3) hR
  have hLow : ‖deriv g a‖≤16*‖deriv g z‖ := by
    have h := hKoebe.2
    rw [div_le_iff₀ (pow_pos (by positivity) _)] at h
    have hden : (1+‖w‖)^3≤(3/2:ℝ)^3 := by gcongr <;> linarith
    have hnum : (1/2:ℝ)≤1-‖w‖ := by linarith
    have h1 := mul_le_mul_of_nonneg_left hnum (mul_nonneg hR.le (norm_nonneg (deriv g a)))
    have h2 := mul_le_mul_of_nonneg_left hden (mul_nonneg hR.le (norm_nonneg (deriv g z)))
    have h3 : R*‖deriv g a‖≤16*(R*‖deriv g z‖) := by nlinarith [h1,h2,h]
    exact le_of_mul_le_mul_left (by simpa [mul_assoc,mul_left_comm,mul_comm] using h3) hR
  have hst : 0<s/t := div_pos hs ht
  constructor
  · have h := mul_le_mul_of_nonneg_left hLow hst.le
    have h1 : C⁻¹≤16*(s/t*‖deriv g z‖) := hCenter.1.trans (by simpa [mul_assoc,mul_left_comm,mul_comm] using h)
    rw [mul_inv_rev]
    have hh : (0:ℝ)<16 := by norm_num
    exact (div_le_iff₀ hh).2 (by simpa [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using h1)
  · have h := mul_le_mul_of_nonneg_left hUp hst.le
    calc _≤16*(s/t*‖deriv g a‖) := by simpa [mul_assoc,mul_left_comm,mul_comm] using h
      _≤16*C := mul_le_mul_of_nonneg_left hCenter.2 (by norm_num)

/-- Uniform actual derivative transport along any genuine exact cycle
with bounded least/next-least radius ratio and |multiplier|≤2.
Forward or inverse branches are the checked actual dynamical maps. -/
theorem actual_bounded_ratio_derivative_transport :
    ∀ K : ℝ,1≤K→∃ ρ C : ℝ,0<ρ ∧ 1≤C ∧
      ∀ (c : ℂ) (p : ℕ) [NeZero p] (B : Cycle c p),2≤p→B.mult≠0→‖B.mult‖≤2→RatioLe B K→
        ∀ m l : ℕ,1≤l→l≤p→
        (InjOn (f c)^[l] (ball (pt B m) (ρ*sp B m)) ∧
          MapsTo (f c)^[l] (ball (pt B m) (ρ*sp B m)) (ball (pt B (m+l)) (sp B (m+l)/3)) ∧
          ∀ z∈ball (pt B m) (ρ*sp B m),C⁻¹≤sp B m/sp B (m+l)*‖deriv (f c)^[l] z‖ ∧
            sp B m/sp B (m+l)*‖deriv (f c)^[l] z‖≤C) ∧
        ∃ J : ℂ→ℂ,DifferentiableOn ℂ J (ball (pt B (m+l)) (ρ*sp B (m+l))) ∧
          (∀ z∈ball (pt B (m+l)) (ρ*sp B (m+l)), (f c)^[l] (J z)=z) ∧ J (pt B (m+l))=pt B m ∧
          InjOn J (ball (pt B (m+l)) (ρ*sp B (m+l))) ∧
          MapsTo J (ball (pt B (m+l)) (ρ*sp B (m+l))) (ball (pt B m) (sp B m/3)) ∧
          ∀ z∈ball (pt B (m+l)) (ρ*sp B (m+l)), C⁻¹≤sp B (m+l)/sp B m*‖deriv J z‖ ∧
            sp B (m+l)/sp B m*‖deriv J z‖≤C := by
  intro K hK
  obtain ⟨ρ,C,hρ,hρ3,hC,hT⟩ := actual_cuspLemmas.l25 K hK
  refine ⟨ρ/2,16*C,by positivity,by linarith,?_⟩
  intro c p inst B hp hm0 hM hL m l hl hlp
  let a := pt B m
  let b := pt B (m+l)
  let s := sp B m
  let t := sp B (m+l)
  have hs : 0<s := sp_pos hp _
  have ht : 0<t := sp_pos hp _
  have hT' := hT c p B hp hm0 hM hL
  have hR : 0<ρ*s := mul_pos hρ hs
  have hR' : 0<ρ*t := mul_pos hρ ht
  have hsub : ball a (ρ/2*s)⊆ball a (ρ*s) := ball_subset_ball (by nlinarith)
  have hsub' : ball b (ρ/2*t)⊆ball b (ρ*t) := ball_subset_ball (by nlinarith)
  have hf := hT'.inj m l hl hlp
  have hF : (f c)^[l] a=b := by exact iter_pt B m l
  have hD := radial_derivative_transport hR hs ht hC (diff_iter l).differentiableOn hf
    (fun z hz=>by rw [hF];exact (hT'.bound m l hl hlp z hz).2)
  refine ⟨⟨hf.mono hsub,fun z hz=>(hT'.bound m l hl hlp z (hsub hz)).1,?_⟩,?_⟩
  · intro z hz
    exact hD z (by
      have he : ρ*s/2=ρ/2*s := by ring
      rwa [he])
  · obtain ⟨J,hJ,hJi,hJb,hJback⟩ := hT'.back m l hl hlp
    have hJD := radial_derivative_transport hR' ht hs hC hJ hJi
      (fun z hz=>by rw [hJb];exact (hJback z hz).2.2)
    refine ⟨J,hJ.mono hsub',fun z hz=>(hJback z (hsub' hz)).1,hJb,hJi.mono hsub',
      fun z hz=>(hJback z (hsub' hz)).2.1,?_⟩
    intro z hz
    exact hJD z (by
      have he : ρ*t/2=ρ/2*t := by ring
      rwa [he])

end GeneralMultibrot.UnboundedA2
