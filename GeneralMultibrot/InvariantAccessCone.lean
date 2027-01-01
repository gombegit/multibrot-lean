/-
Private GeneralMultibrot research development.
Uniform angular landing on compact sets of directions in the true
right half-plane. This is the actual Montel proof of angular_landing
strengthened from fixed to compact variable direction.
-/
module
public import GeneralMultibrot.RepellingAccessAngular

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.RayNormalFamily
open GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.InvariantAccessCone
set_option maxHeartbeats 1600000

theorem angular_landing_uniform {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c u x : ℂ} (hc : c∈multibrotSet d)
    (hu : ‖u‖=1) {K : Set ℂ} (hK : IsCompact K) (hKU : K⊆{z : ℂ | 0<z.re})
    (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 x)) :
    TendstoUniformlyOn (fun (t:ℝ) (v:ℂ)=>χ (c,Complex.exp ((t:ℂ)*v)*u)) (fun _=>x) (𝓝[>] 0) K := by
  let U : Set ℂ := {z | 0<z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ U := by
    change Convex ℝ (Complex.reLm ⁻¹' Ioi 0)
    exact (convex_Ioi 0).linear_preimage Complex.reLm
  let F := fun (t : ℝ) (z : ℂ)=>χ (c,Complex.exp ((t:ℂ)*z)*u)
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  apply mem_iff_ultrafilter.2
  intro 𝒰 h𝒰
  have ht : ∀ᶠ t : ℝ in (𝒰 : Filter ℝ),0<t :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).filter_mono h𝒰
  have htt : Tendsto (id:ℝ→ℝ) (𝒰:Filter ℝ) (𝓝 0) := h𝒰.trans nhdsWithin_le_nhds
  have hts : ∀ᶠ t : ℝ in (𝒰 : Filter ℝ),t≤1 :=
    (htt.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))).mono fun _ h=>h.le
  have htarget {t : ℝ} (ht : 0<t) {z : ℂ} (hz : z∈U) :
      (c,Complex.exp ((t:ℂ)*z)*u)∈dynamicalRound d := by
    change Real.exp (greenPotential d c 0)<‖Complex.exp ((t:ℂ)*z)*u‖
    rw [greenPotential_zero_of_mem hd hc,Real.exp_zero,norm_mul,hu,mul_one,norm_exp,
      Real.one_lt_exp_iff,re_ofReal_mul]
    exact mul_pos ht hz
  have hgreen {t : ℝ} (ht : 0<t) {z : ℂ} (hz : z∈U) :
      greenPotential d c (F t z)=t*z.re := by
    have h := C.phi_norm _ (C.chi_maps _ (htarget ht hz))
    have he := C.phi_chi _ (htarget ht hz)
    change ‖φ (c,F t z)‖=Real.exp (greenPotential d c (F t z)) at h
    change φ (c,F t z)=Complex.exp ((t:ℂ)*z)*u at he
    rw [he,norm_mul,hu,mul_one,norm_exp,Real.exp_eq_exp,re_ofReal_mul] at h
    exact h.symm
  obtain ⟨g,hg,hgl⟩ := montel (𝒰:=𝒰) (F:=F) hU (by
    intro z hz
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.1 hU z hz
    let B := ‖z‖+r
    refine ⟨r,hr,Real.exp (B+Real.log (1+‖c‖)),?_⟩
    filter_upwards [ht,hts] with t ht ht1
    refine ⟨?_ ,fun w hw=>?_⟩
    · apply (inverse_differentiableOn hd C hc).comp
        (show DifferentiableOn ℂ (fun w:ℂ=>Complex.exp ((t:ℂ)*w)*u) (ball z r) from
          (by fun_prop : Differentiable ℂ _).differentiableOn)
      intro w hw
      have h := htarget ht (hsub hw)
      change Real.exp (greenPotential d c 0)<‖Complex.exp ((t:ℂ)*w)*u‖ at h
      rwa [greenPotential_zero_of_mem hd hc,Real.exp_zero] at h
    · have hwre : w.re≤B := by
        have h := norm_sub_norm_le w z
        rw [mem_ball_iff_norm] at hw
        dsimp [B]
        linarith [Complex.re_le_norm w]
      have hpos : 0<w.re := hsub hw
      have hG : greenPotential d c (F t w)≤B := by
        rw [hgreen ht (hsub hw)]
        exact (mul_le_of_le_one_left hpos.le ht1).trans hwre
      exact mem_closedBall_zero_iff.1 (greenSet_subset_closedBall hd c
        (I:=Iic B) (t:=B) (fun _ hh=>hh) hG))
  have hreal : ∀ a : ℝ,0<a→g (a:ℂ)=x := by
    intro a ha
    have hta : Tendsto (fun t : ℝ=>t*a) (𝒰:Filter ℝ) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.2
      refine ⟨?_ ,ht.mono fun t ht=>mul_pos ht ha⟩
      simpa using (show Tendsto (fun t : ℝ=>t) (𝒰:Filter ℝ) (𝓝 0) from
        h𝒰.trans nhdsWithin_le_nhds).mul_const a
    have hlim := hland.comp hta
    have he : (fun t : ℝ=>rayPt χ c u (t*a))=fun t=>F t (a:ℂ) := by
      funext t
      unfold rayPt F
      rw [← ofReal_mul,← ofReal_exp]
    change Tendsto (fun t : ℝ=>rayPt χ c u (t*a)) _ _ at hlim
    rw [he] at hlim
    exact tendsto_nhds_unique (hgl.tendsto_at (show (a:ℂ)∈U by simpa [U])) hlim
  have hId : EqOn g (fun _=>x) U := by
    apply (hg.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hconv.isPreconnected
      (z₀:=(1:ℂ)) (by simp [U])
    let a : ℕ→ℝ := fun j=>1+1/((j:ℝ)+1)
    have hat : Tendsto a atTop (𝓝 1) := by
      simpa [a] using (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hac : Tendsto (fun j=>((a j):ℂ)) atTop (𝓝 (1:ℂ)) :=
      by
        have h := Complex.continuous_ofReal.continuousAt (x := (1:ℝ))
        exact h.tendsto.comp hat
    have ha1 : ∀ j,((a j):ℂ)≠1 := by
      intro j he
      have hr := congrArg Complex.re he
      change a j=1 at hr
      have hp : 0<1/((j:ℝ)+1) := by positivity
      dsimp [a] at hr
      linarith
    have hf : Tendsto (fun j=>((a j):ℂ)) atTop (𝓝[≠] (1:ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hac,Eventually.of_forall ha1⟩
    apply hf.frequently (Frequently.of_forall fun j=>hreal (a j) (by dsimp [a]; positivity))
  have hUniform := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hgl K hKU hK
  have he := Metric.tendstoUniformlyOn_iff.1 hUniform ε hε
  filter_upwards [he] with t ht v hv
  simpa [F,hId (hKU hv)] using ht v hv

end GeneralMultibrot.InvariantAccessCone
