module

public import GeneralMultibrot.AnalyticPowerFill
public import GeneralMultibrot.PunctureComponentSelection

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PullbackTailPersistence
open GeneralMultibrot.CyclicPunctureFilling GeneralMultibrot.PunctureComponentSelection
open GeneralMultibrot.AnalyticPowerFill

namespace GeneralMultibrot.ActualPuncturedPowerCover

set_option maxHeartbeats 1000000

/-- Actual affine normalization of a physical punctured disk to the
unit punctured disk. -/
noncomputable def puncturedDiskHomeomorph (a : ℂ) {R : ℝ} (hR : 0<R) :
    ↥(ball a R \ {a}) ≃ₜ punctDisk where
  toFun z := ⟨((z:ℂ)-a)/(R:ℂ), by
    have hz0 : (z:ℂ)≠a := z.2.2
    have hzB := mem_ball_iff_norm.1 z.2.1
    change 0<‖((z:ℂ)-a)/(R:ℂ)‖ ∧ ‖((z:ℂ)-a)/(R:ℂ)‖<1
    rw [norm_div,norm_real,Real.norm_of_nonneg hR.le]
    exact ⟨div_pos (norm_pos_iff.2 (sub_ne_zero.2 hz0)) hR,(div_lt_one hR).2 hzB⟩⟩
  invFun u := ⟨a+(R:ℂ)*(u:ℂ),by
    refine ⟨?_ ,?_⟩
    · rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hR.le]
      simpa using mul_lt_mul_of_pos_left u.2.2 hR
    · intro h
      have he : (R:ℂ)*(u:ℂ)=0 := by
        have hh : a+(R:ℂ)*(u:ℂ)=a := h
        linear_combination hh
      exact (mul_ne_zero (by exact_mod_cast hR.ne') (norm_pos_iff.1 u.2.1)) he⟩
  left_inv := by
    intro z
    apply Subtype.ext
    dsimp
    have hR0 : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
    field_simp
    <;> ring
  right_inv := by
    intro z
    apply Subtype.ext
    dsimp
    have hR0 : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
    field_simp
    <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The old physical source over one punctured disk. -/
noncomputable def actualPuncturedSource (d n : ℕ) (c a : ℂ) (R : ℝ) : Set ℂ :=
  (fun z=>orbitPoint d c z n) ⁻¹' (ball a R \ {a})

/-- The genuine normalized covering of the punctured target disk. -/
noncomputable def actualNormalizedCover (d n : ℕ) (c a : ℂ) {R : ℝ} (hR : 0<R) :
    actualPuncturedSource d n c a R  →  punctDisk :=
  fun z=>puncturedDiskHomeomorph a hR ⟨orbitPoint d c z n,z.2⟩

theorem actualNormalizedCover_isCovering {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (c a : ℂ)
    {R : ℝ} (hR : 0<R) (havoid : ball a R \ {a} ⊆ (criticalValueSet d c n)ᶜ) :
    IsCoveringMap (actualNormalizedCover d n c a hR) := by
  have h := ((iterate_isCoveringMapOn hd c n).mono havoid).isCoveringMap_restrictPreimage
  exact h.homeomorph_comp (puncturedDiskHomeomorph a hR)

theorem actualNormalizedCover_finite {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (c a : ℂ)
    {R : ℝ} (hR : 0<R) (u : punctDisk) :
    Finite (actualNormalizedCover d n c a hR ⁻¹' {u}) := by
  let b : ↥(ball a R \ {a}) := (puncturedDiskHomeomorph a hR).symm u
  have hf := finite_actual_iterate_fiber hd c b n
  let : Finite {z : ℂ | orbitPoint d c z n=(b:ℂ)} := hf.to_subtype
  apply Finite.of_injective (f:=fun z : actualNormalizedCover d n c a hR ⁻¹' {u}=>
    (⟨z.1.1,by
      have h : actualNormalizedCover d n c a hR z.1=u := z.2
      have he := congrArg (fun x=>((puncturedDiskHomeomorph a hR).symm x:ℂ)) h
      simpa [actualNormalizedCover,b] using he⟩ : {z : ℂ | orbitPoint d c z n=(b:ℂ)}))
  intro x y he
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : {z : ℂ | orbitPoint d c z n=(b:ℂ)}=>z.val) he

/-- Every old physical punctured preimage point belongs to an actual
cyclic puncture chart, with exact normalization. No choice of a
hypothetical branch or of its degree is assumed. -/
theorem actual_punctured_chart_at {d : ℕ} (hd : 2 ≤ d) {n : ℕ} {c a x : ℂ}
    {R : ℝ} (hR : 0<R) (havoid : ball a R \ {a} ⊆ (criticalValueSet d c n)ᶜ)
    (hx : x ∈ actualPuncturedSource d n c a R) :
    ∃ k : ℕ,0<k ∧ ∃ h : ℂ  →  ℂ,
      ContinuousOn h (ball 0 1 \ {0}) ∧ InjOn h (ball 0 1 \ {0}) ∧
      (∀ z ∈ ball 0 1 \ {0},orbitPoint d c (h z) n=a+(R:ℂ)*z^k) ∧
      x ∈ h '' (ball 0 1 \ {0}) := by
  let g := actualNormalizedCover d n c a hR
  let z₀ : leftHalf := ⟨-1,by norm_num [leftHalf]⟩
  have hg : IsCoveringMap g := actualNormalizedCover_isCovering hd n c a hR havoid
  let : Finite (g ⁻¹' {halfExp z₀}) := actualNormalizedCover_finite hd n c a hR _
  let x₀ : actualPuncturedSource d n c a R := ⟨x,hx⟩
  have hxU : x₀ ∈ ⋃ i : EndIndex g z₀,endComponent g z₀ i := by rw [endComponent_cover _ _ hg]; trivial
  obtain ⟨i,hi⟩ := mem_iUnion.1 hxU
  obtain ⟨k,hk,_,ψ,hψ⟩ := end_power_chart g z₀ hg i
  classical
  let h : ℂ → ℂ := fun w=>if hw : w ∈ punctDisk then ((ψ ⟨w,hw⟩).1 : ℂ) else 0
  have hU : ball (0:ℂ) 1 \ {0}=punctDisk := by
    ext w
    simp [punctDisk,norm_pos_iff,and_comm]
  rw [hU]
  have heval : ∀ w : punctDisk,h w=(ψ w).1.1 := by
    intro w
    dsimp [h]
    rw [dif_pos w.2]
  have hcont : ContinuousOn h punctDisk := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hh : punctDisk.domRestrict h=(fun w : punctDisk=>(ψ w).1.1) := funext heval
    rw [hh]
    exact continuous_subtype_val.comp (continuous_subtype_val.comp ψ.continuous)
  have hinj : InjOn h punctDisk := by
    intro z hz w hw he
    have he' : (ψ ⟨z,hz⟩).1.1=(ψ ⟨w,hw⟩).1.1 := by
      rw [← heval ⟨z,hz⟩,← heval ⟨w,hw⟩]
      exact he
    obtain h' : ψ ⟨z,hz⟩=ψ ⟨w,hw⟩ := Subtype.ext (Subtype.ext he')
    exact congrArg Subtype.val (ψ.injective h')
  refine ⟨k,hk,h,hcont,hinj,?_ ,?_⟩
  · intro w hw
    have hp := hψ ⟨w,hw⟩
    have h' : ((orbitPoint d c (h w) n-a)/(R:ℂ))=w^k := by
      simpa [g,actualNormalizedCover,puncturedDiskHomeomorph,heval ⟨w,hw⟩] using hp
    have hR0 : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
    rw [div_eq_iff hR0] at h'
    linear_combination h'
  · let t := ψ.symm ⟨x₀,hi⟩
    refine ⟨t,t.2,?_⟩
    rw [heval]
    change ((ψ (ψ.symm ⟨x₀,hi⟩)).1 : ℂ)=x
    rw [ψ.apply_symm_apply]

end GeneralMultibrot.ActualPuncturedPowerCover
