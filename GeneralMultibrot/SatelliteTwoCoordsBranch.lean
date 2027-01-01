/- Private degree-d adaptation of the branched pullback of Kaarel Kurik, MLC/TwoCoords.lean,
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296, Apache-2.0.
Use a common nonzero analytic factor, rather than the quadratic ± dichotomy. -/
module
public import GeneralMultibrot.SatelliteTwoCoordsCover
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real UpperHalfPlane
namespace GeneralMultibrot.SatelliteTwoCoords

theorem lift_branch {d:ℕ} (hd:0<d) (Q : Polynomial ℂ) (hQ : Q.natDegree ≠ 0)
    {φ : ℂ → ℂ} {V' : Set ℂ} (hφ : Conf φ V') (h0 : φ I = Q.eval 0)
    (hne : ∀ x ∈ connectedComponentIn (Q.eval ⁻¹' V') 0, Q.derivative.eval x ≠ 0) :
    ∃ ψ, Conf ψ (connectedComponentIn ((fun z => Q.eval (z ^ d)) ⁻¹' V') 0) ∧ ψ I = 0 ∧
      ∀ w ∈ Hp, Q.eval (ψ w ^ d) = φ (cay (chi w ^ d)) := by
  have hp : Q.eval 0 ∈ V' := h0 ▸ hφ.mem I_mem
  obtain ⟨φW,hW,hWQ,hW0⟩ := lift_component Q hQ hφ hp hne
  rw [←h0,hφ.inv_map I_mem] at hW0
  set W := connectedComponentIn (Q.eval ⁻¹' V') 0
  set f : ℂ → ℂ := φW ∘ cay with hf
  have hfd : DifferentiableOn ℂ f (ball 0 1) := hW.diff.comp cay_diff fun _ h => cay_mem h
  have hfi : InjOn f (ball 0 1) := hW.inj.comp cay_inj fun _ h => cay_mem h
  have hf0 : f 0=0 := by rw [hf,Function.comp,cay_zero,hW0]
  have hb0 : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self one_pos
  set g := dslope f 0 with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := (differentiableOn_dslope (isOpen_ball.mem_nhds hb0)).2 hfd
  have hfg : ∀ w,f w=w*g w := fun w=>by
    have := sub_smul_dslope f 0 w
    rw [hf0,sub_zero,sub_zero,smul_eq_mul] at this
    exact this.symm
  have hg0 : ∀ w∈ball (0:ℂ) 1,g w≠0 := fun w hw h=>by
    rcases eq_or_ne w 0 with rfl|hw0
    · rw [hg,dslope_same] at h
      exact GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hfd hfi hb0 h
    · exact hw0 (hfi hw hb0 (by rw [hfg w,h,mul_zero,hf0]))
  obtain ⟨l,_,hl',hlg⟩ := GeneralMultibrot.KoebeQuarter.exists_log hgd hg0
  have hl : DifferentiableOn ℂ l (ball 0 1) := fun z hz=>(hl' z hz).differentiableAt.differentiableWithinAt
  obtain ⟨s₀,hs₀⟩ := IsAlgClosed.exists_pow_nat_eq (g 0) hd
  have hs00 : s₀≠0 := fun h=>hg0 0 hb0 (by rw [←hs₀,h,zero_pow hd.ne'])
  have hdC : (d:ℂ)≠0 := by exact_mod_cast hd.ne'
  have hpow : ∀ w∈ball (0:ℂ) 1,w^d∈ball (0:ℂ) 1 := fun w hw=>by
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hw hd.ne'
  let R : ℂ→ℂ := fun z=>s₀*Complex.exp (l z/(d:ℂ))
  have hR0 : ∀ z,R z≠0 := fun z=>mul_ne_zero hs00 (Complex.exp_ne_zero _)
  have hRd : DifferentiableOn ℂ R (ball 0 1) := ((hl.div_const (d:ℂ)).cexp).const_mul s₀
  have hRP : ∀ z∈ball (0:ℂ) 1,R z ^ d=g z := by
    intro z hz
    dsimp [R]
    rw [mul_pow,hs₀,←Complex.exp_nat_mul]
    have he : (d:ℂ)*(l z/(d:ℂ))=l z:=by field_simp
    rw [he,hlg z hz,mul_div_cancel₀ _ (hg0 0 hb0)]
  let κ : ℂ→ℂ := fun w=>w*R (w^d)
  have hκP : ∀ w∈ball (0:ℂ) 1,κ w ^ d=f (w^d) := fun w hw=>by
    dsimp [κ]
    rw [mul_pow,hRP _ (hpow w hw),hfg]
  have hκd : DifferentiableOn ℂ κ (ball 0 1) :=
    differentiableOn_id.mul (hRd.comp (differentiableOn_pow d) hpow)
  have hκi : InjOn κ (ball 0 1) := by
    intro a ha b hb hab
    have h1 : a^d=b^d := hfi (hpow a ha) (hpow b hb) (by rw [←hκP a ha,hab,hκP b hb])
    change a*R (a^d)=b*R (b^d) at hab
    rw [h1] at hab
    exact mul_right_cancel₀ (hR0 _) hab
  have himg : κ '' ball 0 1=connectedComponentIn ((fun z=>Q.eval (z^d)) ⁻¹' V') 0 := by
    apply Subset.antisymm
    · refine ((convex_ball (0:ℂ) 1).isPreconnected.image κ hκd.continuousOn).subset_connectedComponentIn
        ⟨0,hb0,by simp [κ]⟩ ?_
      rintro _ ⟨w,hw,rfl⟩
      change Q.eval (κ w^d)∈V'
      rw [hκP w hw]
      have hWsub : W ⊆ Q.eval ⁻¹' V' := connectedComponentIn_subset _ _
      exact hWsub (hW.mem (cay_mem (hpow w hw)))
    · intro z hz
      have h1 : z^d∈W := by
        have h2 : IsPreconnected ((fun z:ℂ=>z^d) '' connectedComponentIn ((fun z=>Q.eval (z^d)) ⁻¹' V') 0) :=
          isPreconnected_connectedComponentIn.image _ (continuous_pow d).continuousOn
        refine h2.subset_connectedComponentIn ⟨0,mem_connectedComponentIn (by simpa [zero_pow hd.ne'] using hp),by simp [zero_pow hd.ne']⟩ ?_
          (mem_image_of_mem _ hz)
        rintro _ ⟨x,hx,rfl⟩
        have hsub : connectedComponentIn ((fun z:ℂ=>Q.eval (z^d)) ⁻¹' V') 0 ⊆ ((fun z:ℂ=>Q.eval (z^d)) ⁻¹' V') := connectedComponentIn_subset _ _
        exact hsub hx
      rw [←hW.img] at h1
      obtain ⟨x,hx,hxz⟩ := h1
      let y := chi x
      have hy : y∈ball (0:ℂ) 1 := chi_mem hx
      have hyf : f y=z^d := by rw [hf,Function.comp]; dsimp [y]; rw [cay_chi hx,hxz]
      let w := z/R y
      have hwP : w^d=y := by
        dsimp [w]
        rw [div_pow,hRP y hy,←hyf,hfg]
        field_simp [hg0 y hy]
      have hw : w∈ball (0:ℂ) 1 := by
        have h := hy
        rw [←hwP,mem_ball_zero_iff,norm_pow] at h
        rw [mem_ball_zero_iff]
        by_contra hn
        exact (not_lt.mpr (one_le_pow₀ (not_lt.mp hn))) h
      exact ⟨w,hw,by dsimp [κ]; rw [hwP]; exact div_mul_cancel₀ z (hR0 y)⟩
  refine ⟨κ∘chi,himg ▸ conf_of_disk hκd hκi,by simp [chi_I,κ],fun w hw=>?_⟩
  rw [Function.comp,hκP _ (chi_mem hw)]
  exact hWQ _ (cay_mem (hpow _ (chi_mem hw)))

end GeneralMultibrot.SatelliteTwoCoords
