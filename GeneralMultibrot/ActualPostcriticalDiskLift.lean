/- Private GeneralMultibrot research development.
All-degree actual inverse-iterate disk lift avoiding the postcritical orbit.
Adapted source Collars.lean root_disk from Kaarel Kurik, Apache-2.0,
pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296.
-/
module
public import GeneralMultibrot.ActualMovingDepthFamily
public import GeneralMultibrot.KoebeQuarter

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.ActualPostcriticalDiskLift
set_option maxHeartbeats 600000

/-- A specified preimage extends holomorphically over an actual disk
avoiding the entire critical orbit, in every unicritical degree. -/
theorem root_disk {d : ℕ} (hd : 2≤d) (c : ℂ) : ∀ j : ℕ, ∀ {x : ℂ → ℂ},
    DifferentiableOn ℂ x (ball 0 1) →
    (∀ s∈ball (0:ℂ) 1,∀ l : ℕ,x s≠(criticalIter d c)^[l] 0) →
    ∀ {y₀ : ℂ},(criticalIter d c)^[j] y₀=x 0 →
    ∃ y : ℂ → ℂ,DifferentiableOn ℂ y (ball 0 1) ∧ y 0=y₀ ∧
      ∀ s∈ball (0:ℂ) 1,(criticalIter d c)^[j] (y s)=x s
  | 0,x,hx,_,y₀,hy=>⟨x,hx,hy.symm,fun _ _=>rfl⟩
  | j+1,x,hx,hcv,y₀,hy=>by
    have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self one_pos
    have hne : ∀ s∈ball (0:ℂ) 1,x s-c≠0 := by
      intro s hs h
      have he : x s=c := sub_eq_zero.1 h
      exact hcv s hs 1 (by simpa [criticalIter,zero_pow (by omega : d≠0)] using he)
    obtain ⟨l,hl0,hld,hle⟩ := GeneralMultibrot.KoebeQuarter.exists_log (q := fun s=>x s-c)
      (hx.sub_const c) hne
    let v₀ := (criticalIter d c)^[j] y₀
    have hv₀ : v₀^d=x 0-c := by
      rw [Function.iterate_succ_apply'] at hy
      change v₀^d+c=x 0 at hy
      exact eq_sub_of_add_eq hy
    have hdC : (d:ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
    let v : ℂ → ℂ := fun s=>v₀*Complex.exp (l s/(d:ℂ))
    have hv : ∀ s∈ball (0:ℂ) 1,criticalIter d c (v s)=x s := by
      intro s hs
      change (v₀*Complex.exp (l s/(d:ℂ)))^d+c=x s
      rw [mul_pow,←Complex.exp_nat_mul,hv₀,
        show (d:ℂ)*(l s/(d:ℂ))=l s by field_simp,hle s hs]
      field_simp [hne 0 h0]
      ring
    have hDiff : DifferentiableOn ℂ v (ball 0 1) := by
      intro s hs
      exact ((((hld s hs).differentiableAt.div_const (d:ℂ)).cexp).const_mul v₀).differentiableWithinAt
    have hAvoid : ∀ s∈ball (0:ℂ) 1,∀ l' : ℕ,v s≠(criticalIter d c)^[l'] 0 := by
      intro s hs l' h
      exact hcv s hs (l'+1) (by rw [Function.iterate_succ_apply',←h,hv s hs])
    have hvBase : (criticalIter d c)^[j] y₀=v 0 := by simp [v,v₀,hl0]
    obtain ⟨y,hyD,hy0,hyE⟩ := root_disk hd c j hDiff hAvoid hvBase
    exact ⟨y,hyD,hy0,fun s hs=>by rw [Function.iterate_succ_apply',hyE s hs,hv s hs]⟩

/-- Injectivity of the original disk is retained by every actual lifted
inverse branch. -/
theorem injective_root_disk {d : ℕ} (hd : 2≤d) (c : ℂ) (j : ℕ) {x : ℂ → ℂ}
    (hx : DifferentiableOn ℂ x (ball 0 1)) (hi : InjOn x (ball 0 1))
    (hcv : ∀ s∈ball (0:ℂ) 1,∀ l : ℕ,x s≠(criticalIter d c)^[l] 0)
    {y₀ : ℂ} (hy : (criticalIter d c)^[j] y₀=x 0) :
    ∃ y : ℂ → ℂ,DifferentiableOn ℂ y (ball 0 1) ∧ InjOn y (ball 0 1) ∧ y 0=y₀ ∧
      ∀ s∈ball (0:ℂ) 1,(criticalIter d c)^[j] (y s)=x s := by
  obtain ⟨y,hyD,hy0,hyE⟩ := root_disk hd c j hx hcv hy
  refine ⟨y,hyD,fun a ha b hb hab => hi ha hb ?_,hy0,hyE⟩
  rw [←hyE a ha,←hyE b hb,hab]

end GeneralMultibrot.ActualPostcriticalDiskLift
