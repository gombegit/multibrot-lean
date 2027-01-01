/- Uniform physical half-disk capture and finite turns for the small
satellite denominator range, using actual polynomial inverse branches. -/
module
public import GeneralMultibrot.UnboundedActualRoundCapture
public import GeneralMultibrot.UnboundedActualHalfDiskSmall
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualRoundCapture
open GeneralMultibrot.UnboundedActualRayCapture
open GeneralMultibrot.UnboundedActualCapturePersist GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.UnboundedActualHalfDiskSmall
namespace GeneralMultibrot.UnboundedActualRoundCaptureSteps
set_option maxHeartbeats 2200000

/-- True nearest critical mark and puncture-free inverse disk. -/
theorem actual_exists_round_disk {d n M:ℕ}(hd:0<d)(hn:0<n)(hnM:n≤M)
    {c α:ℂ}{v:ℝ}
    (hα:(criticalIter d c)^[n] α=α)
    (hAvoid:∀ (i:ℕ), 1 ≤ i → i≤M → criticalOrbit d c i≠α)
    (h71:‖deriv (criticalIter d c)^[n] α‖⁻¹≤1-2*v):
    ∃r:ℝ,∃g:ℂ→ℂ,RoundAt d c α n M r g v:=by
  obtain ⟨i,hi,hmin⟩:=Finset.exists_min_image (Finset.Icc 1 M)
    (fun i:ℕ=>‖criticalOrbit d c i-α‖) ⟨1,Finset.mem_Icc.2 ⟨le_rfl,by omega⟩⟩
  have hi':=Finset.mem_Icc.1 hi
  let r:=‖criticalOrbit d c i-α‖
  have hr:0<r:=norm_pos_iff.2 (sub_ne_zero.2 (hAvoid i hi'.1 hi'.2))
  obtain ⟨g,hg⟩:=actual_round_inverse hd hr hnM
    (fun j h1 h2=>hmin j (Finset.mem_Icc.2 ⟨h1,h2⟩))
    ⟨i,hi'.1,hi'.2,rfl⟩ hα h71
  exact ⟨r,g,hg⟩

def clamp (t:ℝ):ℝ:=min 1 (max 0 t)
lemma clamp_mem (t:ℝ):clamp t∈Icc (0:ℝ) 1:=⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
@[fun_prop] lemma continuous_clamp:Continuous clamp:=by unfold clamp;fun_prop
@[simp] lemma clamp_zero:clamp 0=0:=by simp [clamp]
@[simp] lemma clamp_one:clamp 1=1:=by simp [clamp]

/-- Actual capture shrinks by a controlled number of true return
iterates; no abstract symbolic branch is used. -/
theorem actual_round_shrink {d n M N j m:ℕ}(hd:0<d){c α:ℂ}{r v x x':ℝ}
    {g:ℂ→ℂ}{Y:Bool→ℝ→ℂ}
    (R:RoundAt d c α n M r g v)(Yat:RaysAt d c n Y ((N+2)*n:ℕ))
    (hv0:0<v)(hv:v≤1/2)(hx0:0<x')(hx:x≤v/4)(hxx:x'≤x)
    (hjm:j+m≤N)(hm:(1-v)^m*x≤x')
    (hcap:Captures (criticalIter d c)^[n] n α Y (ball α (x*r)) j g):
    Captures (criticalIter d c)^[n] n α Y (ball α (x'*r)) (j+m) g:=by
  have hr:=R.pos
  have hdom:=R.domain hv0 hv hx0 (hxx.trans hx)
  have hc:=R.contract hv0.le hv
  have h2:=iter_contract (α:=α) (by linarith) (by linarith) hc
  refine hcap.shrink hd Yat le_rfl hjm (ball_subset_ball (by nlinarith)) hdom.1 hdom.2.2.1 fun z hz=>?_
  rw [mem_ball_iff_norm] at hz ⊢
  have h3:=h2 m z (by nlinarith)
  calc ‖g^[m] z-α‖ ≤ (1-v)^m*‖z-α‖ := h3
    _ < (1-v)^m*(x*r) := by have :0<(1-v)^m:=pow_pos (by linarith) m;gcongr
    _ ≤ x'*r := by nlinarith

/-- Actual small-denominator moving step. Every physical arc and
critical mark is holomorphic on the full parameter disc, and
the actual inverse disk is only needed on its half disc. -/
theorem actual_small_capture_step {d n N M j:ℕ}(hd:0<d)
    {c α:ℂ→ℂ}{Y:Bool→ℝ→ℂ→ℂ}
    (hc:DifferentiableOn ℂ c (ball 0 1))(hα:DifferentiableOn ℂ α (ball 0 1))
    (hαP:∀ s∈ball (0:ℂ) 1,(criticalIter d (c s))^[n] (α s)=α s)
    (hY:∀ σ t, t∈Icc (0:ℝ) ((N+2)*n:ℕ) → DifferentiableOn ℂ (Y σ t) (ball 0 1))
    (hRays:∀ s∈ball (0:ℂ) 1,RaysAt d (c s) n (fun σ t=>Y σ t s) ((N+2)*n:ℕ))
    (hYα:∀ s∈ball (0:ℂ) 1,∀ σ t, t∈Icc (0:ℝ) ((N+2)*n:ℕ) → Y σ t s≠α s)
    (hYZ:∀ s∈ball (0:ℂ) 1,∀ σ t, t∈Icc (0:ℝ) ((N+2)*n:ℕ) →
      ∀ (i:ℕ), 1 ≤ i → i≤M → Y σ t s≠criticalOrbit d (c s) i)
    (hZα:∀ s∈ball (0:ℂ) 1,∀ (i:ℕ), 1 ≤ i → i≤M → criticalOrbit d (c s) i≠α s)
    {r:ℂ→ℝ}{g:ℂ→ℂ→ℂ}{v x E:ℝ}
    (hE:∀ q:ℂ→ℂ,DifferentiableOn ℂ q (ball 0 1) →
      (∀ s∈ball (0:ℂ) 1,q s≠0∧q s≠1) → ∀ a:ℝ,0<a → a≤1/3 → ‖q 0‖≤a^E →
      ∀ s∈ball (0:ℂ) (1/2),‖q s‖<a)
    (hround:∀ s∈ball (0:ℂ) (1/2),RoundAt d (c s) (α s) n M (r s) (g s) v)
    (hv0:0<v)(hv:v≤1/2)(hx0:0<x)(hx:x≤v/4)(hj:j≤N)
    (hcap:Captures (criticalIter d (c 0))^[n] n (α 0) (fun σ t=>Y σ t 0)
      (ball (α 0) (x^E*r 0)) j (g 0)):
    ∀ s∈ball (0:ℂ) (1/2),Captures (criticalIter d (c s))^[n] n (α s) (fun σ t=>Y σ t s)
        (ball (α s) (x*r s)) j (g s):=by
  have half_sub:ball (0:ℂ) (1/2)⊆ball 0 1:=ball_subset_ball (by norm_num)
  have h00:(0:ℂ)∈ball 0 (1/2):=mem_ball_self (by norm_num)
  have hdom:=fun s hs=>(hround s hs).domain hv0 hv hx0 hx
  have hDj:∀ t∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ),t∈Icc (0:ℝ) ((N+2)*n:ℕ):=by
    intro t ht
    exact ⟨(Nat.cast_nonneg _).trans ht.1,ht.2.trans (by exact_mod_cast Nat.mul_le_mul_right n (by omega:j+2≤N+2))⟩
  have hx3:x≤1/3:=by linarith
  have harcs:∀σ,∀t∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ),∀ s∈ball (0:ℂ) (1/2),‖Y σ t s-α s‖<x*r s:=by
    intro σ t ht s hs
    obtain ⟨i,hi1,hiM,hie⟩:=(hround s hs).eq
    let q:ℂ→ℂ:=fun a=>(Y σ t a-α a)/(criticalOrbit d (c a) i-α a)
    have hden:∀a∈ball (0:ℂ) 1,criticalOrbit d (c a) i-α a≠0:=
      fun a ha=>sub_ne_zero.2 (hZα a ha i hi1 hiM)
    have hz: DifferentiableOn ℂ (fun a=>criticalOrbit d (c a) i) (ball 0 1):=
      (differentiable_criticalOrbit d i).comp_differentiableOn hc
    have hqd:DifferentiableOn ℂ q (ball 0 1):=((hY σ t (hDj t ht)).sub hα).div (hz.sub hα) hden
    have hq01:∀a∈ball (0:ℂ) 1,q a≠0∧q a≠1:=by
      intro a ha
      refine ⟨div_ne_zero (sub_ne_zero.2 (hYα a ha σ t (hDj t ht))) (hden a ha),?_⟩
      intro h
      dsimp[q] at h
      rw [div_eq_one_iff_eq (hden a ha),sub_left_inj] at h
      exact hYZ a ha σ t (hDj t ht) i hi1 hiM h
    have hq0:‖q 0‖≤x^E:=by
      have h1:=hcap.arcs σ t ht
      rw [mem_ball_iff_norm] at h1
      have h2:=(hround 0 h00).le i hi1 hiM
      have h3:=norm_pos_iff.2 (hden 0 (mem_ball_self one_pos))
      dsimp[q];rw [norm_div,div_le_iff₀ h3]
      nlinarith [Real.rpow_nonneg hx0.le E]
    have h4:=hE q hqd hq01 x hx0 hx3 hq0 s hs
    have h5:=norm_pos_iff.2 (hden s (half_sub hs))
    dsimp[q] at h4
    rw [norm_div,div_lt_iff₀ h5] at h4
    rw [hie];exact h4
  intro s hs
  refine ⟨(hdom s hs).1,(hdom s hs).2.1,(hdom s hs).2.2.1,
    (hdom s hs).2.2.2.1,(hdom s hs).2.2.2.2.1,(hdom s hs).2.2.2.2.2,
    fun σ t ht=>mem_ball_iff_norm.2 (harcs σ t ht s hs),?_⟩
  intro σ t ht
  have ht':t∈Icc ((j*n:ℕ):ℝ) ((j+2)*n:ℕ):=
    ⟨ht.1,ht.2.trans (by exact_mod_cast Nat.mul_le_mul_right n (by omega:j+1≤j+2))⟩
  have htn:t+n∈Icc (0:ℝ) ((N+2)*n:ℕ):=by
    refine ⟨by linarith [(hDj t ht').1,(Nat.cast_nonneg n:0≤(n:ℝ))],?_⟩
    have h1:=ht.2
    have h2:(j:ℝ)+1≤N+1:=by exact_mod_cast Nat.succ_le_succ hj
    push_cast at h1 ⊢;nlinarith
  have hcC:=hc.continuousOn.mono half_sub
  have hαC:=hα.continuousOn.mono half_sub
  have hYC:ContinuousOn (Y σ t) (ball 0 (1/2)):=(hY σ t (hDj t ht')).continuousOn.mono half_sub
  refine actual_persistent_capture_equation hd isOpen_ball (convex_ball _ _) h00 hcC hαC
    (n:=n) (fun a ha=>hαP a (half_sub ha))
    (U:=fun a=>ball (α a) (r a)) (g:=g)
    (fun a ha=>(hround a ha).diff.continuousOn) (fun a ha=>(hround a ha).inv)
    (fun a ha=>(hround a ha).fix)
    (fun a ha z hz=>not_mem_criticalValueSet_iff.2 fun i hi hin=>(hround a ha).avoid z hz i hi hin)
    (y₁:=Y σ t) (y₂:=Y σ (t+n))
    ((hY σ (t+n) htn).continuousOn.mono half_sub)
    (fun a ha=>(hRays a (half_sub ha)).back σ t (hDj t ht').1 htn.2)
    (Γ:=fun p=>α p.1+(clamp p.2:ℂ)*(Y σ t p.1-α p.1)) ?_ ?_
    (fun a ha=>by simp) (fun a ha=>by simp) (hcap.eqn σ t ht) s hs
  · have hf:MapsTo Prod.fst (ball (0:ℂ) (1/2) ×ˢ (univ:Set ℝ)) (ball 0 (1/2)):=fun p hp=>hp.1
    exact (hαC.comp continuousOn_fst hf).add ((continuous_ofReal.comp (continuous_clamp.comp continuous_snd)).continuousOn.mul
      ((hYC.comp continuousOn_fst hf).sub (hαC.comp continuousOn_fst hf)))
  · intro a ha t'
    have h1:=harcs σ t ht' a ha
    have hr:=(hround a ha).pos
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg (clamp_mem t').1]
    calc clamp t'*‖Y σ t a-α a‖ ≤ 1*‖Y σ t a-α a‖ := by gcongr;exact (clamp_mem t').2
      _ < x*r a := by rwa [one_mul]
      _ ≤ r a := by nlinarith

end GeneralMultibrot.UnboundedActualRoundCaptureSteps
