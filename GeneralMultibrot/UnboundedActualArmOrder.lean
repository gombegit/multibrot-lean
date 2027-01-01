/-
Transfer of clockwise/counterclockwise physical arm ordering to the
actual cusp ends of a based universal disk. Adapted from Kurik,
MLC/ArcOrder.lean L1067ff, pinned commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0. No quadratic input: the physical return fan and actual
distinct puncture cusp ends are explicit.
-/
module
public import GeneralMultibrot.ActualCyclicArmFan
public import GeneralMultibrot.UnboundedPunctureCharts

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ArcOrder GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPunctureCharts (lift_eq)
namespace GeneralMultibrot.UnboundedActualArmOrder
set_option maxHeartbeats 1800000

/-- Actual based lifts of the ordered arms have the same positive
cyclic order at their distinct unit-circle cusp ends. Their deck
normalizations are fixed by convergence to the same based 0. -/
theorem actual_based_arm_ends_order {F:ℂ→ℂ} {v:ℂ} {k:ℕ} {ν ν':ℤ}
    {a R:ℤ→ℝ→ℂ} (P:Fan F v k ν a R)
    (hν:(k:ℤ)∣ν*ν'-1)
    {X:Set ℂ} {Q:ℂ→ℂ} (hQ:Univ X Q) (hQ0:Q 0=v)
    {p:ℤ→ℝ→ℂ} {η:ℤ→ℂ}
    (hpc:∀r,Continuous (p r))
    (hpn:∀r s,‖p r s‖<1)
    (hpQ:∀r s,Q (p r s)=a (r*ν') s)
    (hpl:∀r,Tendsto (p r) atBot (𝓝 0))
    (hpt:∀r,Tendsto (p r) atTop (𝓝 (η r)))
    (hη:∀r,‖η r‖=1)
    (hηne:∀r,η r≠η (r+1))
    (hdis:∀r s t,a (r*ν') s≠a ((r+1)*ν') t):
    ∃ t:ℤ→ℝ,StrictMono t ∧ (∀r,t (r+k)=t r+2*Real.pi) ∧
      ∀r,η r=exp ((t r:ℂ)*I):=by
  obtain ⟨U,r₀,hUl,hUp,hUR⟩:=P.alternate hν
  have hp0:∀r s,p r s≠0:=fun r s h=>P.a_ne _ _ (by rw [←hpQ,h,hQ0])
  obtain ⟨V,hVo,hV0,hVi⟩:=hQ.inj_near (u:=0) (by simp)
  have hQa:AnalyticAt ℂ Q 0:=hQ.diff.analyticAt (ball_mem_nhds _ one_pos)
  have hQ':deriv Q 0≠0:=hQ.deriv_ne _ (mem_ball_self one_pos)
  obtain ⟨ρ,G,hG⟩:=exists_logForm hQa hQ0 hQa.differentiableAt.hasDerivAt hQ'
  have h1:∀r,∃ κ,IsLog 0 (p r) κ ∧ ∀ᶠ s in atBot,U r s=G (κ s):=fun r=>by
    obtain ⟨κ,hκ⟩:=exists_isLog (hpc r) (hp0 r) (hpl r)
    obtain ⟨n,hn⟩:=hG.adjust hκ.arc (g':=U r) (hUl r).arc.cont fun s=>by
      rw [hκ.eq,(hUl r).eq,sub_zero,zero_add,hpQ]
    refine ⟨_,hκ.add (-n),hn.mono fun s hs=>?_⟩
    rw [hG.add,hs]
    push_cast
    ring
  choose κ hκ hκU using h1
  have hκe:∀r s,exp (κ r s)=p r s:=fun r s=>by rw [(hκ r).eq,sub_zero]
  have hκd:∀r,Dis (κ r) (κ (r+1)):=fun r s t h=>hdis r s t (by rw [←hpQ,←hpQ,←hκe,←hκe,h])
  have hUd:∀r,Dis (U r) (U (r+1)):=fun r s t h=>hdis r s t (by
    have h' := congrArg exp h
    rwa [(hUl r).eq,(hUl (r+1)).eq,sub_left_inj] at h')
  have hUb:∀r,Below (U r) (U (r+1)):=fun r=>by
    have h2:=(hUR (r+1)).1
    rw [←add_assoc] at h2
    exact (hUR r).2.trans (hUl r).arc (P.R_arc _) (hUl _).arc (P.dis_log (hUl r) _).symm (P.dis_log (hUl _) _) h2
  have hκb:∀r,Below (κ r) (κ (r+1)):=fun r=>by
    rcases below_or (hκ r).arc (hκ (r+1)).arc (hκd r) with h|h
    · exact h
    · exact absurd (h.map (hκ _).arc (hκ _).arc (hUl _).arc (hUl _).arc (hκd r).symm hG.near (hκU _) (hκU _))
        ((hUb r).not (hUl _).arc (hUl _).arc (hUd r))
  have h2:∀r,∃ t:ℝ,η r=exp ((t:ℂ)*I) ∧ Tendsto (κ r) atTop (𝓝 ((t:ℂ)*I)):=fun r=>by
    have hη0:η r≠0:=fun h=>by
      have:=hη r
      rw [h,norm_zero] at this
      exact zero_ne_one this
    obtain ⟨l,hl,h3⟩:=log_tendsto (hκ r).arc.cont hη0 ((hpt r).congr fun s=>(hκe r s).symm)
    have h4:l.re=0:=by
      have:=congrArg norm hl
      rwa [hη,norm_exp,Real.exp_eq_one_iff] at this
    have h5:l=(l.im:ℂ)*I:=Complex.ext (by simp [h4]) (by simp)
    exact ⟨l.im,by rw [←h5,hl],by rw [←h5];exact h3⟩
  choose t ht hκt using h2
  have hneg:∀r s,(κ r s).re<0:=fun r s=>by
    have := hpn r s
    rwa [←hκe,norm_exp,Real.exp_lt_one_iff] at this
  have hre:∀r s r',∀ᶠ u in atTop,(κ r s).re<(κ r' u).re:=fun r s r'=>by
    have h3:=(continuous_re.tendsto _).comp (hκt r')
    exact h3.eventually_const_lt (by simpa using hneg r s)
  have him:∀r,Tendsto (fun s=>(κ r s).im) atTop (𝓝 (t r)):=fun r=>by
    have h3:=(continuous_im.tendsto _).comp (hκt r)
    rwa [show ((t r:ℂ)*I).im=t r by simp] at h3
  refine ⟨t,strictMono_int_of_lt_succ fun r=>lt_of_le_of_ne ?_ (fun h=>hηne r (by rw [ht r,h,←ht (r+1)])),fun r=>?_,ht⟩
  · refine (hκb r).le_end (hκ _).arc (hκ _).arc (hκd r) (fun s=>?_) (him _) (him _)
    filter_upwards [hre r s r,hre (r+1) s r,hre r s (r+1),hre (r+1) s (r+1)] with u a1 a2 a3 a4 using ⟨a1,a2,a3,a4⟩
  · have e:a ((r+k)*ν')=a (r*ν'):=P.a_per' ⟨ν',by ring⟩
    have hQe:∀s,Q (p (r+k) s)=Q (p r s):=fun s=>by rw [hpQ,hpQ,e]
    obtain ⟨s₀,a1,a2⟩:=(((hpl (r+k)).eventually (hVo.mem_nhds hV0)).and ((hpl r).eventually (hVo.mem_nhds hV0))).exists
    have h3:p (r+k)=p r:=funext fun s=>lift_eq isPreconnected_univ (hpc _).continuousOn (hpc _).continuousOn
      (fun s _=>hQ.inj_near (hpn _ s)) (fun s _=>hQe s) (mem_univ s₀) (hVi a1 a2 (hQe s₀)) s (mem_univ s)
    obtain ⟨n,hn⟩:=(hκ r).unique (h3 ▸ hκ (r+k))
    have h4:n=1:=by
      obtain ⟨s,b1,b2⟩:=((hκU r).and (hκU (r+k))).exists
      rw [hn,hG.add,←b1,hUp] at b2
      have h5:=congrArg Complex.im b2
      simp only [add_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_one,mul_zero,add_zero,add_right_inj] at h5
      have h6:2*Real.pi*((n:ℝ)-1)=0:=by linarith
      have h7:=(mul_eq_zero.1 h6).resolve_left Real.two_pi_pos.ne'
      have h8:(n:ℝ)=1:=by linarith
      exact_mod_cast h8
    refine tendsto_nhds_unique (him (r+k)) (((him r).add_const (2*Real.pi)).congr fun s=>?_)
    rw [hn,h4]
    simp

end GeneralMultibrot.UnboundedActualArmOrder
