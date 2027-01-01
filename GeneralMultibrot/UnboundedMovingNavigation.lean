/- Genuine degree-general punctured conformal navigation. Every one of
all (d−1)-st roots is excluded, not only the root 1. Source Moving §14
(Kaarel Kurik, Apache 2.0), logarithmic acceleration in all puncture disks. -/
module
public import GeneralMultibrot.UnboundedFiniteOrbitEscapeArea
public import GeneralMultibrot.UnboundedActualParentCapMark
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedMovingNavigation
open GeneralMultibrot.UnboundedFiniteOrbitArea
open GeneralMultibrot.UnboundedParentLocalInverse GeneralMultibrot.UnboundedParameterChart
set_option maxHeartbeats 1800000

def Om (m:ℕ)(e:ℝ):Set ℂ:={μ|‖μ‖<1+e∧μ≠0∧μ^m≠1}

def IsStep (m:ℕ)(e r:ℝ)(φ:ℂ→ℂ)(s₁:ℂ):Prop:=
  ‖s₁‖≤1/2∧((DifferentiableOn ℂ φ (ball 0 1)∧MapsTo φ (ball 0 1) (Om m e))∨φ=fun s=>(r:ℂ)*s)

inductive Steps (m:ℕ)(e r:ℝ):ℕ→ℂ→Prop
  | zero : Steps m e r 0 0
  | succ {N:ℕ}{φ:ℂ→ℂ}{s₁:ℂ}:Steps m e r N (φ 0)→IsStep m e r φ s₁→Steps m e r (N+1) (φ s₁)

lemma Om_eq {m:ℕ}(hm:0<m)(e:ℝ):Om m e=ball 0 (1+e)\((insert 0 (Polynomial.nthRootsFinset m (1:ℂ)) :Finset ℂ):Set ℂ):=by
  classical
  ext w
  simp [Om,mem_ball_zero_iff,Polynomial.mem_nthRootsFinset hm,not_or]

lemma isOpen_Om {m:ℕ}(hm:0<m)(e:ℝ):IsOpen (Om m e):=by
  rw [Om_eq hm];exact isOpen_ball.sdiff (Finset.finite_toSet _).isClosed

lemma Steps.disk {m:ℕ}{e r:ℝ}{N:ℕ}{x y:ℂ}{ρ:ℝ}(h:Steps m e r N x)(hρ:0<ρ)(hb:ball x ρ⊆Om m e)
    (hy:‖y-x‖≤ρ/2):Steps m e r (N+1) y:=by
  have hρc:(ρ:ℂ)≠0:=by exact_mod_cast hρ.ne'
  have h1:IsStep m e r (fun s=>x+ρ*s) ((y-x)/ρ):=by
    refine ⟨?_,Or.inl ⟨by fun_prop,fun s hs=>hb ?_⟩⟩
    · rw [norm_div,norm_real,Real.norm_of_nonneg hρ.le,div_le_iff₀ hρ];linarith
    · rw [mem_ball_zero_iff] at hs
      rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hρ.le];nlinarith
  have h2:=Steps.succ (φ:=fun s=>x+ρ*s) (N:=N) (by simpa using h) h1
  have h3:x+ρ*((y-x)/ρ)=y:=by rw [mul_div_cancel₀ _ hρc];ring
  simpa only [h3] using h2

lemma Steps.initial {m:ℕ}{e r:ℝ}(hr:0<r){μ:ℂ}(h:‖μ‖≤r/2):Steps m e r 1 μ:=by
  have hrc:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  have h1:IsStep m e r (fun s=>(r:ℂ)*s) (μ/r):=by
    refine ⟨?_,Or.inr rfl⟩
    rw [norm_div,norm_real,Real.norm_of_nonneg hr.le,div_le_iff₀ hr];linarith
  have h2:=Steps.succ (φ:=fun s=>(r:ℂ)*s) (N:=0) (by simpa using Steps.zero) h1
  simpa only [mul_div_cancel₀ _ hrc] using h2

lemma exists_steps {m:ℕ}(hm:0<m){e r:ℝ}(he:0<e)(hr:0<r)(hr1:r≤1/2):∀μ∈Om m e,∃N,Steps m e r N μ:=by
  have hconn:IsPreconnected (Om m e):=by
    letI : DynamicsDegree:=⟨m+1,by omega⟩
    rw [Om_eq hm];exact (isConnected_ball_diff _ (by linarith)).isPreconnected
  set U:={μ∈Om m e|∃N,Steps m e r N μ}
  have hball:∀x∈Om m e,∃ρ>0,ball x ρ⊆Om m e:=fun x hx=>Metric.isOpen_iff.1 (isOpen_Om hm e) x hx
  have hUo:IsOpen U:=by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx,N,hN⟩
    obtain ⟨ρ,hρ,hb⟩:=hball x hx
    refine ⟨ρ/2,by positivity,fun y hy=>⟨hb (ball_subset_ball (by linarith) hy),N+1,hN.disk hρ hb ?_⟩⟩
    exact (mem_ball_iff_norm.1 hy).le
  have h0:((r/2:ℝ):ℂ)∈U:=by
    have hn:‖((r/2:ℝ):ℂ)‖=r/2:=by rw [norm_real,Real.norm_of_nonneg (by positivity)]
    refine ⟨⟨by rw [hn];linarith,by exact_mod_cast (by positivity:r/2≠0),?_⟩,1,Steps.initial hr hn.le⟩
    intro h
    have h':‖((r/2:ℝ):ℂ)‖=1:=Complex.norm_eq_one_of_pow_eq_one h hm.ne'
    rw [hn] at h';linarith
  have hcl:closure U∩Om m e⊆U:=by
    rintro x ⟨hxc,hx⟩
    obtain ⟨ρ,hρ,hb⟩:=hball x hx
    obtain ⟨y,⟨hy,N,hN⟩,hxy⟩:=Metric.mem_closure_iff.1 hxc (ρ/4) (by positivity)
    rw [dist_eq_norm] at hxy
    refine ⟨hx,N+1,hN.disk (ρ:=ρ/2) (by positivity) (fun z hz=>hb ?_) (by linarith)⟩
    rw [mem_ball_iff_norm] at hz ⊢
    have :=norm_add_le (z-y) (y-x)
    rw [sub_add_sub_cancel,norm_sub_rev y x] at this;linarith
  intro μ hμ
  exact (hconn.subset_of_closure_inter_subset hUo ⟨_,h0.1,h0⟩ hcl hμ).2

lemma steps_compact {m:ℕ}(hm:0<m){e r:ℝ}(he:0<e)(hr:0<r)(hr1:r≤1/2){S:Set ℂ}(hS:IsCompact S)(hSO:S⊆Om m e):
    ∃ N₀:ℕ,∀μ∈S,∃N≤N₀,Steps m e r N μ:=by
  refine hS.induction_on (p:=fun S=>∃N₀:ℕ,∀μ∈S,∃N≤N₀,Steps m e r N μ) ⟨0,fun μ h=>absurd h (notMem_empty _)⟩
    (fun s t hst ⟨N₀,h⟩=>⟨N₀,fun μ hμ=>h μ (hst hμ)⟩) (fun s t ⟨N₀,h⟩ ⟨N₁,h'⟩=>⟨max N₀ N₁,?_⟩) fun x hx=>?_
  · rintro μ (hμ|hμ)
    · obtain ⟨N,a,b⟩:=h μ hμ;exact ⟨N,a.trans (le_max_left _ _),b⟩
    · obtain ⟨N,a,b⟩:=h' μ hμ;exact ⟨N,a.trans (le_max_right _ _),b⟩
  · obtain ⟨N,hN⟩:=exists_steps hm he hr hr1 x (hSO hx)
    obtain ⟨ρ,hρ,hb⟩:=Metric.isOpen_iff.1 (isOpen_Om hm e) x (hSO hx)
    exact ⟨ball x (ρ/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (by positivity)),N+1,fun y hy=>
      ⟨N+1,le_rfl,hN.disk hρ hb (mem_ball_iff_norm.1 hy).le⟩⟩

/-- Logarithmic acceleration around each genuine inactive unit mark.
The constant is independent of periods, orders and target distance. -/
theorem number_of_steps {m:ℕ}(hm:0<m){e r:ℝ}(he:0<e)(hr:0<r)(hr1:r≤1/2):
    ∃ N₀:ℕ,∀δ L:ℝ,0<δ→1≤L→Real.log (1/δ)≤L→
    ∀ μ:ℂ,‖μ‖≤1+e/2→(∀ a:ℂ,a^m=1→δ/4≤‖μ-a‖)→
    ∃N:ℕ,(N:ℝ)≤N₀+3*Real.log L∧Steps m e r N μ:=by
  let c:=min (e/2) (min (1/4:ℝ) (1/(2*(m:ℝ))))
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hc:0<c:=lt_min (half_pos he) (lt_min (by norm_num) (by positivity))
  have hce:c≤e/2:=min_le_left _ _
  have hc1:c≤1/4:=(min_le_right _ _).trans (min_le_left _ _)
  have hcM:c≤1/(2*(m:ℝ)):=(min_le_right _ _).trans (min_le_right _ _)
  have sep:∀a b:ℂ,a^m=1→b^m=1→a≠b→2*c≤‖a-b‖:=by
    intro a b ha hb hab
    have haN:=Complex.norm_eq_one_of_pow_eq_one ha hm.ne'
    have hbN:=Complex.norm_eq_one_of_pow_eq_one hb hm.ne'
    have h:1/(m:ℝ)≤‖a-b‖:=by by_contra! h;exact hab (unit_roots_eq_of_close hm ha hb haN hbN h)
    exact (show 2*c≤1/(m:ℝ) by have h:=hcM;rw [show 1/(2*(m:ℝ))=(1/(m:ℝ))/2 by ring] at h;linarith).trans h
  set S:Set ℂ:={μ|‖μ‖≤1+e/2∧r/2≤‖μ‖∧∀a:ℂ,a^m=1→c/4≤‖μ-a‖}
  have hSclosed:IsClosed S:=by
    have hV:IsClosed {μ:ℂ|∀a:ℂ,a^m=1→c/4≤‖μ-a‖}:=by
      rw [show {μ:ℂ|∀a:ℂ,a^m=1→c/4≤‖μ-a‖}=⋂ a:{a:ℂ//a^m=1},{μ:ℂ|c/4≤‖μ-a.1‖} by ext μ;simp]
      exact isClosed_iInter fun a=>isClosed_le continuous_const (continuous_id.sub continuous_const).norm
    exact (isClosed_le continuous_norm continuous_const).inter ((isClosed_le continuous_const continuous_norm).inter hV)
  have hS:IsCompact S:=(isCompact_closedBall (0:ℂ) (1+e/2)).of_isClosed_subset hSclosed (fun μ hμ=>mem_closedBall_zero_iff.2 hμ.1)
  obtain ⟨N₀,hN₀⟩:=steps_compact hm he hr hr1 hS fun μ hμ=>by
    refine ⟨by linarith [hμ.1],fun h=>?_,fun h=>?_⟩
    · have hh:=hμ.2.1;rw [h,norm_zero] at hh;linarith
    · have hh:=hμ.2.2 μ h;rw [sub_self,norm_zero] at hh;linarith
  have hNearBase:∀μ a:ℂ,a^m=1→‖μ-a‖≤c/2→‖μ‖≤1+e/2∧r/2≤‖μ‖∧∀b:ℂ,b^m=1→b≠a→c/4≤‖μ-b‖:=by
    intro μ a ha hμ
    have haN:=Complex.norm_eq_one_of_pow_eq_one ha hm.ne'
    have h1:=norm_add_le a (μ-a)
    rw [show a+(μ-a)=μ by ring,haN] at h1
    have h2:=norm_sub_le μ (μ-a)
    rw [show μ-(μ-a)=a by ring,haN] at h2
    refine ⟨by linarith,by linarith,?_⟩
    intro b hb hne
    have h3:=sep a b ha hb (Ne.symm hne)
    have ht:=norm_sub_le (a-μ) (b-μ)
    rw [show a-μ-(b-μ)=a-b by ring,norm_sub_rev a μ,norm_sub_rev b μ] at ht
    linarith
  have hlog4:1≤Real.log 4:=by rw [Real.le_log_iff_exp_le (by norm_num)];linarith [Real.exp_one_lt_d9]
  have hnear:∀(n:ℕ)(μ a:ℂ),a^m=1→0<‖μ-a‖→‖μ-a‖≤c/2→Real.log (c/‖μ-a‖)≤(3/2)^n*Real.log 4→
      ∃N≤N₀+n,Steps m e r N μ:=fun n=>by
    induction n with
    |zero=>
      intro μ a ha h0 h1 h2
      have hB:=hNearBase μ a ha h1
      refine hN₀ μ ⟨hB.1,hB.2.1,fun b hb=>?_⟩
      by_cases hba:b=a
      · subst b;rw [pow_zero,one_mul,Real.log_le_log_iff (by positivity) (by norm_num),div_le_iff₀ h0] at h2;linarith
      · exact hB.2.2 b hb hba
    |succ n ih=>
      intro μ a ha h0 h1 h2
      rcases le_or_gt (c/4) ‖μ-a‖ with h3|h3
      · have hB:=hNearBase μ a ha h1
        have hC:∀b:ℂ,b^m=1→c/4≤‖μ-b‖:=by
          intro b hb
          by_cases hba:b=a
          · simpa [hba] using h3
          · exact hB.2.2 b hb hba
        obtain ⟨N,hn,ht⟩:=hN₀ μ ⟨hB.1,hB.2.1,hC⟩
        exact ⟨N,by omega,ht⟩
      set D:=Real.log (c/‖μ-a‖)
      have hDe:D=Real.log c-Real.log ‖μ-a‖:=Real.log_div hc.ne' h0.ne'
      have hD4:Real.log 4<D:=by apply Real.log_lt_log (by norm_num);rw [lt_div_iff₀ h0];linarith
      set ℓ:ℂ:=log (μ-a)+(D/3:ℝ) with hℓ
      have hμa:μ-a≠0:=norm_pos_iff.1 h0
      set φ:ℂ→ℂ:=fun s=>a+exp (ℓ+(2*D/3:ℝ)*s)
      have hφn:∀s,‖φ s-a‖=c*Real.exp (2*D/3*(s.re-1)):=fun s=>by
        simp only [φ,add_sub_cancel_left,norm_exp]
        have : (ℓ+(2*D/3:ℝ)*s).re=Real.log c+2*D/3*(s.re-1):=by rw [add_re,re_ofReal_mul,hℓ,add_re,log_re,ofReal_re];linarith
        rw [this,Real.exp_add,Real.exp_log hc]
      have hφ0:‖φ 0-a‖=c*Real.exp (-(2*D/3)):=by rw [hφn];simp
      have hs1:φ (-(1/2))=μ:=by
        have :(ℓ+(2*D/3:ℝ)*(-(1/2):ℂ))=log (μ-a):=by rw [hℓ];push_cast;ring
        simp only [φ,this,exp_log hμa];ring
      have hst:IsStep m e r φ (-(1/2)):=by
        refine ⟨by rw [norm_neg];norm_num,Or.inl ⟨by simp only [φ];fun_prop,fun s hs=>?_⟩⟩
        have h4:s.re<1:=(le_abs_self _).trans_lt ((abs_re_le_norm s).trans_lt (mem_ball_zero_iff.1 hs))
        have h5:‖φ s-a‖<c:=by
          rw [hφn]
          have :Real.exp (2*D/3*(s.re-1))<1:=by rw [Real.exp_lt_one_iff];nlinarith
          nlinarith
        have h6:φ s≠a:=by
          intro h
          have hh:exp (ℓ+(2*D/3:ℝ)*s)=0:=by dsimp [φ] at h;linear_combination h
          exact exp_ne_zero _ hh
        have haN:=Complex.norm_eq_one_of_pow_eq_one ha hm.ne'
        have h7:‖φ s‖≤1+‖φ s-a‖:=by
          have hh:=norm_add_le a (φ s-a);rw [show a+(φ s-a)=φ s by ring,haN] at hh;exact hh
        change ‖φ s‖<1+e∧φ s≠0∧(φ s)^m≠1
        refine ⟨by linarith,fun h=>?_,fun h=>?_⟩
        · rw [h,zero_sub,norm_neg,haN] at h5;linarith
        · have hSep:=sep a (φ s) ha h h6.symm;rw [norm_sub_rev] at hSep;linarith
      have hh:Real.exp (-(2*D/3))≤1/2:=by
        rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have h5:Real.log 2≤2*D/3:=by
          have :Real.log 4=2*Real.log 2:=by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
          have :=Real.log_pos (show (1:ℝ)<2 by norm_num);linarith
        have :=(Real.log_le_iff_le_exp (by norm_num)).1 h5;norm_num;linarith
      obtain ⟨N,hN,hStep⟩:=ih (φ 0) a ha (by rw [hφ0];positivity) (by rw [hφ0];nlinarith) (by
        rw [hφ0,←div_div,div_self hc.ne',one_div,Real.log_inv,Real.log_exp,neg_neg]
        rw [pow_succ] at h2;linarith)
      exact ⟨N+1,by omega,hs1 ▸ hStep.succ hst⟩
  refine ⟨N₀+2,fun δ L hδ hL hδL μ hμ hμδ=>?_⟩
  have hlL:0≤Real.log L:=Real.log_nonneg hL
  push_cast
  rcases le_or_gt ‖μ‖ (r/2) with h1|h1
  · exact ⟨1,by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) N₀],Steps.initial hr h1⟩
  by_cases h3:∀a:ℂ,a^m=1→c/4≤‖μ-a‖
  · obtain ⟨N,a,b⟩:=hN₀ μ ⟨hμ,h1.le,h3⟩
    have : (N:ℝ)≤N₀:=by exact_mod_cast a
    exact ⟨N,by linarith,b⟩
  push Not at h3
  obtain ⟨a,ha,h3⟩:=h3
  have hμa:=hμδ a ha
  have h0:0<‖μ-a‖:=by linarith
  set n:=⌈3*Real.log L⌉₊
  have hn1:(n:ℝ)<3*Real.log L+1:=Nat.ceil_lt_add_one (by positivity)
  obtain ⟨N,hN,hStep⟩:=hnear n μ a ha h0 (by linarith) (by
    have h4:Real.log (c/‖μ-a‖)≤Real.log (1/δ):=by
      apply Real.log_le_log (by positivity);rw [div_le_div_iff₀ h0 hδ];nlinarith
    have h5:L≤(3/2)^n:=by
      have h6:(1:ℝ)/3≤Real.log (3/2):=by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have h7:Real.exp (1/3)^3≤(3/2)^3:=by rw [←Real.exp_nat_mul];norm_num;linarith [Real.exp_one_lt_d9]
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h7
      rw [←Real.log_le_log_iff (by linarith) (by positivity),Real.log_pow]
      have :=Nat.le_ceil (3*Real.log L);nlinarith
    exact (h4.trans hδL).trans (h5.trans (le_mul_of_one_le_right (by positivity) hlog4)))
  have : (N:ℝ)≤N₀+n:=by exact_mod_cast hN
  exact ⟨N,by linarith,hStep⟩

end GeneralMultibrot.UnboundedMovingNavigation
