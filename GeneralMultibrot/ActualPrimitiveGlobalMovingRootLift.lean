/- Full moving root lift, including the ramification point. The
continuity proof at zero is the literal modulus identity, not a
general extension theorem for punctured surfaces. -/
module
public import GeneralMultibrot.PolynomialCovering

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
namespace GeneralMultibrot.ActualPrimitiveGlobalMovingRootLift
set_option autoImplicit false
set_option maxHeartbeats 5000000
local notation "I" => Icc (0:ℝ) 1

theorem actual_full_moving_root_lift {d:ℕ}(hd:0<d)
    {a b:ℝ→ℂ}(ha:ContinuousOn a I)(hb:ContinuousOn b I)
    {H:(ℝ × ℂ) → ℂ}(hH:ContinuousOn H (I×ˢuniv))
    (hHi:∀t∈I,Injective (fun z=>H (t,z)))
    (hMark:∀t∈I,H (t,a t)=b t)
    {J:ℂ→ℂ}(hJ:Continuous J)(hJ0:J 0=0)
    (hInit:∀z,criticalIter d (b 0) (J z)=H (0,criticalIter d (a 0) z)):
    ∃R:(ℝ × ℂ) → ℂ,ContinuousOn R (I×ˢuniv)∧
      (∀t∈I,R (t,0)=0)∧
      (∀t∈I,∀z,criticalIter d (b t) (R (t,z))=H (t,criticalIter d (a t) z))∧
      (∀z,R (0,z)=J z):=by
  let A:=({0}:Set ℂ)ᶜ
  let D:=I×ˢ(univ:Set ℂ)
  let D':=I×ˢA
  let g:(ℝ × ℂ) → ℂ:=fun q=>H (q.1,criticalIter d (a q.1) q.2)
  let B:(ℝ × ℂ) → ℂ:=fun q=>b q.1
  have hP:ContinuousOn (fun q : ℝ × ℂ =>criticalIter d (a q.1) q.2) D:=by
    unfold criticalIter
    exact (continuousOn_snd.pow d).add (ha.comp continuousOn_fst (fun q hq=>hq.1))
  have hg:ContinuousOn g D:=hH.comp (continuousOn_fst.prodMk hP)
    (fun q hq=>⟨hq.1,mem_univ _⟩)
  have hB:ContinuousOn B D:=hb.comp continuousOn_fst (fun q hq=>hq.1)
  have havoid(q:ℝ × ℂ)(hq:q∈D'):g q≠B q:=by
    intro he
    have hF:criticalIter d (a q.1) q.2=a q.1:=hHi q.1 hq.1
      (he.trans (hMark q.1 hq.1).symm)
    have hPow:q.2^d=0:=by simpa[criticalIter] using hF
    exact hq.2 ((pow_eq_zero_iff hd.ne').1 hPow)
  have hs:D'⊆D:=prod_mono subset_rfl (subset_univ _)
  obtain ⟨Q,hQc,hQ,hQ0⟩:=lift_moving_parameter hd
    (hB.mono hs) (hg.mono hs) havoid hJ.continuousOn
    (fun z hz=>hInit z)
  let R:(ℝ × ℂ) → ℂ:=fun q=>if q.2=0 then 0 else Q q
  have hR0(t:ℝ):R (t,0)=0:=by simp[R]
  have hEq(q:ℝ × ℂ)(hq:q∈D):criticalIter d (B q) (R q)=g q:=by
    by_cases he:q.2=0
    · simp only[R,he,if_pos]
      dsimp[g,B,criticalIter]
      rw[he,zero_pow hd.ne',zero_add]
      simpa only [zero_add] using (hMark q.1 hq.1).symm
    · rw[show R q=Q q from if_neg he]
      exact hQ q ⟨hq.1,he⟩
  have hNorm(q:ℝ × ℂ)(hq:q∈D):‖R q‖^d=‖g q-B q‖:=by
    rw[←norm_pow]
    congr 1
    exact eq_sub_of_add_eq (hEq q hq)
  have hRc:ContinuousOn R D:=by
    intro q hq
    by_cases he:q.2=0
    · have hRq:R q=0:=if_pos he
      have heq:g q=B q:=by
        dsimp[g,B,criticalIter]
        rw[he,zero_pow hd.ne',zero_add]
        exact hMark q.1 hq.1
      change Tendsto R (𝓝[D] q) (𝓝 (R q))
      rw[hRq]
      apply Metric.tendsto_nhds.2
      intro ε hε
      have hT:Tendsto (fun x=>g x-B x) (𝓝[D] q) (𝓝 0):=by
        have hC := (hg q hq).sub (hB q hq)
        change Tendsto (fun x => g x-B x) (𝓝[D] q) (𝓝 (g q-B q)) at hC
        rwa[heq,sub_self] at hC
      filter_upwards[hT.eventually (ball_mem_nhds 0 (pow_pos hε d)),self_mem_nhdsWithin] with x hx hxD
      have hN:‖g x-B x‖<ε^d:=mem_ball_zero_iff.1 hx
      rw[←hNorm x hxD] at hN
      exact mem_ball_zero_iff.2 ((pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hd.ne').1 hN)
    · have hN:{x:ℝ × ℂ|x.2≠0}∈𝓝 q:=
        ((isClosed_singleton.isOpen_compl).preimage continuous_snd).mem_nhds he
      have hF:𝓝[D'] q=𝓝[D] q:=by
        rw[show D'=D∩{x:ℝ × ℂ|x.2≠0} by ext x;simp[D,D',A]]
        exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hN)
      have hT:Tendsto Q (𝓝[D] q) (𝓝 (Q q)):=by rw[←hF];exact hQc q ⟨hq.1,he⟩
      have hRq:R q=Q q:=if_neg he
      rw[show ContinuousWithinAt R D q↔Tendsto R (𝓝[D] q) (𝓝 (R q)) from Iff.rfl,hRq]
      apply hT.congr'
      filter_upwards[nhdsWithin_le_nhds hN] with x hx
      exact (if_neg hx).symm
  refine ⟨R,hRc,fun t ht=>hR0 t,fun t ht z=>hEq (t,z) ⟨ht,mem_univ _⟩,?_⟩
  intro z
  by_cases he:z=0
  · subst z;rw[hR0,hJ0]
  · exact (if_neg he).trans (hQ0 z he)

/-- Simultaneous lifts of the inverse ambient motion supply an actual
joint continuous inverse. No invariance-of-domain premise is used. -/
theorem actual_global_moving_root_homeomorphisms {d:ℕ}(hd:0<d)
    {a b:ℝ→ℂ}(ha:ContinuousOn a I)(hb:ContinuousOn b I)
    {H L:(ℝ × ℂ) → ℂ}(hH:ContinuousOn H (I×ˢuniv))(hL:ContinuousOn L (I×ˢuniv))
    (hLeft:∀t∈I,∀z,L (t,H (t,z))=z)
    (hRight:∀t∈I,∀z,H (t,L (t,z))=z)
    (hMark:∀t∈I,H (t,a t)=b t)
    {J J':ℂ→ℂ}(hJ:Continuous J)(hJ':Continuous J')
    (hJ0:J 0=0)(hJ'0:J' 0=0)
    (hJL:∀z,J' (J z)=z)(hJR:∀z,J (J' z)=z)
    (hInit:∀z,criticalIter d (b 0) (J z)=H (0,criticalIter d (a 0) z)):
    ∃R S:(ℝ × ℂ) → ℂ,ContinuousOn R (I×ˢuniv)∧ContinuousOn S (I×ˢuniv)∧
      (∀t∈I,R (t,0)=0)∧
      (∀t∈I,S (t,0)=0)∧
      (∀t∈I,∀z,criticalIter d (b t) (R (t,z))=H (t,criticalIter d (a t) z))∧
      (∀t∈I,∀z,criticalIter d (a t) (S (t,z))=L (t,criticalIter d (b t) z))∧
      (∀t∈I,∀z,S (t,R (t,z))=z)∧
      (∀t∈I,∀z,R (t,S (t,z))=z)∧
      (∀z,R (0,z)=J z)∧(∀z,S (0,z)=J' z):=by
  have hHi:∀t∈I,Injective (fun z=>H (t,z)):=by
    intro t ht x y h
    exact (hLeft t ht x).symm.trans ((congrArg (fun w=>L (t,w)) h).trans (hLeft t ht y))
  have hLi:∀t∈I,Injective (fun z=>L (t,z)):=by
    intro t ht x y h
    exact (hRight t ht x).symm.trans ((congrArg (fun w=>H (t,w)) h).trans (hRight t ht y))
  have hMark':∀t∈I,L (t,b t)=a t:=by
    intro t ht;rw[←hMark t ht,hLeft t ht]
  have hInit':∀z,criticalIter d (a 0) (J' z)=L (0,criticalIter d (b 0) z):=by
    intro z
    have h:=hInit (J' z)
    rw[hJR] at h
    rw[h,hLeft 0 (by simp)]
  obtain ⟨R,hRc,hR0,hRE,hRs⟩:=actual_full_moving_root_lift hd ha hb hH hHi hMark hJ hJ0 hInit
  obtain ⟨S,hSc,hS0,hSE,hSs⟩:=actual_full_moving_root_lift hd hb ha hL hLi hMark' hJ' hJ'0 hInit'
  have hCompLeft(z:ℂ):ContinuousOn (fun t=>S (t,R (t,z))) I:=
    hSc.comp (continuousOn_id.prodMk (hRc.comp (by fun_prop) (fun t ht=>⟨ht,mem_univ _⟩)))
      (fun t ht=>⟨ht,mem_univ _⟩)
  have hCompRight(z:ℂ):ContinuousOn (fun t=>R (t,S (t,z))) I:=
    hRc.comp (continuousOn_id.prodMk (hSc.comp (by fun_prop) (fun t ht=>⟨ht,mem_univ _⟩)))
      (fun t ht=>⟨ht,mem_univ _⟩)
  have h0I:(0:ℝ)∈I:=by simp
  have hLft:∀t∈I,∀z,S (t,R (t,z))=z:=by
    intro t ht z
    by_cases hz:z=0
    · rw[hz,hR0 t ht,hS0 t ht]
    have hEq:∀u∈I,criticalIter d (a u) (S (u,R (u,z)))=criticalIter d (a u) z:=by
      intro u hu;rw[hSE u hu,hRE u hu,hLeft u hu]
    have hAvoid:∀u∈I,criticalIter d (a u) z≠a u:=by
      intro u hu h
      have hzpow:z^d=0:=by simpa[criticalIter] using h
      exact hz ((pow_eq_zero_iff hd.ne').1 hzpow)
    have hstart:S (0,R (0,z))=z:=by rw[hRs,hSs,hJL]
    exact moving_parameter_roots_eqOn hd isPreconnected_Icc (hCompLeft z) continuousOn_const
      hEq (fun u hu=>rfl) hAvoid h0I hstart ht
  have hRgt:∀t∈I,∀z,R (t,S (t,z))=z:=by
    intro t ht z
    by_cases hz:z=0
    · rw[hz,hS0 t ht,hR0 t ht]
    have hEq:∀u∈I,criticalIter d (b u) (R (u,S (u,z)))=criticalIter d (b u) z:=by
      intro u hu;rw[hRE u hu,hSE u hu,hRight u hu]
    have hAvoid:∀u∈I,criticalIter d (b u) z≠b u:=by
      intro u hu h
      have hzpow:z^d=0:=by simpa[criticalIter] using h
      exact hz ((pow_eq_zero_iff hd.ne').1 hzpow)
    have hstart:R (0,S (0,z))=z:=by rw[hSs,hRs,hJR]
    exact moving_parameter_roots_eqOn hd isPreconnected_Icc (hCompRight z) continuousOn_const
      hEq (fun u hu=>rfl) hAvoid h0I hstart ht
  exact ⟨R,S,hRc,hSc,hR0,hS0,hRE,hSE,hLft,hRgt,hRs,hSs⟩

/-- Actual marked root uniqueness along the *entire* homotopy,
including a marked orbit point which may itself be the ramification point. -/
theorem actual_global_root_preserves_mark {d:ℕ}(hd:0<d){b:ℝ→ℂ}
    {g:(ℝ × ℂ) → ℂ}{R:(ℝ × ℂ) → ℂ}{z:ℂ}
    (hR:ContinuousOn R (I×ˢuniv))(hR0:∀t∈I,R (t,0)=0)
    (hE:∀t∈I,criticalIter d (b t) (R (t,z))=g (t,z))
    {w:ℝ→ℂ}(hw:ContinuousOn w I)
    (hW:∀t∈I,criticalIter d (b t) (w t)=g (t,z))
    (hW0:R (0,z)=w 0)
    (hCases:(z=0∧∀t∈I,w t=0)∨(∀t∈I,w t≠0)):
    ∀t∈I,R (t,z)=w t:=by
  rcases hCases with ⟨hz,hzero⟩|hne
  · intro t ht;rw[hz,hR0 t ht,hzero t ht]
  have hAvoid:∀t∈I,g (t,z)≠b t:=by
    intro t ht he
    have hPow:(w t)^d=0:=by
      have hh:criticalIter d (b t) (w t)=b t:=(hW t ht).trans he
      simpa[criticalIter] using hh
    exact hne t ht ((pow_eq_zero_iff hd.ne').1 hPow)
  exact moving_parameter_roots_eqOn hd isPreconnected_Icc
    (hR.comp (by fun_prop) (fun t ht=>⟨ht,mem_univ _⟩)) hw hE hW hAvoid (by simp) hW0

end GeneralMultibrot.ActualPrimitiveGlobalMovingRootLift
