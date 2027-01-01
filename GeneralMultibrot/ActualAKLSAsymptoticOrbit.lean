/- A bounded orbit with vanishing successive Euclidean steps must
cluster only at actual fixed points. If every such fixed point is
repelling, the orbit has to hit one; otherwise the first-exit
argument produces a second fixed point in an isolating annulus. -/
module
public import GeneralMultibrot.SatellitePhysicalMovingTails
public import GeneralMultibrot.RationalRayLanding

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.SatellitePhysicalMovingTails
namespace GeneralMultibrot.ActualAKLSAsymptoticOrbit
set_option maxHeartbeats 2300000

lemma actual_orbit_subsequence_fixed_of_steps {F:ℂ→ℂ}(hF:Continuous F)
    {x:ℕ→ℂ}(hStep:∀j,x (j+1)=F (x j))
    (hSmall:Tendsto (fun j=>dist (x (j+1)) (x j)) atTop (𝓝 0))
    {s:ℕ→ℕ}(hs:Tendsto s atTop atTop){p:ℂ}
    (hp:Tendsto (fun j=>x (s j)) atTop (𝓝 p)):F p=p:=by
  have hF':Tendsto (fun j=>x (s j+1)) atTop (𝓝 (F p)):=by
    simpa only [hStep,Function.comp_def] using (hF.continuousAt.tendsto.comp hp)
  have hD:=hF'.dist hp
  have hD':dist (F p) p=0:=tendsto_nhds_unique hD (hSmall.comp hs)
  exact dist_eq_zero.1 hD'

/-- The actual polynomial iterate has only repelling fixed points,
so there is no nonfixed compact orbit of vanishing successive step. -/
theorem actual_repelling_return_no_asymptotic_orbit {d n:ℕ}(hd:2≤d)(hn:0<n)
    {c:ℂ}(hRep:∀p:ℂ,(criticalIter d c)^[n] p=p→1<‖deriv (criticalIter d c)^[n] p‖)
    {x:ℕ→ℂ}{K:Set ℂ}(hK:IsCompact K)(hx:∀j,x j∈K)
    (hStep:∀j,x (j+1)=(criticalIter d c)^[n] (x j))
    (hNo:∀j,(criticalIter d c)^[n] (x j)≠x j)
    (hSmall:Tendsto (fun j=>dist (x (j+1)) (x j)) atTop (𝓝 0)):False:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  have hF:Continuous F:=(show Continuous (criticalIter d c) by fun_prop [criticalIter]).iterate n
  obtain ⟨p,hp,s,hs,hLim⟩:=hK.tendsto_subseq hx
  have hpFix:F p=p:=actual_orbit_subsequence_fixed_of_steps hF hStep hSmall hs.tendsto_atTop hLim
  let Z:={z:ℂ|F z=z}
  have hZ:Z.Finite:=RationalRayLanding.finite_fixed_iterate hd c hn
  have hpZ:p∈Z:=hpFix
  have hZc:(Z\{p}).Finite:=hZ.subset sdiff_subset
  obtain ⟨ρ,hρ,hρclear⟩:=Metric.mem_nhds_iff.1
    (hZc.isClosed.isOpen_compl.mem_nhds (show p∈(Z\{p})ᶜ by simp))
  obtain ⟨σ,hσ,lam,hLam,hExp,_⟩:=repel (d:=d) (N:=n) hpFix (hRep p hpFix)
  let r:=min σ ρ/4
  have hr:0<r:=by dsimp [r];positivity
  have hrσ:r<σ:=by dsimp [r];linarith [min_le_left σ ρ]
  have hrρ:2*r<ρ:=by dsimp [r];linarith [min_le_right σ ρ]
  have hExpand(z:ℂ)(hz:dist z p<r):lam*dist z p≤dist (F z) p:=by
    have hzz:z∈ball p σ:=mem_ball.2 (hz.trans hrσ)
    have hpp:p∈ball p σ:=mem_ball_self hσ
    have h:=hExp c (by simp [hσ]) z hzz p hpp
    change lam*‖z-p‖≤‖F z-F p‖ at h
    rw [hpFix] at h
    simpa only [dist_eq_norm] using h
  have hNF(j:ℕ):x j≠p:=fun h=>hNo j (by change F (x j)=x j;rw [h,hpFix])
  have hExit(j:ℕ)(hj:dist (x j) p<r):∃k:ℕ,r≤dist (x (j+k)) p:=by
    by_contra! hStay
    have hGrow(k:ℕ):lam^k*dist (x j) p≤dist (x (j+k)) p:=by
      induction k with
      | zero=>simp
      | succ k ih=>
        have h:=hExpand (x (j+k)) (hStay k)
        change lam*dist (x (j+k)) p≤dist ((criticalIter d c)^[n] (x (j+k))) p at h
        rw [←hStep] at h
        rw [Nat.add_succ,pow_succ]
        calc _=lam*(lam^k*dist (x j) p):=by ring
             _≤lam*dist (x (j+k)) p:=mul_le_mul_of_nonneg_left ih (by linarith)
             _≤_:=h
    have hdist:0<dist (x j) p:=dist_pos.2 (hNF j)
    obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt (r/dist (x j) p) hLam
    have hm':r<lam^m*dist (x j) p:=(div_lt_iff₀ hdist).1 hm
    exact (not_lt_of_ge (hGrow m)) ((hStay m).trans hm')
  have hSmall':∀ᶠ j in atTop,dist (x (j+1)) (x j)<r:=hSmall.eventually_lt_const hr
  obtain ⟨N,hN⟩:=eventually_atTop.1 hSmall'
  have hFreq:∃ᶠ j in atTop,r≤dist (x j) p∧dist (x j) p≤2*r:=by
    rw [frequently_atTop]
    intro M
    have H:=hLim.eventually (ball_mem_nhds p hr)
    have H':∀ᶠ i in atTop,max M N≤s i:=hs.tendsto_atTop.eventually (eventually_ge_atTop _)
    obtain ⟨i,hi,hi'⟩:=(H.and H').exists
    let j:=s i
    have hj:dist (x j) p<r:=hi
    let m:=Nat.find (hExit j hj)
    have hm:r≤dist (x (j+m)) p:=Nat.find_spec (hExit j hj)
    have hm0:0<m:=by
      by_contra! h
      have he:m=0:=by omega
      exact not_lt_of_ge (by simpa [he] using hm) hj
    have hPrev:dist (x (j+(m-1))) p<r:=by
      by_contra! h
      exact (not_le_of_gt (show m-1<m by omega)) (Nat.find_min' (hExit j hj) h)
    have hPrevN:N≤j+(m-1):=by
      have hle:= (le_max_right M N).trans hi'
      dsimp [j]
      omega
    have hS:=hN _ hPrevN
    have he:j+(m-1)+1=j+m:=by omega
    rw [he] at hS
    have hD:=dist_triangle (x (j+m)) (x (j+(m-1))) p
    refine ⟨j+m,?_,hm,by linarith⟩
    have hle: M≤j:=(le_max_left M N).trans hi'
    omega
  obtain ⟨v,hv,hvA⟩:=exists_seq_forall_of_frequently hFreq
  let A:=K∩{z:ℂ|r≤dist z p∧dist z p≤2*r}
  have hAclosed:IsClosed {z:ℂ|r≤dist z p∧dist z p≤2*r}:=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
    (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  obtain ⟨q,hq,t,ht,hQ⟩:=(hK.inter_right hAclosed).tendsto_subseq
    (x:=fun j=>x (v j)) (fun j=>⟨hx _,hvA j⟩)
  have hqFix:F q=q:=actual_orbit_subsequence_fixed_of_steps hF hStep hSmall
    (hv.comp ht.tendsto_atTop) hQ
  have hqp:q≠p:=fun e=>by
    have hq':r≤dist q p:=hq.2.1
    rw [e,dist_self] at hq'
    exact (not_le_of_gt hr) hq'
  have hqρ:q∈ball p ρ:=mem_ball.2 (lt_of_le_of_lt hq.2.2 hrρ)
  exact (hρclear hqρ) ⟨hqFix,hqp⟩

end GeneralMultibrot.ActualAKLSAsymptoticOrbit
