/- Initial annular calibration only overwrites the INSIDE.
The genuine original external map remains fixed all the way
toward infinity. Its calibrated initial logarithm is exactly
zero on an open inner cap and exactly the prescribed small
logarithm on the true outer comparison collar. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveCalibratedZeroTwistFragment
public import GeneralMultibrot.ActualPrimitiveRoundZeroTwistQCTower
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveCalibratedZeroTwistFragment
open GeneralMultibrot.ActualPrimitiveRoundOverlapOverwrite
open GeneralMultibrot.ActualPrimitiveRoundZeroTwistQCTower
open GeneralMultibrot.ActualPrimitiveZeroTwistExteriorLift
namespace GeneralMultibrot.ActualPrimitiveOuterPreservingZeroTwist
set_option maxHeartbeats 6000000

theorem actual_outer_preserving_zero_twist_initial
    {H:ℂ≃ₜℂ}{β:BeltramiCoeff}(hH:IsQCAnalytic H β)(hH0:H 0=0)
    {r a b R t:ℝ}(hr:1<r)(hra:r<a)(hat:a<t)(htb:t<b)(hbR:b<R)
    (hHK:∀w:ℂ,a≤‖w‖→‖w‖≤b → r<‖H w‖∧‖H w‖<R)
    {L:ℂ→ℂ}(hL:ContinuousOn L {w:ℂ|a≤‖w‖∧‖w‖≤b})
    (hLog:∀w:ℂ,a≤‖w‖→‖w‖≤b→Complex.exp (L w)=H w/w):
    ∃G:ℂ≃ₜℂ,∃γ:BeltramiCoeff,IsQCAnalytic G γ∧G 0=0∧
      ∃L₀:ℂ→ℂ,Continuous L₀∧
      (∀w≠(0:ℂ),G w=w*Complex.exp (L₀ w))∧
      (∀w,a≤‖w‖→‖w‖≤b→L₀ w=L w)∧
      (∀w,t≤‖w‖→G w=H w)∧
      ∃ρ:ℝ,1<ρ∧ρ≤t∧∀w,‖w‖≤ρ→L₀ w=0:=by
  obtain ⟨M_H,hMH,hMHE,hMHMatch,F,δ,hF,hF0,M_F,hMF,hMFE,hFMatch,hMFMatch,r',R',hr',hR',hFid,hMFid⟩:=
    actual_calibrated_zero_twist_fragment hH hH0 hr hra (hat.trans htb) hbR hHK hL hLog
  let F':ℂ≃ₜℂ:=hF.1.1.homeomorph F
  have hF'e:(⇑F':ℂ→ℂ)=F:=funext fun z=>IsHomeomorph.homeomorph_apply _ _ _
  have hF'QC:IsQCAnalytic F' δ:=hF'e.symm ▸ hF
  let K:=max β.K δ.K
  have hK:1≤K:=β.one_le_K.trans (le_max_left _ _)
  obtain ⟨G,γ,hG,hγ,hGin,hGout⟩:=actual_round_overlap_QC_overwrite
    (zero_lt_one.trans (hr.trans (hra.trans hat))) hat htb hK hH hF'QC
    (le_max_left _ _) (le_max_right _ _)
    (fun z hz₁ hz₂=>by rw[hF'e];exact hFMatch _ hz₁.le hz₂.le)
  let M (z:ℂ):ℂ:=if ‖Complex.exp z‖≤t then M_F z else M_H z
  have hM:Continuous M:=by
    apply continuous_if
    · intro z hz
      have hClosed:IsClosed {w:ℂ|‖Complex.exp w‖≤t}:=isClosed_le Complex.continuous_exp.norm continuous_const
      have hLe:‖Complex.exp z‖≤t:=by have h:=hz.1; rw[hClosed.closure_eq] at h; exact h
      have hGe:t≤‖Complex.exp z‖:=by
        by_contra hn
        have hh:‖Complex.exp z‖<t:=lt_of_not_ge hn
        exact hz.2 (mem_interior_iff_mem_nhds.2
          (Filter.eventually_of_mem ((isOpen_lt Complex.continuous_exp.norm continuous_const).mem_nhds hh)
            (fun _ h=>h.le)))
      have he:‖Complex.exp z‖=t:=le_antisymm hLe hGe
      rw[hMFMatch _ (he.symm ▸ hat.le) (he.symm ▸ htb.le),
        hMHMatch _ (he.symm ▸ hat.le) (he.symm ▸ htb.le)]
    · exact hMF.continuousOn
    · exact hMH.continuousOn
  have hE (z:ℂ):Complex.exp (M z)=G (Complex.exp z):=by
    dsimp[M]
    split_ifs with hz
    · rw[hMFE,hGin (mem_closedBall_zero_iff.2 hz),hF'e]
    · rw[hMHE,hGout (fun h=>hz (mem_ball_zero_iff.1 h).le)]
  let ρ:=min r' t
  have hρ:1<ρ:=lt_min (hr.trans hr') (hr.trans (hra.trans hat))
  have hρt:ρ≤t:=min_le_right _ _
  have hMzero:∀z,‖Complex.exp z‖≤ρ→M z=z:=by
    intro z hz
    rw[show M z=M_F z from if_pos (hz.trans hρt)]
    exact hMFid _ (Or.inl (hz.trans (min_le_left _ _)))
  obtain ⟨L₀,hL₀,hLexp,hLratio,hLzero⟩:=actual_calibrated_log_displacement hM hE
    (zero_lt_one.trans hρ) hMzero
  have hG0:G 0=0:=by
    rw[hGin (mem_closedBall_self (zero_le_one.trans (hr.trans (hra.trans hat)).le)),hF'e,hF0]
  refine ⟨G,γ,hG,hG0,L₀,hL₀,?_,?_,?_,ρ,hρ,hρt,hLzero⟩
  · intro w hw
    rw[hLratio _ hw,mul_div_cancel₀ _ hw]
  · intro w hwA hwB
    have hw0:w≠0:=norm_pos_iff.1 (zero_lt_one.trans ((hr.trans hra).trans_le hwA))
    have he:Complex.exp (Complex.log w)=w:=Complex.exp_log hw0
    rw[←he,hLexp]
    have hwA':a≤‖Complex.exp (Complex.log w)‖:=by rwa[he]
    have hwB':‖Complex.exp (Complex.log w)‖≤b:=by rwa[he]
    dsimp[M]
    split_ifs
    · rw[hMFMatch _ hwA' hwB'];ring
    · rw[hMHMatch _ hwA' hwB'];ring
  · intro w hw
    exact hGout (fun h=>not_lt_of_ge hw (mem_ball_zero_iff.1 h))

/-- Ready to use the calibrated one-sided extension in a true
round external power tower; explicit small log on the source
and its image gives zero carry. -/
theorem actual_outer_preserving_zero_twist_tower
    {d:ℕ}(hd:2≤d){H:ℂ≃ₜℂ}{β:BeltramiCoeff}
    (hH:IsQCAnalytic H β)(hH0:H 0=0)
    {r a b R t ℓ u:ℝ}(hr:1<r)(hra:r<a)(hat:a<t)(htb:t<b)(hbR:b<R)
    (haℓ:a<ℓ)(hℓt:ℓ<t)(htu:t<u)(huB:u<b)
    (hPowLow:t<ℓ^d)(hPowHigh:u^d≤b)
    (hHK:∀w:ℂ,a≤‖w‖→‖w‖≤b → r<‖H w‖∧‖H w‖<R)
    {L:ℂ→ℂ}(hL:ContinuousOn L {w:ℂ|a≤‖w‖∧‖w‖≤b})
    (hLog:∀w:ℂ,a≤‖w‖→‖w‖≤b→Complex.exp (L w)=H w/w)
    (hSmall:∀w,a≤‖w‖→‖w‖≤b→‖L w‖<Real.pi/(2*(d:ℝ)))
    (hConj:∀w,ℓ<‖w‖→‖w‖<u→H (w^d)=(H w)^d):
    ∃G:ℕ→ℂ≃ₜℂ,∃γ:ℕ→BeltramiCoeff,∃K≥1,
      (∀n,IsQCAnalytic (G n) (γ n))∧(∀n,(γ n).K≤K)∧(∀n,G n 0=0)∧
      (∀n z,ℓ<‖z‖→G n z=H z)∧
      (∀n z,‖z‖≤t→(G (n+1) z)^d=G n (z^d))∧
      ∃ρ>1,∀n z,‖z‖^(d^n)<ρ→G n z=z:=by
  obtain ⟨G₀,γ₀,hG₀,hG0,L₀,hL₀,hForm,hMatch,hOut,ρ,hρ,hρt,hZero⟩:=
    actual_outer_preserving_zero_twist_initial hH hH0 hr hra hat htb hbR hHK hL hLog
  have hSame:∀w,ℓ<‖w‖→‖w‖<u→L₀ (w^d)=(d:ℂ)*L₀ w:=by
    intro w hw₁ hw₂
    have hwA:a≤‖w‖:=(haℓ.trans hw₁).le
    have hwB:‖w‖≤b:=(hw₂.trans huB).le
    have hwD₁:a≤‖w^d‖:=by
      rw[norm_pow]
      exact ((hat.trans hPowLow).trans_le (pow_le_pow_left₀ (zero_lt_one.trans (hr.trans (hra.trans haℓ))).le hw₁.le d)).le
    have hwD₂:‖w^d‖≤b:=by
      rw[norm_pow];exact (pow_le_pow_left₀ (norm_nonneg w) hw₂.le d).trans hPowHigh
    have hw0:w≠0:=norm_pos_iff.1 (zero_lt_one.trans ((hr.trans (hra.trans haℓ)).trans hw₁))
    have hExp:Complex.exp (L (w^d))=Complex.exp ((d:ℂ)*L w):=by
      rw[hLog _ hwD₁ hwD₂,Complex.exp_nat_mul,hLog _ hwA hwB,div_pow,hConj _ hw₁ hw₂]
    rw[hMatch _ hwD₁ hwD₂,hMatch _ hwA hwB]
    apply actual_zero_log_carry (z:=w) (by omega:0<d) rfl hExp (hSmall _ hwA hwB)
    exact (hSmall _ hwD₁ hwD₂).trans_le (by
      have hdR:1<=(d:ℝ):=by exact_mod_cast (by omega:1≤d)
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith))
  obtain ⟨G,γ,hG,hGK,hGz,hGForm,hGout,hGPow,hGzero⟩:=
    actual_round_zero_twist_QC_tower hd (hr.trans (hra.trans hat)) hℓt htu
      (hr.trans (hra.trans haℓ)) hρ hρt hPowLow γ₀.one_le_K hG₀ le_rfl hG0
      hL₀ hForm (fun z hz=>hZero _ hz.le) hSame
  refine ⟨G,γ,γ₀.K,γ₀.one_le_K,hG,hGK,hGz,
    ?_,hGPow,ρ,hρ,hGzero⟩
  intro n z hz
  rw[hGout n z hz]
  by_cases hzt:t≤‖z‖
  · exact hOut _ hzt
  · have hz0:z≠0:=norm_pos_iff.1 (zero_lt_one.trans ((hr.trans (hra.trans haℓ)).trans hz))
    have hzA:a≤‖z‖:=(haℓ.trans hz).le
    have hzB:‖z‖≤b:=(lt_of_not_ge hzt).le.trans htb.le
    rw[hForm _ hz0,hMatch z hzA hzB,hLog _ hzA hzB,mul_div_cancel₀ _ hz0]
end GeneralMultibrot.ActualPrimitiveOuterPreservingZeroTwist
