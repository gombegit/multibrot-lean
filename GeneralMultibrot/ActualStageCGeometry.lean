/- Actual degree-independent geometric Stage C: enlarge the actual
puncture set and replace the normalized basin radial part by the
explicit log-coordinate path from the true last critical-return mark.
The quantitative orbit estimates are kept separate. -/
module
public import GeneralMultibrot.ActualStageCLogPath
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory Function
open scoped Real ENNReal NNReal unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2400000

lemma continuousOn_of_local {W : Set ℂ} {R : ℂ → ℂ} (h : ∀ z ∉ W, ∃ M : ℝ≥0, ∃ s ∈ 𝓝 z, LipschitzOnWith M R s) : ContinuousOn R Wᶜ := fun z hz => by
  obtain ⟨M,s,hs,hM⟩:=h z hz
  exact (hM.continuousOn.continuousAt hs).continuousWithinAt

theorem actual_stage_C_geometry {m:ℕ}{B:ℕ→ℂ→ℂ}(S:Sys m B)(hB:JordanChart (B 0))
    {q δ:ℝ}(hq:0<q)(hq1:q≤1/2)(hδ:0<δ)(hδ1:δ≤1)
    {E P:Set ℂ}(hEf:E.Finite)(hEn:E.Nonempty)
    (hE:∀ e∈E,∃ i<m,∃ b:ℂ,‖b‖≤1-q∧B i b=e)
    (hP:∀ p∈P,‖p‖≤1-q∧(chi q p=0∨‖chi q p-1‖≤δ/8))
    (hEp:∀ b∈closedBall (0:ℂ) 1,b∉P→B 0 b∉E)
    {b u L:ℂ}{θ:ℝ}(hb:‖b‖≤1-q)(hu:‖u‖=1)
    (hL: L.re≤0)(hLog:exp L=chi q b)(hθ:exp (θ*Complex.I)=chi q u)
    (hLow:δ≤‖exp L‖)(hHigh:‖exp L‖≤1-δ)(hArg:|L.im|≤π/2)
    {y:ℂ}(R:Path (B 0 u) y)
    (hR:∀ t i, i<m→∀ a:ℂ,‖a‖<1→B i a≠R t)
    {ℓ:ℝ}(hℓ:0≤ℓ)
    (hStart:Short (Sys.marks m B)ᶜ (ed (Sys.marks m B))
        ((hB.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R) ℓ):
    let K:=8192+32768*(2*‖π*Complex.I-L‖+2*|θ-π|+1)/δ+32
    Short Eᶜ (ed E)
      ((mapOn (kapP hq (by linarith) hL (hb.trans (by linarith)) hu.le hLog hθ) hB.cont
          (fun t=>mem_closedBall_zero_iff.2 (kap_norm hq (by linarith) hL t.property.1))).trans R)
      (K/q^4*(1+ℓ)):=by
  let ρ:=1-q/2
  have hρ0:0<ρ:=by dsimp [ρ];linarith
  have hρ1:ρ≤1:=by dsimp [ρ];linarith
  have hρ2:1/2≤ρ:=by dsimp [ρ];linarith
  have hq2:0<q/2:=by positivity
  let W:=Sys.marks m B
  let T:=Sys.R m B ρ
  have hE' : ∀ e∈E,∃ i<m,∃ b:ℂ,‖b‖≤1-2*(q/2)∧B i b=e:=by
    intro e he;obtain ⟨i,hi,b,hb,he⟩:=hE e he;exact ⟨i,hi,b,by linarith,he⟩
  have hloc (z:ℂ)(hz:z∉W):=
    S.R_local (η:=q/2) hq2 (by linarith) hEn hE' hEf hz
  have hTc:ContinuousOn T Wᶜ:=continuousOn_of_local fun z hz=>by
    obtain ⟨⟨M,hM,_⟩,_⟩:=hloc z hz
    exact ⟨M,hM⟩
  have hTE:MapsTo T Wᶜ Eᶜ:=by
    intro z hz he
    obtain ⟨i,hi,b,hb,he⟩:=hE _ he
    exact (hloc z hz).2 i hi b (by linarith) he
  let β:Path (B 0 ((1/2:ℝ)*u)) y:=(hB.rad (q:=1/2) (by norm_num) (by norm_num) hu).trans R
  obtain ⟨γ,hγ,hHom,hLen⟩:=hStart
  have hretA:=retract (W:=W) (E:=E) (A:=univ) (A':=univ) (R:=T) (K:=512/(q/2)^4)
    (ρ:=ed W) (ρ':=ed E) (by positivity) (ed_nonneg E) (fun z hz=>(hloc z hz).1)
    hTE (fun _ _ _=>mem_univ _) hTc (γ:=β) (fun t=>hHom.left t)
    ⟨γ,hγ,hHom,fun _=>mem_univ _,hLen⟩
  have hret:Short Eᶜ (ed E) (mapOn β hTc (fun t=>hHom.left t)) (512/(q/2)^4*ℓ):=by
    obtain ⟨γ,hγ,hH,_,hL⟩:=hretA;exact ⟨γ,hγ,hH,hL⟩
  let κ₂:=radP hρ1 hρ2 u
  have hκ₂ (t:unitInterval):κ₂ t∈closedBall (0:ℂ) 1:=
    mem_closedBall_zero_iff.2 (radP_norm hρ1 hρ2 hu t).2
  have hRfix (t:unitInterval):T (R t)=R t:=
    Sys.R_out (fun i hi a ha=>hR t i hi a (ha.trans_le hρ1))
  have hInner (t:unitInterval):T (B 0 (rd (1/2) u t))=B 0 (κ₂ t):=by
    by_cases ht:t=1
    · subst t
      rw [show rd (1/2) u (1:unitInterval)=u by simpa using rd_one (1/2) u,κ₂.target]
      rw [←R.source,hRfix,R.source]
    · have ht1:(t:ℝ)<1:=lt_of_le_of_ne t.property.2 (fun he=>ht (Subtype.ext he))
      have hn:‖rd (1/2) u t‖<1:=by
        rw [rd,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_of_nonneg (by linarith [t.property.1])]
        linarith
      rw [show T (B 0 (rd (1/2) u t))=B 0 (cout ρ (rd (1/2) u t)) from S.R_chart hρ1 S.pos hn]
      rw [cout_rd hρ0 hu t.property.1]
      rfl
  have hret':Short Eᶜ (ed E) ((mapOn κ₂ hB.cont hκ₂).trans R) (512/(q/2)^4*ℓ):=by
    refine short_of_eq (γ':=((mapOn κ₂ hB.cont hκ₂).trans R)) ?_ hret
    intro t
    change T (β t)=_
    dsimp [β]
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · exact hInner _
    · exact hRfix _
  let κ₁:=kapP hq (by linarith) hL (hb.trans (by linarith)) hu.le hLog hθ
  have hκ₁ (t:unitInterval):κ₁ t∈closedBall (0:ℂ) 1:=
    mem_closedBall_zero_iff.2 (kap_norm hq (by linarith) hL t.property.1)
  let η:=q*δ/8
  have hη:0<η:=by dsimp [η];positivity
  have hη1:η≤1:=by dsimp [η];nlinarith [mul_nonneg hq.le (show 0≤1-δ by linarith)]
  let A:=2*‖π*Complex.I-L‖+2*|θ-π|+1
  have hA:1≤A:=by dsimp [A];linarith [norm_nonneg (π*Complex.I-L),abs_nonneg (θ-π)]
  let Λ:=A/q
  have hΛ:0≤Λ:=div_nonneg (by linarith) hq.le
  have hΛ1:1≤Λ:=by dsimp [Λ];exact (le_div_iff₀ hq).2 (by linarith)
  have hsep1 (t:unitInterval)(p:ℂ)(hp:p∈P):η≤‖κ₁ t-p‖:=by
    exact kap_prior_mark_avoid hq (by linarith) hδ hδ1 hLow hHigh hArg (hP p hp).1 (hP p hp).2 t
  have hsep2 (t:unitInterval)(p:ℂ)(hp:p∈P):η≤‖κ₂ t-p‖:=by
    have hh:=norm_sub_norm_le (κ₂ t) p
    have hh':ρ≤‖κ₂ t‖:=(radP_norm hρ1 hρ2 hu t).1
    have hp':= (hP p hp).1
    dsimp [η,ρ] at *
    nlinarith [mul_nonneg hq.le (show 0≤1-δ by linarith)]
  have ha1:‖b‖≤1-η/2:=by dsimp [η];nlinarith [mul_nonneg hq.le (show 0≤1-δ by linarith)]
  have ha2:‖(ρ:ℂ)*u‖≤1-η/2:=by
    rw [norm_mul,hu,mul_one,Complex.norm_real,Real.norm_of_nonneg hρ0.le]
    dsimp [η,ρ]
    nlinarith [mul_nonneg hq.le (show 0≤1-δ by linarith)]
  have hLip1 (s t:unitInterval):‖κ₁ s-κ₁ t‖≤Λ*|(s:ℝ)-t|:=by
    apply (kap_sub hq (by linarith) hL s.property.1 t.property.1).trans
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by dsimp [A];linarith) hq.le) (abs_nonneg _)
  have hLip2 (s t:unitInterval):‖κ₂ s-κ₂ t‖≤Λ*|(s:ℝ)-t|:=
    (radP_sub hρ1 hρ2 hu s t).trans (le_mul_of_one_le_left (abs_nonneg _) hΛ1)
  have hRayE (t:unitInterval):R t∉E:=by
    intro he
    obtain ⟨i,hi,a,ha,he⟩:=hE _ he
    exact hR t i hi a (by linarith) he
  have hRetLen:0≤512/(q/2)^4*ℓ:=by positivity
  have hSwap:=swap hB hEn hEp κ₁ κ₂ hη hη1 hΛ hκ₁ hκ₂ hsep1 hsep2 ha1 ha2 hLip1 hLip2 hRayE hRetLen hret'
  have hBound:16*(256*Λ/η+2)+512/(q/2)^4*ℓ≤
      (8192+32768*A/δ+32)/q^4*(1+ℓ):=by
    have he:16*(256*Λ/η+2)=32768*A/(q^2*δ)+32:=by dsimp [Λ,η];field_simp;ring
    have hRet:512/(q/2)^4*ℓ=8192/q^4*ℓ:=by field_simp;ring
    have hq4:q^4≤q^2:=pow_le_pow_of_le_one hq.le (by linarith) (by norm_num)
    have hq42:q^4≤1:=pow_le_one₀ hq.le (by linarith)
    rw [he,hRet]
    have h1:32768*A/(q^2*δ)≤32768*A/(q^4*δ):=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hq4 hδ.le)
    have h2:(32:ℝ)≤32/q^4:=(le_div_iff₀ (by positivity)).2 (by linarith)
    have h3:32768*A/(q^4*δ)=32768*A/δ/q^4:=by ring
    rw [h3] at h1
    have h4:0≤32768*A/δ/q^4:=by positivity
    have h5:0≤32/q^4:=by positivity
    rw [add_div,add_div]
    nlinarith [mul_nonneg h4 hℓ,mul_nonneg h5 hℓ,show 0≤(8192:ℝ)/q^4 by positivity]
  exact hSwap.mono hBound

end GeneralMultibrot.ActualMotionQuasisymmetry
