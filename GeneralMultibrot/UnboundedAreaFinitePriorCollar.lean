/- Uniform completed continuation for bounded prior denominator:
a genuine calibrated cylinder AreaMap prevents old multiplier one
at a fixed radial ring; the actual all-exact-period speed prevents
a collision on each crossing disk. The glued collar retains the
literal same physical old vertex. -/
module
public import GeneralMultibrot.UnboundedAreaMultiplierSpeed
public import GeneralMultibrot.UnboundedAreaLog
public import GeneralMultibrot.UnboundedAreaBetaDefect
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedAreaMultiplierSpeed GeneralMultibrot.UnboundedAreaLog
open GeneralMultibrot.UnboundedAreaBetaDefect
namespace GeneralMultibrot.UnboundedAreaFinitePriorCollar
set_option maxHeartbeats 2600000
variable [Deg:CuspDegree]

theorem finite_prior_collar_from_area (K:ℕ)(hK:2≤K)
    {eF ε ρ C:ℝ}(heF:0<eF)(hε:0<ε)(hε1:ε<1)(hρ:0<ρ)(hρF:ρ≤eF/8)(hC:1≤C):
    ∃ τ:ℝ,0<τ∧τ≤eF∧∀{p k:ℕ},0<p→2≤k→k≤K→
    ∀ψ V Z:ℂ→ℂ,∀β:ℂ→ℝ,∀ξ:ℂ,IsPrimitiveRoot ξ k→
      DifferentiableOn ℂ ψ (ball 0 (1+eF))→Branch ψ p (ball 0 1) V→
      (∀μ∈ball (0:ℂ) 1,1<‖m p (ψ μ) (V μ)‖)→
      (∀ζ:ℂ,‖ζ‖=1→∀μ∈ball ζ ρ,∀z,minimalPeriod (f (ψ μ)) z=p→ε≤‖m p (ψ μ) z‖)→
      (∀μ∈ball (0:ℂ) 1,m p (ψ μ) (V μ)=ξ*exp (Z μ/(k:ℂ)^2))→
      (∀μ∈ball (0:ℂ) 1,1<β μ∧β μ≤C/(1-‖μ‖))→
      (∀μ∈ball (0:ℂ) 1,‖Z μ‖^2≤2*Real.log (β μ)*(Z μ).re)→
      ∃B:ℂ→ℂ,Branch ψ p (ball 0 (1+τ)) B∧EqOn B V (ball 0 1)∧
        ∀μ∈ball (0:ℂ) (1+τ),m p (ψ μ) (B μ)≠1 ∧ ε≤‖m p (ψ μ) (B μ)‖:=by
  let A:=32*(Real.log C+4)
  have hA:0<A:=by dsimp[A];nlinarith [Real.log_nonneg hC]
  have hA1:1≤A:=by dsimp[A];nlinarith [Real.log_nonneg hC]
  let H:=ρ/2*(ε^2/(2*A))^3
  have hH:0<H:=by dsimp[H];positivity
  let t:=min (1/2:ℝ) (min (ρ/16) (min (A/(2*(K:ℝ))) (H/128)))
  have ht:0<t:=by dsimp[t];positivity
  have ht1:t≤1/2:=min_le_left _ _
  have htρ:t≤ρ/16:=(min_le_right _ _).trans (min_le_left _ _)
  have htK:t≤A/(2*(K:ℝ)):=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have htH:t≤H/128:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht4:0<t^4:=by positivity
  have ht4ρ:16*t^4≤ρ:=by
    have h:t^4≤t:=by simpa using (pow_le_pow_of_le_one ht.le (by linarith) (by omega:1≤(4:ℕ)))
    linarith
  have ht4E:t^4≤eF:=by linarith
  let a:=t/A
  have ha:0<a:=by dsimp[a];positivity
  have ha1:a≤1:=by dsimp[a];apply (div_le_one hA).2;linarith
  have haK:a≤1/(2*(K:ℝ)):=by
    dsimp[a];rw [div_le_div_iff₀ hA (by positivity)]
    have h:= (le_div_iff₀ (by positivity:0<2*(K:ℝ))).1 htK
    nlinarith
  have hStay:32*(2*t^4)≤ρ/2*(ε^2*a/2)^3:=by
    have h1:64*t≤H:=by linarith
    have h2:=mul_le_mul_of_nonneg_right h1 (pow_nonneg ht.le 3)
    dsimp [H,a] at h2 ⊢
    convert h2 using 1 <;> ring
  let τ:=t^4
  refine ⟨τ,ht4,ht4E,?_⟩
  intro p k hp hk hkK ψ V Z β ξ hξ hψ hV hRep hLow hExp hBeta hArea
  let S:Set ℂ:={b|‖b‖=1-t^4}
  have hSU:S⊆ball (0:ℂ) 1:=fun b hb=>mem_ball_zero_iff.2 (by change ‖b‖=1-t^4 at hb;linarith)
  have hAway(b:ℂ)(hb:b∈S):a≤‖m p (ψ b) (V b)-1‖:=by
    obtain ⟨hB,hBnd⟩:=hBeta b (hSU hb)
    have htL:Real.log (β b)≤(Real.log C+4)/t:=actual_beta_log_radial_defect hC hB ht (by linarith)
      (by change ‖b‖=1-t^4 at hb;rw [hb] at hBnd;convert hBnd using 1;ring)
    have hARe:0≤(Z b).re:=by
      have h:=hArea b (hSU hb)
      have hh:0<Real.log (β b):=Real.log_pos hB
      by_contra! hn
      nlinarith [sq_nonneg ‖Z b‖,mul_pos hh (neg_pos.2 hn)]
    let L:ℝ:=(Real.log C+4)/t
    have hL:0<L:=by dsimp[L];positivity [Real.log_nonneg hC]
    have hA2:‖Z b‖^2≤2*L*(Z b).re:=
      (hArea b (hSU hb)).trans (by gcongr)
    rw [hExp _ (hSU hb)]
    have h:=away_of_area hk hkK hξ hL hA2
    apply le_trans _ h
    apply le_min haK
    dsimp[L,a,A]
    field_simp [ht.ne',show Real.log C+4≠0 by linarith [Real.log_nonneg hC]] <;> rfl
  have hBsub(b:ℂ)(hb:b∈S):ball b (3*t^4)⊆ball (0:ℂ) (1+eF):=by
    intro w hw
    rw [mem_ball_iff_norm] at hw
    rw [mem_ball_zero_iff]
    have h:=norm_add_le (w-b) b
    rw [sub_add_cancel] at h
    change ‖b‖=1-t^4 at hb
    linarith
  have hLocal(b:ℂ)(hb:b∈S):∃φ,Branch ψ p (ball b (2*t^4)) φ∧φ b=V b∧
      ∀μ∈ball b (2*t^4),m p (ψ μ) (φ μ)≠1:=by
    let ζ:=(((1-t^4)⁻¹:ℝ):ℂ)*b
    have hb':‖b‖=1-t^4:=hb
    have htPos:0<1-t^4:=by nlinarith [pow_le_pow_of_le_one ht.le (by linarith) (by omega:1≤(4:ℕ))]
    have hζ:‖ζ‖=1:=by
      dsimp[ζ];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),hb'];field_simp
    have hbζ:‖b-ζ‖=t^4:=by
      have hr : 1-(1-t^4)⁻¹ = -(t^4/(1-t^4)) := by field_simp [htPos.ne']; ring
      have he:b-ζ= ((-(t^4/(1-t^4)):ℝ):ℂ)*b:=by
        calc
          _ = ((1-(1-t^4)⁻¹:ℝ):ℂ)*b := by dsimp [ζ]; push_cast; ring
          _ = _ := by rw [hr]
      have hn : -(t^4/(1-t^4)) ≤ 0 := neg_nonpos.mpr (div_nonneg (pow_nonneg ht.le _) htPos.le)
      rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonpos hn,hb']
      field_simp [htPos.ne']
    have hSubζ:ball ζ ρ⊆ball (0:ℂ) (1+eF):=by
      intro w hw
      rw [mem_ball_iff_norm] at hw
      rw [mem_ball_zero_iff]
      have h:=norm_add_le (w-ζ) ζ
      rw [sub_add_cancel,hζ] at h
      linarith
    let δ:=ε*a/4
    have hδ:0<δ:=by positivity
    have hδa:δ≤a:=by dsimp[δ];nlinarith
    have hap : ∀ r' : ℝ, 0 < r' → r' ≤ 2*t^4 → ∀ φ, Branch ψ p (ball b r') φ → φ b=V b →
        ∀ μ ∈ ball b r', δ≤‖m p (ψ μ) (φ μ)-1‖:=by
      intro r' hr' hr'2 φ hφ hφb μ hμ
      refine stay_away hp hε hε1 (a:=ζ) (r:=ρ/2) (r₁:=ρ) (by positivity) (by linarith)
        (hψ.mono hSubζ) (hLow ζ hζ) (b:=b) (s:=r') (d:=a) ?_ ha ha1
        ((mul_le_mul_of_nonneg_left hr'2 (by norm_num)).trans hStay) hφ (by rw [hφb];exact hAway b hb) μ hμ
      intro w hw
      rw [mem_ball_iff_norm] at hw ⊢
      have h:=norm_add_le (w-b) (b-ζ)
      rw [sub_add_sub_cancel,hbζ] at h
      linarith
    obtain ⟨φ,hφ,hφb⟩:=continuation hp (by positivity:0<2*t^4) (by linarith:2*t^4<3*t^4) hδ
      (hψ.mono (hBsub b hb)) (hV.per _ (hSU hb)) (hδa.trans (hAway b hb)) hap
    refine ⟨φ,hφ,hφb,?_⟩
    intro μ hμ he
    have hh:=hap (2*t^4) (by positivity) le_rfl φ hφ hφb μ hμ
    rw [he,sub_self,norm_zero] at hh
    linarith
  choose! φ hφ hφ0 hφNe using hLocal
  have hAgree:∀b∈S,EqOn (φ b) V (ball b (2*t^4)∩ball 0 1):=by
    intro b hb
    refine ((hφ b hb).root.mono inter_subset_left).unique (isOpen_ball.inter isOpen_ball)
      ((convex_ball b _).inter (convex_ball 0 1)).isPreconnected
      (hψ.mono (fun w hw=>ball_subset_ball (by linarith) hw.2))
      (hV.root.mono inter_subset_right) ⟨mem_ball_self (by positivity),hSU hb⟩
      (hφ0 b hb) (hφNe b hb b (mem_ball_self (by positivity)))
  obtain ⟨B,hB,hBV,hBφ⟩:=glue isOpen_ball (convex_ball (0:ℂ) 1) hSU hV.diff
    (fun b hb=>(hφ b hb).diff) hAgree
  have hCase:∀μ∈ball (0:ℂ) (1+τ),μ∈ball (0:ℂ) 1∨∃b∈S,μ∈ball b (2*t^4):=by
    intro μ hμ
    by_cases hm:μ∈ball (0:ℂ) 1
    · exact Or.inl hm
    · have hm1:1≤‖μ‖:=le_of_not_gt (fun hh=>hm (mem_ball_zero_iff.2 hh))
      have hm0:0<‖μ‖:=by linarith
      let b:=(((1-t^4)/‖μ‖:ℝ):ℂ)*μ
      have htPos:0≤1-t^4:=by have :=pow_le_pow_of_le_one ht.le (show t≤1 by linarith) (show 1≤(4:ℕ) by omega); linarith
      have hb:‖b‖=1-t^4:=by dsimp[b];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hm0.ne']
      have hdist:‖μ-b‖=‖μ‖-(1-t^4):=by
        have he:μ-b=((1-(1-t^4)/‖μ‖:ℝ):ℂ)*μ:=by dsimp[b];push_cast;ring
        have h5:(1-t^4)/‖μ‖≤1:=(div_le_one hm0).2 (by linarith)
        rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith),sub_mul,one_mul,div_mul_cancel₀ _ hm0.ne']
      exact Or.inr ⟨b,hb,mem_ball_iff_norm.2 (by rw [hdist];have h:=mem_ball_zero_iff.1 hμ;dsimp[τ] at h;linarith)⟩
  have hBR:Root ψ p (ball 0 (1+τ)) B:=by
    refine ⟨hB.mono (fun w hw=>?_),(fun w hw=>?_)⟩
    · rcases hCase w hw with hi|⟨b,hb,hh⟩
      · exact Or.inl hi
      · exact Or.inr (mem_iUnion₂.2 ⟨b,hb,hh⟩)
    · rcases hCase w hw with hi|⟨b,hb,hh⟩
      · rw [hBV hi];exact hV.root.fix _ hi
      · rw [hBφ b hb hh];exact (hφ b hb).root.fix _ hh
  have hNe:∀μ∈ball (0:ℂ) (1+τ),m p (ψ μ) (B μ)≠1:=by
    intro μ hμ he
    rcases hCase μ hμ with h|⟨b,hb,hh⟩
    · rw [hBV h] at he
      have hh:=hRep μ h;rw [he,norm_one] at hh;exact (lt_irrefl _ hh)
    · rw [hBφ b hb hh] at he
      exact hφNe b hb μ hh he
  have hBP:Branch ψ p (ball 0 (1+τ)) B:=hBR.period hp isOpen_ball (convex_ball _ _).isPreconnected
    (hψ.mono (ball_subset_ball (by linarith))) hNe (mem_ball_self (by positivity))
    (by rw [hBV (mem_ball_self one_pos)];exact hV.per _ (mem_ball_self one_pos))
  refine ⟨B,hBP,hBV,fun μ hμ=>⟨hNe μ hμ,?_⟩⟩
  rcases hCase μ hμ with h|⟨b,hb,hh⟩
  · rw [hBV h];exact hε1.le.trans (hRep μ h).le
  · let ζ:=(((1-t^4)⁻¹:ℝ):ℂ)*b
    have hb':‖b‖=1-t^4:=hb
    have htPos:0<1-t^4:=by have :=pow_le_pow_of_le_one ht.le (show t≤1 by linarith) (show 1≤(4:ℕ) by omega); linarith
    have hζ:‖ζ‖=1:=by dsimp[ζ];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),hb'];field_simp
    have hbζ:‖b-ζ‖=t^4:=by
      have hr : 1-(1-t^4)⁻¹ = -(t^4/(1-t^4)) := by field_simp [htPos.ne']; ring
      have he:b-ζ= ((-(t^4/(1-t^4)):ℝ):ℂ)*b:=by
        calc
          _ = ((1-(1-t^4)⁻¹:ℝ):ℂ)*b := by dsimp [ζ]; push_cast; ring
          _ = _ := by rw [hr]
      have hn : -(t^4/(1-t^4)) ≤ 0 := neg_nonpos.mpr (div_nonneg (pow_nonneg ht.le _) htPos.le)
      rw [he,norm_mul,Complex.norm_real,Real.norm_of_nonpos hn,hb']
      field_simp [htPos.ne']
    refine hLow ζ hζ μ ?_ _ (hBP.per μ hμ)
    rw [mem_ball_iff_norm] at hh ⊢
    have h:=norm_add_le (μ-b) (b-ζ)
    rw [sub_add_sub_cancel,hbζ] at h
    linarith
end GeneralMultibrot.UnboundedAreaFinitePriorCollar
