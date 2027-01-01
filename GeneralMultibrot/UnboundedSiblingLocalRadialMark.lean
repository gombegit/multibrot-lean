/- Local, rather than global, invariant access to a genuine physical periodic mark. -/
module
public import GeneralMultibrot.InvariantRadialMarkLanding

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.InvariantProfileEndpoints GeneralMultibrot.RationalRayLanding
open GeneralMultibrot.InvariantRadialMarkLanding GeneralMultibrot.BoundaryMarkMultiplier
open GeneralMultibrot.BoundaryMarkKoebe
namespace GeneralMultibrot.UnboundedSiblingLocalRadialMark
set_option maxHeartbeats 1500000

theorem radial_mark_lands_local {d q:ℕ} (hd:2≤d) (hq:0<q) {c:ℂ}
    {f:ℂ→ℂ} (hf:DifferentiableOn ℂ f (ball 0 1)) (hi:InjOn f (ball 0 1))
    (hm:MapsTo f (ball 0 1) (filledJuliaSet d c))
    {B:ℝ→ℝ} {L:ℝ} (hB0:B (-1)= -1)
    (hBD:HasDerivAt B L (-1)) (hL:0<L)
    (hConj:∀ᶠ x:ℝ in 𝓝[>] (-1:ℝ),(criticalIter d c)^[q] (f (x:ℂ))=f (B x:ℂ)) :
    ∃ z:ℂ, (criticalIter d c)^[q] z=z ∧
      z∉f '' ball 0 1 ∧ Tendsto (fun x:ℝ=>f (x:ℂ)) (𝓝[>] (-1)) (𝓝 z) := by
  let ψ := f∘logistic
  let p := fun s:ℝ=>ψ (s:ℂ)
  let K := filledJuliaSet d c
  let F := (criticalIter d c)^[q]
  have hK : IsCompact K := isCompact_filledJuliaSet hd c
  have hψ : DifferentiableOn ℂ ψ logStrip := hf.comp logistic_holo logistic_maps
  have hψi : InjOn ψ logStrip := hi.comp logistic_inj logistic_maps
  have hReal (s:ℝ) : (s:ℂ)∈logStrip := ball_real_subset_logStrip s (mem_ball_self (by positivity:0<Real.pi/4))
  have hpK (s:ℝ) : p s∈K := hm (logistic_maps (hReal s))
  have hpc : Continuous p := hψ.continuousOn.comp_continuous Complex.continuous_ofReal hReal
  have hpd (s:ℝ) : HasDerivAt p (deriv ψ (s:ℂ)) s :=
    ((hψ.differentiableAt (isOpen_logStrip.mem_nhds (hReal s))).hasDerivAt.comp_ofReal)
  obtain ⟨M,hM,hdispl⟩ := inverse_radius_displacement hB0 hBD hL
  have hRadialNear : Tendsto radiusAt atBot (𝓝[>] (-1:ℝ)) := tendsto_nhdsWithin_iff.2
    ⟨radiusAt_tendsto,Eventually.of_forall fun s=>(radiusAt_mem s).1⟩
  let T := fun s:ℝ=>inverseRadius (B (radiusAt s))
  have hSmall : Tendsto (fun s=>‖F (p s)-p s‖) atBot (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨S,hS⟩ := strip_deriv_small hψ hψi hK hpK (show 0<ε/(2*M) by positivity)
    filter_upwards [hdispl,eventually_le_atBot (-max S 0-M),hRadialNear.eventually hConj] with s hs hs' hsConj
    have hT : |T s-s|≤M := hs.2
    have hTre : radiusAt (T s)=B (radiusAt s) := radius_inverse hs.1
    have hEq : F (p s)=p (T s) := by
      change F (f (logistic (s:ℂ)))=f (logistic (T s:ℂ))
      rw [logistic_real,logistic_real,hTre]
      exact hsConj
    have hD : ∀ z∈Icc (min s (T s)) (max s (T s)),‖deriv p z‖≤ε/(2*M) := by
      intro z hz
      rw [(hpd z).deriv]
      apply (hS z ?_).le
      have hTs : T s≤s+M := by linarith [(abs_le.mp hT).2]
      have hsM : s≤s+M := by linarith
      have hz' := hz.2.trans (max_le hsM hTs)
      rw [abs_of_nonpos (by linarith [le_max_right S 0])]
      linarith [le_max_left S 0]
    have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜:=ℝ)
      (fun z _=>(hpd z).differentiableAt) hD (convex_Icc (min s (T s)) (max s (T s)))
      (show s∈Icc (min s (T s)) (max s (T s)) from ⟨min_le_left _ _,le_max_left _ _⟩)
      (show T s∈Icc (min s (T s)) (max s (T s)) from ⟨min_le_right _ _,le_max_right _ _⟩)
    rw [Real.norm_eq_abs] at h
    have hle := h.trans (mul_le_mul_of_nonneg_left hT (by positivity : 0≤ε/(2*M)))
    have he : ε/(2*M)*M=ε/2 := by field_simp
    rw [he] at hle
    rw [hEq]
    simpa [Real.dist_eq,abs_of_nonneg (norm_nonneg _)] using hle.trans_lt (half_lt_self hε)
  let Z := {z:ℂ|F z=z}
  have hZ : Z.Finite := finite_fixed_iterate hd c hq
  have hF : Continuous F := by unfold F criticalIter;fun_prop
  have hDisp : Continuous (fun z:ℂ=>‖F z-z‖) := (hF.sub continuous_id).norm
  have hnear (ε:ℝ) (hε:0<ε) : ∀ᶠ s in atBot,∃ z∈Z,‖p s-z‖<ε := by
    let C := K∩{w:ℂ|∀ z∈Z,ε≤‖w-z‖}
    have hcl : IsClosed {w:ℂ|∀ z∈Z,ε≤‖w-z‖} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun _=>isClosed_iInter fun _=>isClosed_le continuous_const (by fun_prop)
    have hC := hK.inter_right hcl
    obtain ⟨δ,hδ,hmin⟩ : ∃ δ>0,∀ w∈C,δ≤‖F w-w‖ := by
      rcases C.eq_empty_or_nonempty with he | hn
      · exact ⟨1,one_pos,fun w hw=>(Set.notMem_empty w (he ▸ hw)).elim⟩
      · obtain ⟨w,hw,hmin⟩ := hC.exists_isMinOn hn hDisp.continuousOn
        refine ⟨_,norm_pos_iff.mpr ?_,hmin⟩
        intro hz
        have hZw : w∈Z := sub_eq_zero.mp hz
        have he := hw.2 w hZw
        rw [sub_self,norm_zero] at he
        linarith
    filter_upwards [hSmall.eventually_lt_const hδ] with s hs
    by_contra! hn
    exact not_le_of_gt hs (hmin _ ⟨hpK s,hn⟩)
  obtain ⟨z,hz,hzlim⟩ := tendsto_of_finite hpc hZ hnear
  have hZlim : Tendsto (fun x:ℝ=>f (x:ℂ)) (𝓝[>] (-1)) (𝓝 z) := by
    have h := hzlim.comp inverseRadius_tendsto
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (show (-1:ℝ)<0 by norm_num))] with x hx hx'
    change f (logistic (inverseRadius x:ℂ))=f (x:ℂ)
    rw [logistic_real,radius_inverse ⟨hx,hx'⟩]
  have hOut : z∉f '' ball 0 1 := by
    rintro ⟨w,hw,hew⟩
    have hρ : 0<1-‖w‖ := sub_pos.mpr (mem_ball_zero_iff.mp hw)
    have hsub : ball w (1-‖w‖)⊆ball (0:ℂ) 1 := by
      intro a ha
      rw [mem_ball_iff_norm] at ha
      rw [mem_ball_zero_iff]
      have hn := norm_add_le (a-w) w
      rw [sub_add_cancel] at hn
      exact hn.trans_lt (by linarith)
    have hq := KoebeQuarter.quarter' hρ (hf.mono hsub) (hi.mono hsub)
    have hder : 0<‖deriv f w‖ := norm_pos_iff.2
      (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf hi hw)
    have hR : 0<(1-‖w‖)*‖deriv f w‖/4 := by positivity
    have hne : f w=z := hew
    let ρ := min ((1-‖w‖)/2) ((1-‖w‖)*‖deriv f w‖/4)
    -- Apply Koebe to a smaller disk around w. The actual inverse
    -- near z is then bounded away from the boundary point −1.
    have hρ' : 0<(1-‖w‖)/2 := by positivity
    have hsmallSub : ball w ((1-‖w‖)/2)⊆ball (0:ℂ) 1 :=
      (ball_subset_ball (by linarith)).trans hsub
    have hq' := KoebeQuarter.quarter' hρ' (hf.mono hsmallSub) (hi.mono hsmallSub)
    have hev := (Metric.tendsto_nhds.mp hzlim _ (by positivity:0<((1-‖w‖)/2)*‖deriv f w‖/4))
    have hnormLim : Tendsto (fun s:ℝ=>‖(radiusAt s:ℂ)‖) atBot (𝓝 1) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp radiusAt_tendsto).norm
    obtain ⟨s,hs,hs'⟩ := (hev.and (hnormLim.eventually_const_lt (show ‖w‖+(1-‖w‖)/2<1 by linarith))).exists
    have hsBall : p s∈ball (f w) (((1-‖w‖)/2)*‖deriv f w‖/4) := by rwa [hne]
    obtain ⟨v,hv,he⟩ := hq' hsBall
    have heq := hi (hsmallSub hv) (logistic_maps (hReal s)) he
    rw [heq,logistic_real,mem_ball_iff_norm] at hv
    have hnorm := norm_add_le ((radiusAt s:ℂ)-w) w
    rw [sub_add_cancel] at hnorm
    linarith
  exact ⟨z,hz,hOut,hZlim⟩


theorem boundary_physical_multiplier_le_local {f F : ℂ→ℂ} {B : ℝ→ℝ} {z μ : ℂ} {L : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hi : InjOn f (ball 0 1))
    (hOut : z∉f '' ball 0 1)
    (hLand : Tendsto (fun x : ℝ=>f (x:ℂ)) (𝓝[>] (-1)) (𝓝 z))
    (hFix : F z=z) (hDerF : HasDerivAt F μ z)
    (hB : ContinuousOn B (Icc (-1) 0)) (hB0 : B (-1)= -1)
    (hDerB : HasDerivAt B L (-1)) (hL : 1<L)
    (hConj : ∀ᶠ x:ℝ in 𝓝[>] (-1:ℝ),F (f (x:ℂ))=f (B x:ℂ)) :
    ‖μ‖≤L^5 := by
  have hExp : ∀ R : ℝ,L<R→‖μ‖≤R^5 := by
    intro R hR
    by_contra! hBad
    let K := (R^5+‖μ‖)/2
    have hKR : R^5<K := by dsimp [K]; linarith
    have hKμ : K<‖μ‖ := by dsimp [K]; linarith
    have hR0 : 0<R := by linarith
    have hK0 : 0<K := (pow_pos hR0 _).trans hKR
    obtain ⟨x,C,hC,hx,hBack,hLow,hLim⟩ := real_inverse_mark_sequence hB hB0 hDerB hL hR
    have hLim' : Tendsto x atTop (𝓝[>] (-1)) :=
      tendsto_nhdsWithin_iff.2 ⟨hLim,Eventually.of_forall fun j=>(hx j).1⟩
    let a := fun j : ℕ=>f (x j:ℂ)
    have haLim : Tendsto a atTop (𝓝 z) := hLand.comp hLim'
    have hxBall (j : ℕ) : (x j:ℂ)∈ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_of_nonpos (hx j).2.le]
      linarith [(hx j).1]
    have haNe (j : ℕ) : a j≠z := fun he=>hOut ⟨(x j:ℂ),hxBall j,he⟩
    have haLim' : Tendsto a atTop (𝓝[≠] z) :=
      tendsto_nhdsWithin_iff.2 ⟨haLim,Eventually.of_forall haNe⟩
    obtain ⟨M,hM⟩:=eventually_atTop.1 (hLim'.eventually hConj)
    have hEq (j : ℕ) (hj : M≤j) : F (a (j+1))=a j := by
      dsimp [a]
      rw [hM (j+1) (by omega),hBack]
    have hE := (hDerF.tendsto_slope.comp haLim').norm.eventually (Ioi_mem_nhds hKμ)
    obtain ⟨N0,hN0⟩ := eventually_atTop.1 hE
    let N:=max M N0
    have hRec (j : ℕ) (hj : N≤j) : K*‖a (j+1)-z‖≤‖a j-z‖ := by
      have hh := hN0 (j+1) (by dsimp [N] at hj; omega)
      change K<‖slope F z (a (j+1))‖ at hh
      rw [slope,smul_eq_mul,norm_mul,norm_inv,hEq j (by dsimp [N] at hj; omega),hFix] at hh
      have hpos : 0<‖a (j+1)-z‖ := norm_pos_iff.2 (sub_ne_zero.2 (haNe _))
      have he := (lt_div_iff₀ hpos).mp (by rwa [← div_eq_inv_mul] at hh)
      exact he.le
    let D := ‖deriv f 0‖/4*C^5
    have hD0 : 0<D := mul_pos (div_pos (norm_pos_iff.2
      (ProperExterior.deriv_ne_zero_of_injOn isOpen_ball hf hi (mem_ball_self one_pos))) (by norm_num))
      (pow_pos hC _)
    have hAlo (j : ℕ) : D/(R^5)^j≤‖a j-z‖ := by
      have hK := omitted_boundary_radial_lower hf hi hOut (hx j).1 (hx j).2.le
      apply le_trans _ hK
      have he : D/(R^5)^j=(‖deriv f 0‖/4)*(C/R^j)^5 := by
        dsimp [D]; rw [div_pow,← pow_mul,← pow_mul,mul_comm 5 j]; ring
      rw [he]
      gcongr
      exact hLow j
    have hAhi (j : ℕ) : ‖a (N+j)-z‖≤‖a N-z‖/K^j := by
      induction j with
      | zero=>simp
      | succ j ih=>
        have hh := hRec (N+j) (by omega)
        rw [pow_succ,← div_div]
        change ‖a (N+(j+1))-z‖≤_
        rw [← Nat.add_assoc]
        exact (le_div_iff₀ hK0).2 (by linarith)
    let S := ‖a N-z‖*(R^5)^N/D
    have hS (j : ℕ) : (K/(R^5))^j≤S := by
      have hlo := (hAlo (N+j)).trans (hAhi j)
      rw [pow_add,div_le_div_iff₀ (by positivity) (pow_pos hK0 _)] at hlo
      rw [div_pow]
      dsimp [S]
      rw [div_le_div_iff₀ (pow_pos (pow_pos hR0 _) _) hD0]
      simpa [mul_comm (K^j) D,mul_assoc] using hlo
    have hR5 : 0<R^5 := pow_pos hR0 _
    have hgt : 1<K/(R^5) := (lt_div_iff₀ hR5).2 (by simpa using hKR)
    obtain ⟨j,hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop S).exists
    exact (not_lt_of_ge (hS j)) hj
  by_contra! hbad
  have hC : Continuous (fun R : ℝ=>R^5) := by fun_prop
  obtain ⟨ε,hε,hεall⟩ := Metric.eventually_nhds_iff_ball.1
    (hC.continuousAt.tendsto.eventually (Iio_mem_nhds hbad))
  let R := L+ε/2
  have hR : L<R := by dsimp [R];linarith
  have hRin : R∈ball L ε := by
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (by dsimp [R];linarith)]
    dsimp [R];linarith
  exact (not_lt_of_ge (hExp R hR)) (hεall R hRin)


end GeneralMultibrot.UnboundedSiblingLocalRadialMark
