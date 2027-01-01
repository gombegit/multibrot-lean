/- Strengthen actual invariant exterior phase convergence to
a full non-tangential logarithmic cone, on the entire positive
tail and not merely the distinguished geometric sequence.
Exact recurrence propagates the compact fundamental band.
This is needed to compare a true globally transported model
ray with its genuine normalized straight ray, without LC. -/
module
public import GeneralMultibrot.InvariantAccessPhaseLimit

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.BoundedLocalBranches
namespace GeneralMultibrot.ActualNormalizedFilledEnd
open GeneralMultibrot.InvariantAccessPhaseLimit GeneralMultibrot.InvariantAccessLogOrbit
set_option maxHeartbeats 2600000

theorem actual_invariant_exterior_log_cone {d : ℕ} (hd : 2≤d) {L r : ℝ}
    (hL : 1<L) (hr : 0<r) {F : ℝ→ℂ}
    (hF : ContinuousOn F (Ioo 0 r))
    (hNorm : ∀ t∈Ioo 0 r,1<‖F t‖)
    (hEq : ∀ t∈Ioo 0 (r/L),F (L*t)=(F t)^d) :
    ∃ (u:ℂ) (W:ℝ→ℂ) (s C:ℝ),‖u‖=1 ∧ u^d=u ∧ 0<s ∧ s<r ∧ 0≤C ∧
      ContinuousOn W (Ioo 0 s) ∧ Tendsto W (𝓝[>]0) (𝓝 0) ∧
      Tendsto F (𝓝[>]0) (𝓝 u) ∧
      ∀t∈Ioo 0 s,F t=Complex.exp (W t)*u ∧ 0<(W t).re ∧ ‖W t‖≤C*(W t).re := by
  have hL0 : 0<L := zero_lt_one.trans hL
  have hdR : (1:ℝ)<d := by exact_mod_cast (show 1<d by omega)
  have hdC : (d:ℂ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hSub : Ioo (0:ℝ) (r/L)⊆Ioo 0 r := fun t ht=>⟨ht.1,ht.2.trans (div_lt_self hr hL)⟩
  have hMap : MapsTo (fun t : ℝ=>L*t) (Ioo 0 (r/L)) (Ioo 0 r) := fun t ht=>
    ⟨mul_pos hL0 ht.1,by
      have h := (lt_div_iff₀ hL0).1 ht.2
      linarith only [mul_comm L t ▸ h]⟩
  have hconv : Convex ℝ (Ioo (0:ℝ) r) := convex_Ioo _ _
  have hsc : IsSimplyConnected (Ioo (0:ℝ) r) :=
    hconv.isSimplyConnected ⟨r/2,⟨half_pos hr,half_lt_self hr⟩⟩
  obtain ⟨l,hl,hExp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_Ioo hF
    (by rintro ⟨t,ht,he⟩;have hn := hNorm t ht;rw [he,norm_zero] at hn;linarith)
  have hExp' (t : ℝ) (ht : t∈Ioo 0 r) : Complex.exp (l t)=F t := hExp ht
  let D := fun t : ℝ=>l (L*t)-(d:ℂ)*l t
  have hDc : ContinuousOn D (Ioo 0 (r/L)) :=
    (hl.comp (continuous_const.mul continuous_id).continuousOn hMap).sub
      (continuousOn_const.mul (hl.mono hSub))
  have hDE (t : ℝ) (ht : t∈Ioo 0 (r/L)) : Complex.exp (D t)=1 := by
    have ht' := hSub ht
    have hLt := hMap ht
    dsimp [D]
    rw [exp_sub,exp_nat_mul,hExp' _ ht',hExp' _ hLt,hEq t ht]
    exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mp ((zero_lt_one.trans (hNorm t ht')).ne')))
  let s := r/(2*L)
  have hs : s∈Ioo (0:ℝ) (r/L) := by
    constructor
    · positivity
    · have he : s=(r/L)/2 := by dsimp [s];ring
      rw [he];exact half_lt_self (div_pos hr hL0)
  let k := D s/(1-(d:ℂ))
  have hDen : (1:ℂ)-(d:ℂ)≠0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh;linarith
  have hkD : (1-(d:ℂ))*k=D s := by
    dsimp [k];field_simp
  have hDconst (t : ℝ) (ht : t∈Ioo 0 (r/L)) : D t=D s :=
    exp_fiber_const isPreconnected_Ioo hDc hDE ht hs
  have hkRe : k.re=0 := by
    have hDRe := congrArg norm (hDE s hs)
    rw [norm_exp,norm_one] at hDRe
    have hD0 : (D s).re=0 := Real.exp_injective (by rw [hDRe,Real.exp_zero])
    have he := congrArg Complex.re hkD
    simp only [sub_re,one_re,natCast_re,mul_re,sub_im,one_im,natCast_im,sub_self,zero_mul,sub_zero] at he
    exact (mul_eq_zero.1 (he.trans hD0)).resolve_left (sub_ne_zero.mpr hdR.ne)
  let u := Complex.exp k
  have hu : ‖u‖=1 := by rw [norm_exp,hkRe,Real.exp_zero]
  have huP : u^d=u := by
    dsimp [u];rw [←exp_nat_mul,show (d:ℂ)*k=k-D s by rw [←hkD];ring,exp_sub,hDE s hs,div_one]
  let W := fun t : ℝ=>l t-k
  have hWstep (t : ℝ) (ht : t∈Ioo 0 (r/L)) : W (L*t)=(d:ℂ)*W t := by
    have he := hDconst t ht
    dsimp [D] at he
    dsimp [W]
    linear_combination he-hkD
  have hWexp (t : ℝ) (ht : t∈Ioo 0 r) : Complex.exp (W t)*u=F t := by
    dsimp [W,u];rw [←exp_add,sub_add_cancel,hExp' _ ht]
  have hWRe : 0<(W s).re := by
    have he := congrArg norm (hExp (hSub hs))
    change ‖Complex.exp (l s)‖=‖F s‖ at he
    rw [norm_exp] at he
    have hlRe := Real.exp_lt_exp.mp (show Real.exp 0<Real.exp ((l s).re) by rw [Real.exp_zero,he];exact hNorm s (hSub hs))
    dsimp [W];rw [hkRe,sub_zero];exact hlRe
  have hs0 : 0<s := hs.1
  have hLs : L*s<r := by
    have he : L*s=r/2 := by dsimp [s];field_simp
    rw [he];exact half_lt_self hr
  have hFund : Icc s (L*s)⊆Ioo 0 r := fun t ht=>⟨hs0.trans_le ht.1,ht.2.trans_lt hLs⟩
  have hWc : ContinuousOn W (Ioo 0 r) := hl.sub continuousOn_const
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a:=s) (b:=L*s)).image_of_continuousOn (hWc.mono hFund)).isBounded.exists_norm_le
  have hM0 : 0≤M := (norm_nonneg _).trans (hM _ ⟨s,⟨le_rfl,le_mul_of_one_le_left hs0.le hL.le⟩,rfl⟩)
  have hPower (t : ℝ) (ht : t∈Icc s (L*s)) (n : ℕ) :
      W (t/L^n)=(((1/(d:ℝ))^n:ℝ):ℂ)*W t := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hLn : 1≤L^n := one_le_pow₀ hL.le
      have hLt : t/L^(n+1)≤s := by
        rw [pow_succ,mul_comm]
        apply (div_le_iff₀ (mul_pos hL0 (pow_pos hL0 _))).2
        calc t≤L*s := ht.2
          _≤s*(L*L^n) := by nlinarith [mul_nonneg hs0.le (mul_nonneg hL0.le (sub_nonneg.2 hLn))]
      have ht' : t/L^(n+1)∈Ioo (0:ℝ) (r/L) :=
        ⟨div_pos (hs0.trans_le ht.1) (pow_pos hL0 _),hLt.trans_lt hs.2⟩
      have he := hWstep _ ht'
      have hT : L*(t/L^(n+1))=t/L^n := by rw [pow_succ];field_simp
      rw [hT,ih] at he
      push_cast
      apply mul_left_cancel₀ hdC
      rw [←he]
      push_cast
      rw [pow_succ]
      field_simp [hdC] <;> ring
  have hRepresent (t : ℝ) (ht : t∈Ioo (0:ℝ) s) :
      ∃ n : ℕ,∃ a∈Icc s (L*s),t=a/L^n := by
    have hts : 0<t/s := div_pos ht.1 hs0
    have hts' : t/s<1 := (div_lt_one hs0).2 ht.2
    obtain ⟨k,hk⟩ := exists_mem_Ico_zpow hts hL
    have hk0 : k<0 := by
      by_contra! h
      have hZ : 1≤L^k := one_le_zpow₀ hL.le h
      exact (not_le_of_gt hts') (hZ.trans hk.1)
    let n := (-k).toNat
    have hn : (n:ℤ)=-k := Int.toNat_of_nonneg (by omega)
    have hkn : k=-(n:ℤ) := by omega
    have hkl : L^k=(L^n)⁻¹ := by rw [hkn,zpow_neg,zpow_natCast]
    have hku : L^(k+1)=L/(L^n) := by
      rw [zpow_add₀ hL0.ne',hkl,zpow_one,div_eq_mul_inv,mul_comm]
    let a := t*L^n
    have hp := pow_pos hL0 n
    have hkL := hk.1
    have hkU := hk.2
    rw [hkl] at hkL
    rw [hku] at hkU
    refine ⟨n,a,⟨?_,?_⟩,?_⟩
    · dsimp [a]
      rw [inv_eq_one_div,div_le_div_iff₀ hp hs0] at hkL
      simpa using hkL
    · dsimp [a]
      rw [div_lt_div_iff₀ hs0 hp] at hkU
      exact hkU.le
    · dsimp [a];field_simp
  have hLim : Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    let δ := (1/(d:ℝ))
    have hδ : 0<δ := by dsimp [δ];positivity
    have hδ1 : δ<1 := (div_lt_one (zero_lt_one.trans hdR)).2 hdR
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hδ.le hδ1).mul_const M
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((by simpa using hpow :
      Tendsto (fun n : ℕ=>δ^n*M) atTop (𝓝 0)).eventually (Iio_mem_nhds hε))
    let ρ := s/L^(N+1)
    have hρ : 0<ρ := div_pos hs0 (pow_pos hL0 _)
    have hρs : ρ≤s := div_le_self hs0.le (one_le_pow₀ hL.le)
    filter_upwards [Ioo_mem_nhdsGT hρ] with t ht
    obtain ⟨n,a,ha,he⟩ := hRepresent t ⟨ht.1,ht.2.trans_le hρs⟩
    have hn : N≤n := by
      by_contra! h
      have hPow : L^n≤L^(N+1) := pow_le_pow_right₀ hL.le (by omega)
      have htge : ρ≤t := by
        rw [he]
        exact (div_le_div_of_nonneg_left hs0.le (pow_pos hL0 _) hPow).trans
          (div_le_div_of_nonneg_right ha.1 (pow_nonneg hL0.le _))
      exact (not_le_of_gt ht.2) htge
    rw [dist_zero_right,he,hPower a ha n,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (hM _ ⟨a,ha,rfl⟩) (by positivity)).trans_lt (hN n hn)
  have hFundS:Ioo (0:ℝ) s⊆Ioo 0 r:=fun t ht=>⟨ht.1,ht.2.trans (hSub hs).2⟩
  have hRe(t:ℝ)(ht:t∈Ioo 0 r):0<(W t).re:=by
    have he:=congrArg norm (hWexp t ht)
    rw[norm_mul,norm_exp,hu,mul_one] at he
    exact Real.one_lt_exp_iff.1 (he.symm ▸ hNorm t ht)
  have hNF:(Icc s (L*s)).Nonempty:=⟨s,le_rfl,le_mul_of_one_le_left hs0.le hL.le⟩
  obtain ⟨a,ha,hmin⟩:=(isCompact_Icc (a:=s) (b:=L*s)).exists_isMinOn hNF
    (Complex.continuous_re.comp_continuousOn (hWc.mono hFund))
  let μ:ℝ:=(W a).re
  have hμ:0<μ:=hRe a (hFund ha)
  let C:=M/μ
  have hC:0≤C:=div_nonneg hM0 hμ.le
  have hBound(t:ℝ)(ht:t∈Ioo 0 s):‖W t‖≤C*(W t).re:=by
    obtain ⟨n,z,hz,he⟩:=hRepresent t ht
    have hR:μ≤(W z).re:=hmin hz
    have hM':‖W z‖≤M:=hM _ ⟨z,hz,rfl⟩
    have hCM:M=C*μ:=by dsimp[C];field_simp
    have hBase:‖W z‖≤C*(W z).re:=by
      calc
        ‖W z‖≤M:=hM'
        _=C*μ:=hCM
        _≤C*(W z).re:=mul_le_mul_of_nonneg_left hR hC
    have hScale:0≤(1/(d:ℝ))^n:=by positivity
    rw[he,hPower z hz n,norm_mul,norm_real,Real.norm_of_nonneg hScale,re_ofReal_mul]
    nlinarith only [mul_le_mul_of_nonneg_left hBase hScale]
  refine ⟨u,W,s,C,hu,huP,hs0,(hSub hs).2,hC,hWc.mono hFundS,hLim,?_,?_⟩
  · have hExpLim := (Complex.continuous_exp.continuousAt.tendsto.comp hLim).mul_const u
    have hSmall : ∀ᶠ t : ℝ in 𝓝[>] 0,t∈Ioo 0 r := Ioo_mem_nhdsGT hr
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0,Complex.exp (W t)*u=F t := hSmall.mono hWexp
    simpa using hExpLim.congr' he
  · intro t ht
    exact ⟨(hWexp t (hFundS ht)).symm,hRe t (hFundS ht),hBound t ht⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
