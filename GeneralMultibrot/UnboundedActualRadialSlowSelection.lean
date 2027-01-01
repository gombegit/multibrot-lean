/- Actual normalized return along a positive 1/q multiplier radius:
arbitrarily close to the genuine root the exact rational index and
all cluster/rotation hypotheses select a slow canonical q-cycle.
The conclusion retains every orbit label and the fixed bin. -/
module
public import GeneralMultibrot.UnboundedActualRadialNormalizedFamily
public import GeneralMultibrot.UnboundedSiblingActualLabeledBin
public import GeneralMultibrot.UnboundedSiblingBlaschkeZeroScale
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.CriticalValueBlaschkeMotion
open UnboundedSiblingBlaschkePolynomials UnboundedComplexTransfer
open UnboundedSiblingBlaschkeModel UnboundedSiblingRootProduct
open UnboundedSiblingActualLabeledBin UnboundedSiblingCircleTracking UnboundedSiblingCircleLift
open ActualDynamicalRayOrder ActualCoLandingPeriod
set_option maxHeartbeats 3500000

theorem Family.radial_slow_selection {k p q:ℕ} (hk:0<k) (hq:2≤q)
    {H:Set ℂ}(F:Family (k+1) p H) (C:Ico (0:ℝ) 1→H)
    (hμ:∀ s:Ico (0:ℝ) 1,cycleMultiplier (k+1) (C s:ℂ) (F.a (C s)) p=(s:ℝ)*phaseAngle (1/(q:ℝ)))
    {ζ τ:ℝ} (hζ:0<ζ) (hτ:0<τ):
    ∃ (s:Ico (0:ℝ) 1) (η:ℂ) (P:Product k) (a:ℂ) (K:ℕ→ℤ) (j:ℤ),
      0<(s:ℝ) ∧ 1-τ<(s:ℝ) ∧ ‖η‖=1 ∧ η=F.u (C s)/‖F.u (C s)‖ ∧
      ‖a‖=1 ∧ P.B^[q] a=a ∧ P.densityIter a q<1+ζ ∧
      (∀ z∈closedBall (0:ℂ) 1,F.returnMap (C s) (η*z)=η*P.B z) ∧
      ∃ t:Ico (0:ℝ) 1,(t:ℝ)=‖F.u (C s)‖ ∧
        (∀ i<q,markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) t (K i)∈Ico (0:ℝ) 1) ∧
        (∀ i<q,phaseAngle (markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) t (K i))=P.B^[i] a) ∧
        ∀ u:Ico (0:ℝ) 1,
          (∀ i<q,markLift (d:=k+1) (q:=1) (by omega) one_pos (1/(q:ℝ)) u j <
            markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) u (K i) ∧
            markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) u (K i) <
            markLift (d:=k+1) (q:=1) (by omega) one_pos (1/(q:ℝ)) u (j+1)) ∧
          (∀ i l,i<l→l<q→markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) u (K i)<
            markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) u (K l)) ∧
          (∀ i<q,phaseAngle (liftReturn (k+1) (1/(q:ℝ)) u
            (markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) u (K i)))=
            phaseAngle (markLift (d:=k+1) (q:=q) (by omega) (by omega) (1/(q:ℝ)) u (K ((i+1)%q)))) := by
  have hd:2≤k+1:=by omega
  have hq0:0<q:=by omega
  let θ:ℝ:=1/(q:ℝ)
  let w:=phaseAngle θ
  have hwN:‖w‖=1:=norm_phaseAngle _
  have hw0:w≠0:=norm_ne_zero_iff.1 (by rw [hwN];exact one_ne_zero)
  have hwQ:w^q=1:=by
    rw [←phaseAngle_pow]
    have hqR:(q:ℝ)≠0:=by exact_mod_cast hq0.ne'
    dsimp [θ]
    rw [mul_div_cancel₀ _ hqR]
    rw [show (1:ℝ)=0+((1:ℤ):ℝ) by norm_num,phaseAngle_add_int]
    simp [phaseAngle]
  have hw1:w≠1:=by
    intro he
    have hEq:phaseAngle θ=phaseAngle 0:=by simpa [w,phaseAngle] using he
    obtain ⟨j,hj⟩:=phaseAngle_eq_iff.1 hEq
    have hθ:0<θ∧θ<1:=⟨by dsimp [θ];positivity,by dsimp [θ];exact (div_lt_one (by positivity:0<(q:ℝ))).2 (by exact_mod_cast (show 1<q by omega)) ⟩
    have hL:(0:ℤ)<j:=by exact_mod_cast (show (0:ℝ)<j by linarith [hj,hθ.1])
    have hH:j<1:=by exact_mod_cast (show (j:ℝ)<1 by linarith [hj,hθ.2])
    omega
  obtain ⟨ε,hε,hLabel⟩:=actual_slow_labeled_bin hk hq
  obtain ⟨A,B,hA,hB,hZeros⟩:=actual_root_zero_scale (k+1) hd
  let ρ:=‖1-w‖/2
  have hρ:0<ρ:=div_pos (norm_pos_iff.2 (sub_ne_zero.2 hw1.symm)) (by norm_num)
  let δ₀:=min ζ (min ((ε/(4*(q:ℝ)*(k:ℝ)))^2) ((1:ℝ)/4/(2*A+1)^2))/2
  have hδ₀:0<δ₀:=by dsimp [δ₀];positivity
  have hδζ:δ₀<ζ:=(div_lt_iff₀ (by norm_num : (0:ℝ)<2)).2
    ((min_le_left _ _).trans_lt (by linarith))
  have hδSq:δ₀≤(ε/(4*(q:ℝ)*(k:ℝ)))^2:=by
    dsimp [δ₀]
    have hh: min ζ (min ((ε/(4*(q:ℝ)*(k:ℝ)))^2) ((1:ℝ)/4/(2*A+1)^2))≤(ε/(4*(q:ℝ)*(k:ℝ)))^2:=
      (min_le_right _ _).trans (min_le_left _ _)
    nlinarith [sq_nonneg (ε/(4*(q:ℝ)*(k:ℝ)))]
  have hδDel:δ₀<(1:ℝ)/4/(2*A+1)^2:=by
    have hh:min ζ (min ((ε/(4*(q:ℝ)*(k:ℝ)))^2) ((1:ℝ)/4/(2*A+1)^2))≤(1:ℝ)/4/(2*A+1)^2:=
      (min_le_right _ _).trans (min_le_right _ _)
    dsimp [δ₀]
    linarith [show 0<(1:ℝ)/4/(2*A+1)^2 by positivity]
  have hSmall:(q:ℝ)*(k:ℝ)*Real.sqrt δ₀<ε/2:=by
    have hh:=Real.sqrt_le_sqrt hδSq
    rw [Real.sqrt_sq (by positivity:0≤ε/(4*(q:ℝ)*(k:ℝ)))] at hh
    have hqk:0<(q:ℝ)*(k:ℝ):=by positivity
    have hP:=mul_le_mul_of_nonneg_left hh hqk.le
    have he:(q:ℝ)*(k:ℝ)*(ε/(4*(q:ℝ)*(k:ℝ)))=ε/4:=by field_simp [show (q:ℝ)≠0 by positivity,show (k:ℝ)≠0 by positivity]
    rw [he] at hP
    linarith
  let S:ℝ→Ico (0:ℝ) 1:=fun t=>if ht:t∈Ico 0 1 then ⟨t,ht⟩ else ⟨0,by norm_num⟩
  let tR:ℝ→ℝ:=fun t=>‖F.u (C (S t))‖
  have hPos:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ioo 0 1:=Ioo_mem_nhdsLT zero_lt_one
  have hS(t:ℝ)(ht:t∈Ico 0 1):(S t:ℝ)=t:=by dsimp [S];rw [dif_pos ht]
  have hMulEv:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),cycleMultiplier (k+1) (C (S t):ℂ) (F.a (C (S t))) p=(t:ℂ)*w:=
    hPos.mono fun t ht=>by rw [hμ,hS _ (Ioo_subset_Ico_self ht)]
  have hMulLim:Tendsto (fun t:ℝ=>cycleMultiplier (k+1) (C (S t):ℂ) (F.a (C (S t))) p) (𝓝[<] (1:ℝ)) (𝓝 w):=by
    have ht:Tendsto (fun t:ℝ=>(t:ℂ)*w) (𝓝[<] (1:ℝ)) (𝓝 w):=by
      simpa using ((Complex.continuous_ofReal.continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul_const w
    exact ht.congr' (hMulEv.mono fun t ht=>ht.symm)
  have htRlim:Tendsto tR (𝓝[<] (1:ℝ)) (𝓝[<] (1:ℝ)):=F.critical_radius_tends_one hd (fun t=>C (S t)) (by simpa [hwN] using hMulLim.norm)
  have htRlim':Tendsto tR (𝓝[<] (1:ℝ)) (𝓝 1):=htRlim.mono_right nhdsWithin_le_nhds
  have hNearR:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),0<tR t ∧ tR t<1 ∧ 1-tR t<B ∧ (k:ℝ)*A*(1-tR t)<ρ:=by
    have h0 := htRlim'.eventually_const_lt (show (0:ℝ)<1 by norm_num)
    have h1:∀ᶠ t in 𝓝[<] (1:ℝ),tR t<1:=htRlim.eventually self_mem_nhdsWithin
    have h2 := (tendsto_const_nhds.sub htRlim').eventually_lt_const (show (1:ℝ)-1<B by simpa using hB)
    have h3 := ((tendsto_const_nhds.sub htRlim').const_mul ((k:ℝ)*A)).eventually_lt_const (show (k:ℝ)*A*((1:ℝ)-1)<ρ by simpa using hρ)
    exact h0.and (h1.and (h2.and h3))
  have hIndexEv:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),((k+1)^q:ℝ)/δ₀<2/(1-t^q)-1:=by
    have hL:Tendsto (fun t:ℝ=>(((k+1)^q:ℝ)/δ₀+1)*(1-t^q)) (𝓝[<] (1:ℝ)) (𝓝 0):=by
      have h':Continuous (fun t:ℝ=>(((k+1)^q:ℝ)/δ₀+1)*(1-t^q)):=by fun_prop
      simpa using h'.continuousAt (x:=(1:ℝ)) |>.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hPos,hL.eventually_lt_const (by norm_num: (0:ℝ)<2)] with t ht hi
    have hD:0<1-t^q:=sub_pos.2 (pow_lt_one₀ ht.1.le ht.2 hq0.ne')
    have hh:= (lt_div_iff₀ hD).2 hi
    linarith
  have hMuRot:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),∀ i<q,‖(cycleMultiplier (k+1) (C (S t):ℂ) (F.a (C (S t))) p)^i-phaseAngle ((i:ℝ)/q)‖<ε/2:=by
    have he(i:Fin q):∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),‖(cycleMultiplier (k+1) (C (S t):ℂ) (F.a (C (S t))) p)^i.val-phaseAngle ((i.val:ℝ)/q)‖<ε/2:=by
      have hAngle:w^i.val=phaseAngle ((i.val:ℝ)/q):=by rw [←phaseAngle_pow];dsimp [θ,w];congr 1;ring
      exact ((hMulLim.pow i.val).sub tendsto_const_nhds).norm.eventually_lt_const (by rw [hAngle,sub_self,norm_zero];positivity)
    filter_upwards [Filter.eventually_all.2 he] with t ht i hi
    exact ht ⟨i,hi⟩
  have hMuSep:∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),ρ≤‖1-cycleMultiplier (k+1) (C (S t):ℂ) (F.a (C (S t))) p‖:=
    ((tendsto_const_nhds.sub hMulLim).norm.eventually_const_lt (by dsimp [ρ] at hρ ⊢;linarith)).mono fun _ h=>h.le
  obtain ⟨s,hs,hsNear,hsIndex,hsMu,hsSep,hsClose⟩:=
    (hPos.and (hNearR.and (hIndexEv.and (hMuRot.and (hMuSep.and
      ((tendsto_id.mono_left nhdsWithin_le_nhds).eventually_const_lt (show 1-τ<1 by linarith))))))).exists
  let s':Ico (0:ℝ) 1:=S s
  have hsS:(s':ℝ)=s:=hS s (Ioo_subset_Ico_self hs)
  have hTrueMu:cycleMultiplier (k+1) (C s':ℂ) (F.a (C s')) p=(s:ℂ)*w:=by rw [hμ,hsS]
  have hNZ:cycleMultiplier (k+1) (C s':ℂ) (F.a (C s')) p≠0:=hTrueMu ▸ mul_ne_zero (by exact_mod_cast hs.1.ne') hw0
  obtain ⟨η,P,hη,hu0,hu1,hηE,hPmu,hPnorm,hPz,hPB,hG⟩:=F.normalized_closed_product hk (C s') hNZ
  have htR:tR s=‖F.u (C s')‖:=rfl
  have hμEq:P.μ=(s:ℂ)*w:=hPmu.trans hTrueMu
  have hρEq:P.μ/‖P.μ‖=w:=by rw [hμEq,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.1.le,hwN,mul_one];field_simp [hs.1.ne']
  have hPq:P.μ^q=(s^q:ℝ):=by rw [hμEq,mul_pow,hwQ,mul_one,Complex.ofReal_pow]
  let t:Ico (0:ℝ) 1:=⟨tR s,hsNear.1.le,hsNear.2.1⟩
  have hPzeros(j:Fin k):‖P.a j-1‖≤A*(1-(t:ℝ)) ∧ (1:ℝ)/4*(1-(t:ℝ))^2≤1-‖P.a j‖^2 ∧
      1-‖P.a j‖^2≤A*(1-(t:ℝ))^2:=by
    rw [hPz j]
    have hwj:ω j.succ≠(1:ℂ):=by
      intro he
      have h0:ω (0:Fin (k+1))=1:=by simp [ω,phaseAngle]
      have hh:=congrArg Fin.val (ω_inj (by omega) (he.trans h0.symm))
      simp at hh
    exact hZeros _ hsNear.1 hsNear.2.1 hsNear.2.2.1 _ (ω_pow (by omega) _) hwj
  have hPfamily(z:ℂ)(hz:z∈closedBall (0:ℂ) 1):P.B z=phaseAngle θ*complexReturn (k+1) ((t:ℝ):ℂ) z:=by
    rw [hPB z hz,hρEq]
  have hsQ:0<s^q:=pow_pos hs.1 _
  have hsQ1:s^q<1:=pow_lt_one₀ hs.1.le hs.2 hq0.ne'
  obtain ⟨a,K,j,ha,haP,haD,hRep,hLabels,hAll⟩:=hLabel P θ t hPfamily hsQ hsQ1 hδ₀ hPq hsIndex hSmall
    (fun i hi=>by rw [hPmu];exact hsMu i hi) hA (by norm_num:0<(1:ℝ)/4) hρ (sub_pos.2 hsNear.2.1)
    (by rw [hPmu];exact hsSep) (fun j=>(hPzeros j).1) (fun j=>(hPzeros j).2) hsNear.2.2.2 hδDel
  exact ⟨s',η,P,a,K,j,hsS ▸ hs.1,hsS ▸ hsClose,hη,hηE,ha,haP,haD.trans (by linarith),hG,
    t,rfl,hRep,hLabels,hAll⟩

end GeneralMultibrot.CriticalValueBlaschkeMotion
