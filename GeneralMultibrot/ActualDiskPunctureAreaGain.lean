/- Actual upper hyperbolic area gain of a finitely punctured disk.
Drach arXiv:2611.17326 Lemma 2 needs only this one-sided bound.
A compact exhaustion, exact puncture gradient, genuine radial
cutoffs and the actual uniform outer density ratio close the proof. -/
module
public import GeneralMultibrot.ActualDiskPunctureFrame
public import GeneralMultibrot.ActualDiskPunctureOuterLimit

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric MeasureTheory Function
open scoped Real ENNReal
namespace GeneralMultibrot.ActualDiskPunctureAreaGain
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.ActualDiskPunctureCurvature
open GeneralMultibrot.ActualDiskPunctureOuterLimit
open GeneralMultibrot.ActualRadialOuterCutoff
open GeneralMultibrot.ActualDiskPunctureFrame
set_option maxHeartbeats 4000000

/-- Simultaneously choose all true puncture cutoffs disjoint, contained
inside the fixed inner radius and avoiding an arbitrary compact test set.
The actual cusp-gradient error is uniform on every selected shell. -/
theorem exists_puncture_frame (Q:Finset ℂ)(hQ:(Q:Set ℂ)⊆D)
    (T:Shell)(hQT:∀q∈Q,‖q‖<T.a) {K:Set ℂ}(hK:IsCompact K)(hKX:K⊆X Q)
    {δ:ℝ}(hδ:0<δ):
    ∃h:ℝ,Frame Q T h∧
       (∀z∈K,∀q∈Q,2*h≤‖z-q‖)∧
       (∀q∈Q,∀z:ℂ,h≤‖z-q‖→‖z-q‖≤2*h→‖(z-q)*W (u Q) z+1‖≤δ):=by
  let h:ℕ→ℝ:=fun k=>1/((k:ℝ)+1)
  have ht:Tendsto h atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have h2t:Tendsto (fun k=>2*h k) atTop (𝓝 0):=by simpa using ht.const_mul 2
  have h4t:Tendsto (fun k=>4*h k) atTop (𝓝 0):=by simpa using ht.const_mul 4
  have hpos(k:ℕ):0<h k:=by dsimp [h];positivity
  have hSep:∀ᶠ k:ℕ in atTop,∀q∈Q,∀p∈Q,q≠p→4*h k≤‖q-p‖:=by
    refine (Finset.eventually_all Q).2 fun q hq=>(Finset.eventually_all Q).2 fun p hp=>?_
    by_cases he:q=p
    · exact Eventually.of_forall (fun _ h=>False.elim (h he))
    · filter_upwards [h4t.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 he))] with k hk _ using hk.le
  have hInner:∀ᶠ k:ℕ in atTop,∀q∈Q,‖q‖+2*h k<T.a:=by
    refine (Finset.eventually_all Q).2 fun q hq=>?_
    filter_upwards [h2t.eventually_lt_const (sub_pos.mpr (hQT q hq))] with k hk
    linarith
  have hAway:∀ᶠ k:ℕ in atTop,∀q∈Q,∀z∈K,2*h k≤‖z-q‖:=by
    refine (Finset.eventually_all Q).2 fun q hq=>?_
    have he:q∉K:=fun hqK=>(hKX hqK).2 hq
    obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.1 hK.isClosed.isOpen_compl q he
    filter_upwards [h2t.eventually_lt_const hr] with k hk z hz
    have hzr:r≤‖z-q‖:=by
      by_contra! h
      exact (hball (mem_ball_iff_norm.2 h)) hz
    exact hk.le.trans hzr
  have hGradient:∀ᶠ k:ℕ in atTop,∀q∈Q,∀z:ℂ,
      h k≤‖z-q‖→‖z-q‖≤2*h k→‖(z-q)*W (u Q) z+1‖≤δ:=by
    refine (Finset.eventually_all Q).2 fun q hq=>?_
    have h1:=Metric.tendsto_nhds.1 (u_cusp_gradient Q hq (hQ hq)) δ hδ
    rw [eventually_nhdsWithin_iff,Metric.eventually_nhds_iff] at h1
    obtain ⟨r,hr,h1⟩:=h1
    filter_upwards [h2t.eventually_lt_const hr] with k hk z hLo hHi
    have H:=h1 (y:=z) (by rw [dist_eq_norm];linarith) fun hq0=>by
      rw [mem_singleton_iff.1 hq0,sub_self,norm_zero] at hLo
      linarith [hpos k]
    rw [dist_eq_norm,sub_neg_eq_add] at H
    exact H.le
  obtain ⟨k,hk⟩:=(hSep.and (hInner.and (hAway.and hGradient))).exists
  exact ⟨h k,⟨hpos k,hk.1,hk.2.1⟩,fun z hz q hq=>hk.2.2.1 q hq z hz,hk.2.2.2⟩

/-- Genuine one-sided area gain on every compact subset, quantified
with an arbitrary error and then closed by the Archimedean order. -/
theorem actual_compact_disk_puncture_area_gain (Q:Finset ℂ)(hQ:(Q:Set ℂ)⊆D)
    {K:Set ℂ}(hK:IsCompact K)(hKX:K⊆X Q):
    (∫z in K,gain Q z)≤2*Real.pi*(Q.card:ℝ):=by
  by_cases hN:K.Nonempty
  · obtain ⟨p,hp,hP⟩:=hK.exists_isMaxOn hN continuous_norm.continuousOn
    have hpNorm:‖p‖<1:=mem_ball_zero_iff.1 (hKX hp).1
    obtain ⟨r,hr,hr1,hQr⟩:=punctures_inside_smaller_disk Q hQ
    let a:ℝ:=max r ((1+‖p‖)/2)
    have ha:0<a:=hr.trans_le (le_max_left _ _)
    have ha1:a<1:=max_lt hr1 (by linarith)
    have hQa:∀q∈Q,‖q‖<a:=fun q hq=>(hQr q hq).trans_le (le_max_left _ _)
    have hKa:∀z∈K,‖z‖<a:=by
      intro z hz
      have H:‖z‖≤‖p‖:=hP hz
      exact lt_of_lt_of_le (by linarith) (le_max_right r ((1+‖p‖)/2))
    let b:ℝ:=(1-a)/4
    have hb:0<b:=by dsimp [b];positivity
    have ha2:a+2*b<1:=by dsimp [b];linarith
    refine le_of_forall_pos_le_add fun θ hθ=>?_
    let ε:ℝ:=θ*b/(8*Real.pi)
    let δ:ℝ:=θ/(8*Real.pi*((Q.card:ℝ)+1))
    have hε:0<ε:=by dsimp [ε];positivity
    have hδ:0<δ:=by dsimp [δ];positivity
    obtain ⟨R,hR,hR1,hRsmall⟩:=actual_disk_puncture_outer_ratio_limit Q hQ ε hε
    let c:ℝ:=(1+max R (a+2*b))/2
    have hmax:max R (a+2*b)<1:=max_lt hR1 ha2
    have hc1:c<1:=by dsimp [c];linarith
    have hcMax:max R (a+2*b)<c:=by dsimp [c];linarith
    have hcR:R<c:=(le_max_left R (a+2*b)).trans_lt hcMax
    have hcA:a+2*b<c:=(le_max_right R (a+2*b)).trans_lt hcMax
    let e:ℝ:=(1-c)/2
    have he:0<e:=by dsimp [e];linarith
    have hce:c+e<1:=by dsimp [e];linarith
    let T:Shell:=⟨a,b,c,e,ha,hb,he,by linarith,hce⟩
    have hQT:∀q∈Q,‖q‖<T.a:=hQa
    obtain ⟨h,F,hAway,hCusp⟩:=exists_puncture_frame Q hQ T hQT hK hKX hδ
    have hSmall:∀z:ℂ,T.c≤‖z‖→‖z‖≤T.c+T.e→u Q z≤ε:=
      fun z hL hU=>(hRsmall z (hcR.trans_le hL) (hU.trans_lt hce)).2.2.le
    have hGain:=F.test_gain_upper hε.le hδ.le hSmall hCusp
    have hmass:b≤T.mass:=by
      have H:=T.mass_lower
      dsimp [T] at H
      linarith
    have hErrO:ε*2*Real.pi/T.mass≤θ/4:=by
      apply (div_le_iff₀ T.mass_pos).2
      have H:ε*2*Real.pi=θ*b/4:=by dsimp [ε];field_simp [Real.pi_ne_zero] <;> ring
      rw [H]
      nlinarith [mul_le_mul_of_nonneg_left hmass hθ.le]
    have hErrI:(Q.card:ℝ)*(2*Real.pi*δ)≤θ/4:=by
      have H:2*Real.pi*δ=θ/(4*((Q.card:ℝ)+1)):=by
        dsimp [δ]
        field_simp [Real.pi_ne_zero,(show (Q.card:ℝ)+1≠0 by positivity)]
        <;> ring
      rw [H,←mul_div_assoc]
      apply (div_le_iff₀ (show 0<4*((Q.card:ℝ)+1) by positivity)).2
      nlinarith
    have hOne:∀z∈K,phi Q T h z=1:=fun z hz=>by
      rw [F.away (hAway z hz),show T.physical z=T.cut ‖z‖ from rfl,T.cut_one (hKa z hz).le]
    calc
      _=∫z in K,phi Q T h z*gain Q z:=by
        apply setIntegral_congr_fun hK.measurableSet
        intro z hz
        change gain Q z=phi Q T h z*gain Q z
        rw [hOne z hz,one_mul]
      _≤∫z,phi Q T h z*gain Q z:=setIntegral_le_integral F.test_gain_integrable
        (Eventually.of_forall F.test_gain_nonneg)
      _≤ε*2*Real.pi/T.mass+(Q.card:ℝ)*(2*Real.pi+2*Real.pi*δ):=hGain
      _=ε*2*Real.pi/T.mass+(Q.card:ℝ)*(2*Real.pi*δ)+2*Real.pi*(Q.card:ℝ):=by ring
      _≤2*Real.pi*(Q.card:ℝ)+θ:=by linarith [hErrO,hErrI,hθ.le]
  · have hE:K=∅:=Set.not_nonempty_iff_eq_empty.1 hN
    rw [hE,setIntegral_empty]
    positivity

def compactExhaustion (Q:Finset ℂ)(n:ℕ):Set ℂ:=
  closedBall 0 (1-1/((n:ℝ)+1))∩{z:ℂ|∀q∈Q,1/((n:ℝ)+1)≤‖z-q‖}

theorem exhaustion_compact (Q:Finset ℂ)(n:ℕ):IsCompact (compactExhaustion Q n):=by
  have hC:IsClosed {z:ℂ|∀q∈Q,1/((n:ℝ)+1)≤‖z-q‖}:=by
    simp only [ofPred_forall]
    exact isClosed_biInter fun q _=>isClosed_le continuous_const (by fun_prop)
  exact (isCompact_closedBall _ _).inter_right hC

theorem exhaustion_sub (Q:Finset ℂ)(n:ℕ):compactExhaustion Q n⊆X Q:=by
  intro z hz
  obtain ⟨hL,hU⟩:=hz
  have hPos:0<1/((n:ℝ)+1):=by positivity
  refine ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hL).trans_lt (by linarith)),?_⟩
  intro he
  have H:=hU z he
  rw [sub_self,norm_zero] at H
  linarith

theorem exhaustion_mono (Q:Finset ℂ):Monotone (compactExhaustion Q):=by
  intro n m hnm z hz
  have H:1/((m:ℝ)+1)≤1/((n:ℝ)+1):=one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)
  exact ⟨mem_closedBall_zero_iff.2 ((mem_closedBall_zero_iff.1 hz.1).trans (by linarith)),
    fun q hq=>H.trans (hz.2 q hq)⟩

theorem exhaustion_union (Q:Finset ℂ):(⋃n,compactExhaustion Q n)=X Q:=by
  apply subset_antisymm
  · exact iUnion_subset (exhaustion_sub Q)
  · intro z hz
    let a:ℕ→ℝ:=fun n=>1/((n:ℝ)+1)
    have ht:Tendsto a atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    have hR:0<1-‖z‖:=sub_pos.mpr (mem_ball_zero_iff.1 hz.1)
    have hE:∀ᶠ n in atTop,∀q∈Q,a n≤‖z-q‖:=by
      refine (Finset.eventually_all Q).2 fun q hq=>?_
      have hne:z≠q:=fun h=>hz.2 (h.symm ▸ hq)
      exact (ht.eventually_lt_const (norm_pos_iff.2 (sub_ne_zero.2 hne))).mono fun _ h=>h.le
    obtain ⟨n,hn⟩:=((ht.eventually_lt_const hR).and hE).exists
    exact mem_iUnion.2 ⟨n,mem_closedBall_zero_iff.2 (by change ‖z‖≤1-a n;linarith [hn.1]),hn.2⟩

/-- Drach Lemma 2 for the actual unit disk and any finite puncture
set: upper hyperbolic area gain, expressed as an integral of the
nonnegative density difference (not difference of infinite integrals). -/
theorem actual_finite_puncture_disk_area_gain (Q:Finset ℂ)(hQ:(Q:Set ℂ)⊆D):
    (∫⁻z in X Q,ENNReal.ofReal (gain Q z))≤ENNReal.ofReal (2*Real.pi*(Q.card:ℝ)):=by
  rw [←exhaustion_union Q,setLIntegral_iUnion_of_directed _
    ((exhaustion_mono Q).directed_le)]
  apply iSup_le
  intro n
  have hK:=exhaustion_compact Q n
  have hKX:=exhaustion_sub Q n
  have hInt:IntegrableOn (gain Q) (compactExhaustion Q n):=
    ((gain_cont Q).mono hKX).integrableOn_compact hK
  have hP:0≤ᵐ[volume.restrict (compactExhaustion Q n)] gain Q:=by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz using gain_nonneg Q (hKX hz)
  rw [←ofReal_integral_eq_lintegral_ofReal hInt hP]
  exact ENNReal.ofReal_le_ofReal (actual_compact_disk_puncture_area_gain Q hQ hK hKX)

end GeneralMultibrot.ActualDiskPunctureAreaGain
