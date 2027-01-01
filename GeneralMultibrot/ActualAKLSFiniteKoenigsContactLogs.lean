/- One genuine Koenigs chart, inverse disk, cutoff and logarithmic
return step for an arbitrary finite family of actual accesses to
the same connected compact touching point. The local inverse
return relation is verified on the entire low round disk. -/
module
public import GeneralMultibrot.ActualAKLSLocalContactWindingBundle

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedPLYLin
open GeneralMultibrot.ActualLocalAccessLogExtension GeneralMultibrot.ActualInvariantAccessWinding
namespace GeneralMultibrot.ActualAKLSFiniteKoenigsContactLogs
set_option maxHeartbeats 4500000

theorem actual_finite_koenigs_common_access_logs
    {ι:Type*}[Fintype ι][Nonempty ι]
    {F:ℂ→ℂ}{x lam:ℂ}
    (hF:AnalyticAt ℂ F x)(hFx:F x=x)(hDer:HasDerivAt F lam x)(hRep:1<‖lam‖)
    {K:Set ℂ}(hK:IsCompact K)(hKc:IsPreconnected K)(hx:x∈K)(hKn:∃y∈K,y≠x)
    (A:ι→ℝ→ℂ)(hA:∀i,Continuous (A i))
    (hAL:∀i,Tendsto (A i) atBot (𝓝 x))
    {T₀:ℝ}(hAoff:∀i,∀t≤T₀,A i t∉K)
    (hAS:∀i,∀t≤T₀,F (A i t)=A i (t+1)):
    ∃ψ χ:ℂ→ℂ,∃R r:ℝ,∃T:ℝ,∃L:ι→ℝ→ℂ,∃v:ℂ,
      AnalyticAt ℂ ψ x∧ψ x=0∧HasDerivAt ψ 1 x∧
      AnalyticAt ℂ χ 0∧χ 0=x∧0<R∧0<r∧T≤T₀∧
      (∀z∈ball x R,AnalyticAt ℂ ψ z)∧InjOn ψ (ball x R)∧
      (∀z∈ball x R,χ (ψ z)=z∧ψ (F z)=lam*ψ z)∧
      (∀w∈ball (0:ℂ) r,AnalyticAt ℂ χ w)∧MapsTo χ (ball (0:ℂ) r) (ball x R)∧
      (∀w∈ball (0:ℂ) r,ψ (χ w)=w)∧
      (∀w∈ball (0:ℂ) r,F (χ ((exp v)⁻¹*w))=χ w)∧
      (∀i,Continuous (L i))∧exp v=lam∧0<v.re∧
      (∀i t,L i (t+1)=L i t+v)∧
      ∀i,∀t≤T,A i t∈ball x R∧exp (L i t)∈ball (0:ℂ) r∧
        exp (L i t)=ψ (A i t)∧χ (exp (L i t))=A i t:=by
  obtain ⟨ψ,hψ,hψ0,hψD,hψLin⟩:=koenigs hF hFx hDer hRep
  obtain ⟨χ,hχ,hχ0,hχD,hLeft,hRight⟩:=exists_local_inverse hψ hψ0 hψD one_ne_zero
  have hEv:∀ᶠ z in 𝓝 x,χ (ψ z)=z∧AnalyticAt ℂ ψ z∧ψ (F z)=lam*ψ z:=by
    filter_upwards [hLeft,hψ.eventually_analyticAt,hψLin] with z hz hc hlin
    exact ⟨hz,hc,hlin⟩
  obtain ⟨R,hR,hRB⟩:=Metric.mem_nhds_iff.1 hEv
  have hψInj:InjOn ψ (ball x R):=fun z hz w hw he=>by rw [←(hRB hz).1,←(hRB hw).1,he]
  have hψCont:ContinuousOn ψ (ball x R):=fun z hz=>(hRB hz).2.1.continuousAt.continuousWithinAt
  have hχT:Tendsto χ (𝓝 (0:ℂ)) (𝓝 x):=by simpa only [hχ0] using hχ.continuousAt.tendsto
  have hFT:Tendsto F (𝓝 x) (𝓝 x):=by simpa only [hFx] using hF.continuousAt.tendsto
  have hχEv:∀ᶠ w in 𝓝 (0:ℂ),χ w∈ball x R:=hχT.eventually (ball_mem_nhds x hR)
  have hFχEv:∀ᶠ w in 𝓝 (0:ℂ),F (χ w)∈ball x R:=(hFT.comp hχT).eventually (ball_mem_nhds x hR)
  have hχAll:∀ᶠ w in 𝓝 (0:ℂ),χ w∈ball x R∧F (χ w)∈ball x R∧ψ (χ w)=w∧AnalyticAt ℂ χ w:=by
    filter_upwards [hχEv,hFχEv,hRight,hχ.eventually_analyticAt] with w h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨r,hr,hrB⟩:=Metric.mem_nhds_iff.1 hχAll
  have hl0:lam≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans hRep).ne')
  have hContract:MapsTo (fun w:ℂ=>lam⁻¹*w) (ball (0:ℂ) r) (ball 0 r):=by
    intro w hw
    rw [mem_ball_zero_iff,norm_mul,norm_inv]
    have hN:‖w‖<r:=mem_ball_zero_iff.1 hw
    have hI:‖lam‖⁻¹<1:=(inv_lt_one₀ (zero_lt_one.trans hRep)).2 hRep
    exact (mul_le_of_le_one_left (norm_nonneg _) hI.le).trans_lt hN
  have hInvStep(w:ℂ)(hw:w∈ball (0:ℂ) r):F (χ (lam⁻¹*w))=χ w:=by
    have hs:=hContract hw
    apply hψInj (hrB hs).2.1 (hrB hw).1
    rw [(hRB (hrB hs).1).2.2,(hrB hs).2.2.1,(hrB hw).2.2.1,←mul_assoc,mul_inv_cancel₀ hl0,one_mul]
  obtain ⟨y,hy,hyx⟩:=hKn
  let δ:=min (R/2) (dist y x/2)
  have hδ:0<δ:=lt_min (by positivity) (half_pos (dist_pos.2 hyx))
  have hδR:δ<R:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδy:δ≤dist y x:=(min_le_right _ _).trans (by linarith [dist_nonneg (x:=y) (y:=x)])
  obtain ⟨K',hK'K,hK'c,hK'pc,hxK',hK'δ,z,hz,he⟩:=GeneralMultibrot.WholeCopy.bump
    hK hKc (u:=fun c:ℂ=>dist c x) (by fun_prop) hx hy (by simpa using hδ.le) hδy
  have hK'R:K'⊆ball x R:=fun z hz=>mem_ball.2 ((hK'δ z hz).trans_lt hδR)
  let K'' := ψ '' K'
  have hK''pc:IsPreconnected K'':=hK'pc.image _ (hψCont.mono hK'R)
  have hx'' : (0:ℂ)∈K'':=⟨x,hxK',hψ0⟩
  have hz'' : ψ z∈K'':=mem_image_of_mem ψ hz
  have hz0:ψ z≠0:=by
    intro h
    have e:z=x:=hψInj (hK'R hz) (mem_ball_self hR) (h.trans hψ0.symm)
    rw [e,dist_self] at he
    exact hδ.ne' he.symm
  have hψT:Tendsto ψ (𝓝 x) (𝓝 (0:ℂ)):=by simpa only [hψ0] using hψ.continuousAt.tendsto
  have hAEv:∀ᶠ t:ℝ in atBot,∀i:ι,A i t∈ball x R∧ψ (A i t)∈ball (0:ℂ) r:=by
    apply Filter.eventually_all.2
    intro i
    exact ((hAL i).eventually (ball_mem_nhds x hR)).and
      ((hψT.comp (hAL i)).eventually (ball_mem_nhds 0 hr))
  obtain ⟨T₁,hT₁⟩:=eventually_atBot.1 hAEv
  let T:=min T₀ T₁-2
  have hTT₀:T+1≤T₀:=by dsimp [T];linarith [min_le_left T₀ T₁]
  have hTT₁:T+1≤T₁:=by dsimp [T];linarith [min_le_right T₀ T₁]
  let η(i:ι):ℝ→ℂ:=ψ∘A i
  have hη(i:ι):ContinuousOn (η i) (Iic (T+1)):=hψCont.comp (hA i).continuousOn
    (fun t ht=>(hT₁ _ (ht.trans hTT₁) i).1)
  have hAvoid(i:ι)(t:ℝ)(ht:t≤T+1):η i t∉K'':=by
    rintro ⟨w,hw,e⟩
    change ψ w=ψ (A i t) at e
    exact hAoff i t (ht.trans hTT₀) (hψInj (hK'R hw) (hT₁ _ (ht.trans hTT₁) i).1 e ▸ hK'K hw)
  have hStep(i:ι)(t:ℝ)(ht:t≤T):η i (t+1)=lam*η i t:=by
    change ψ (A i (t+1))=lam*ψ (A i t)
    have ht':t≤T+1:=ht.trans (le_add_of_nonneg_right zero_le_one)
    rw [←hAS i t (ht'.trans hTT₀),(hRB (hT₁ t (ht'.trans hTT₁) i).1).2.2]
  have hLine(i:ι):∃L:ℝ→ℂ,∃v:ℂ,Continuous L∧exp v=lam∧
      (∀t,L (t+1)=L t+v)∧∀t≤T,exp (L t)=η i t:=
    actual_local_invariant_log_line (hη i)
      (fun t ht e=>hAvoid i t ht (e.symm ▸ hx'')) hl0 (hStep i)
  choose L v hLc hV hLS hLE using hLine
  let i₀:ι:=Classical.choice inferInstance
  have hv(i:ι):Real.exp (v i).re=‖lam‖:=by rw [←hV i,norm_exp]
  have hvpos:0<(v i₀).re:=(Real.one_lt_exp_iff).1 ((hv i₀).symm ▸ hRep)
  have hVE(i:ι):v i₀=v i:=actual_invariant_access_log_deck (hLc i₀) (hLc i)
    (hLS i₀) (hLS i) hvpos (Real.exp_injective ((hv i₀).trans (hv i).symm))
    ((hV i₀).trans (hV i).symm) hK''pc hx'' hz'' hz0
    (fun t ht=>hLE i₀ t ht ▸ hAvoid i₀ t (ht.trans (le_add_of_nonneg_right zero_le_one)))
    (fun t ht=>hLE i t ht ▸ hAvoid i t (ht.trans (le_add_of_nonneg_right zero_le_one)))
  have hTT:T≤T₀:=le_trans (le_add_of_nonneg_right zero_le_one) hTT₀
  refine ⟨ψ,χ,R,r,T,L,v i₀,hψ,hψ0,hψD,hχ,hχ0,hR,hr,hTT,
    fun z hz=>(hRB hz).2.1,hψInj,fun z hz=>⟨(hRB hz).1,(hRB hz).2.2⟩,
    fun w hw=>(hrB hw).2.2.2,fun w hw=>(hrB hw).1,
    fun w hw=>(hrB hw).2.2.1,?_,hLc,hV i₀,hvpos,?_,?_⟩
  · intro w hw
    rw [hV]
    exact hInvStep w hw
  · intro i t
    rw [hVE i]
    exact hLS i t
  · intro i t ht
    have hTt:t≤T₁:=ht.trans ((le_add_of_nonneg_right zero_le_one).trans hTT₁)
    have he:=hLE i t ht
    change exp (L i t)=ψ (A i t) at he
    refine ⟨(hT₁ t hTt i).1,he.symm ▸ (hT₁ t hTt i).2,he,?_⟩
    rw [he]
    exact (hRB (hT₁ t hTt i).1).1

end GeneralMultibrot.ActualAKLSFiniteKoenigsContactLogs
