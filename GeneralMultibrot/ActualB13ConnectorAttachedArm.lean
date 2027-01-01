/- A genuine common exterior connector supplies exactly ONE
integer adjustment of every subsequent marked arm. Its actual
positive log can be concatenated with the complete conical
arm log; the exact joined physical path is proper-homotopic
to the genuine standard high ray arm with that common shift. -/
module
public import GeneralMultibrot.ActualB13RelativeExteriorArmCap
public import GeneralMultibrot.ActualB13OneLandedExteriorLogClass
public import GeneralMultibrot.ActualB13ExteriorConnectorLog
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2500000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

theorem actual_connector_attached_high_arm {d:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {H A₀ B:ℝ}(hH:0<H)(hB:B∈landingAngles d hd c y)
    {Γ L G P:ℝ→ℂ}{S:ℂ}{k:ℤ}
    (hL:ContinuousOn L I₁)
    (hLP:∀t∈I₁,0<(L t).re∧globalChi d hd c (exp (L t))=Γ t)
    (hL0:L 0=(H:ℂ)+(2*Real.pi*A₀:ℝ)*I)
    (hL1:L 1=S+(k:ℂ)*(2*(Real.pi:ℂ)*I))
    (hG:ContinuousOn G I₁)(hG0:G 0=S)(hG1:G 1=(2*Real.pi*B:ℝ)*I)
    (hGP:∀t∈I₀,0<(G t).re)
    (hP:EqOn P (oneLandedExteriorLogPath hd c y G) I₁)
    {C:ℝ}(hC:0≤C)
    (hCone:∀ᶠ t in 𝓝[<] (1:ℝ),‖G t-(2*Real.pi*B:ℝ)*I‖≤C*(G t).re):
    Lnd (positivePostcritical d c)ᶜ (ActualB13LandedPathClass.join Γ P) (highPhysicalArm hd c y H A₀ (B+k)):=by
  let δ:ℂ:=(k:ℂ)*(2*(Real.pi:ℂ)*I)
  let A:ℂ:=(H:ℂ)+(2*Real.pi*A₀:ℝ)*I
  let B₀:ℂ:=(2*Real.pi*B:ℝ)*I
  let B₁:ℂ:=(2*Real.pi*(B+k):ℝ)*I
  have hExpδ:exp δ=1:=exp_eq_one_iff.2 ⟨k,rfl⟩
  have hδ:δ.re=0:=by simp[δ,mul_re,mul_im]
  have hBa:B₀+δ=B₁:=by dsimp[B₀,B₁,δ];push_cast;ring
  have hA:0<A.re:=by simpa[A,add_re,mul_re] using hH
  have hBRe:B₁.re=0:=by simp[B₁,mul_re]
  let G':ℝ→ℂ:=fun t=>G t+δ
  have hG'c:ContinuousOn G' I₁:=hG.add_const _
  have hG'0:G' 0=S+δ:=by rw[show G' 0=G 0+δ by rfl,hG0]
  have hG'1:G' 1=B₁:=by rw[show G' 1=G 1+δ by rfl,hG1];exact hBa
  have hG'pos:∀t∈I₀,0<(G' t).re:=by intro t ht;simpa[G',add_re,hδ] using hGP t ht
  let V:=ActualB13LandedPathClass.join L G'
  have hVc:ContinuousOn V I₁:=by
    have hLa:FullPath univ A (S+δ) L:=⟨hL,mapsTo_univ _ _,hL0,hL1⟩
    have hGa:FullPath univ (S+δ) B₁ G':=⟨hG'c,mapsTo_univ _ _,hG'0,hG'1⟩
    exact (hLa.cat hGa).1
  have hV0:V 0=A:=by dsimp[V];rw[join_zero];exact hL0
  have hV1:V 1=B₁:=by dsimp[V];rw[join_one];exact hG'1
  have hVP:∀t∈I₀,0<(V t).re:=by
    intro t ht
    by_cases e:t≤1/2
    · simp only[V,ActualB13LandedPathClass.join,if_pos e]
      exact (hLP _ ⟨by linarith[ht.1],by linarith⟩).1
    · simp only[V,ActualB13LandedPathClass.join,if_neg e]
      exact hG'pos _ ⟨by linarith[not_le.1 e],by linarith[ht.2]⟩
  have ht:Lnd (positivePostcritical d c)ᶜ
      (oneLandedExteriorLogPath hd c y V)
      (oneLandedExteriorLogPath hd c y (highLogArm H A₀ (B+k))):=by
    have hBland:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (exp B₁)) (𝓝[>]0) (𝓝 y):=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle (B+k))) (𝓝[>]0) (𝓝 y)
      rw[phaseAngle_add_int]
      exact hB
    have h1:Tendsto (fun t:ℝ=>2*t-1) (𝓝[<] (1:ℝ)) (𝓝[<] (1:ℝ)):=tendsto_nhdsWithin_iff.2 ⟨by
      have Hc:Continuous (fun t:ℝ=>2*t-1):=by fun_prop
      have HH:Tendsto (fun t:ℝ=>2*t-1) (𝓝 1) (𝓝 (2*1-1)):=Hc.continuousAt.tendsto
      have HH':Tendsto (fun t:ℝ=>2*t-1) (𝓝 (1:ℝ)) (𝓝 (1:ℝ)):=by norm_num at HH ⊢;exact HH
      exact HH'.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ t in 𝓝[<] (1:ℝ),t∈Iio 1 from self_mem_nhdsWithin).mono fun t ht=>by
        change 2*t-1<1
        have hlt:t<1:=ht
        linarith⟩
    have hConeV:∀ᶠ t in 𝓝[<] (1:ℝ),‖V t-B₁‖≤max C 1*(V t).re∧
        ‖highLogArm H A₀ (B+k) t-B₁‖≤max C 1*(highLogArm H A₀ (B+k) t).re:=by
      filter_upwards[h1.eventually hCone,
        (show ∀ᶠ t in 𝓝[<] (1:ℝ),t∈Ioo (1/2) 1 from Ioo_mem_nhdsLT (by norm_num))]
        with t ht ht'
      have hv:V t=G (2*t-1)+δ:=by simp only[V,ActualB13LandedPathClass.join,if_neg (not_le.2 ht'.1),G']
      have hVre:(V t).re=(G (2*t-1)).re:=by rw[hv,add_re,hδ,add_zero]
      have hVe:V t-B₁=G (2*t-1)-B₀:=by rw[hv,←hBa];ring
      constructor
      · rw[hVe,hVre]
        exact ht.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (hGP _ ⟨by linarith[ht'.1],by linarith[ht'.2]⟩).le)
      · rw[actual_highLogArm_tail H A₀ (B+k) ht'.1.le]
        change ‖((2*H*(1-t):ℝ):ℂ)+B₁-B₁‖≤max C 1*(((2*H*(1-t):ℝ):ℂ)+B₁).re
        rw[add_sub_cancel_right,add_re,hBRe,add_zero,ofReal_re,norm_real,Real.norm_of_nonneg
          (mul_nonneg (by positivity) (sub_nonneg.2 ht'.2.le))]
        exact le_mul_of_one_le_left (mul_nonneg (by positivity) (sub_nonneg.2 ht'.2.le)) (le_max_right _ _)
    exact actual_one_landed_exterior_log_class hd hc hA hBRe hBland hVc
      (actual_highLogArm_continuous H A₀ (B+k)).continuousOn hV0
      (actual_highLogArm_zero H A₀ (B+k)) hV1 (actual_highLogArm_one H A₀ (B+k))
      (fun t ht=>⟨hVP t ht,actual_highLogArm_pos hH ht.2⟩)
      (zero_le_one.trans (le_max_right _ _)) hConeV
  refine ht.congr ?_ (fun _ _=>rfl)
  intro t ht
  by_cases e:t=1
  · rw[e,show oneLandedExteriorLogPath hd c y V 1=y by simp[oneLandedExteriorLogPath],join_one,hP oI]
    simp[oneLandedExteriorLogPath]
  by_cases he:t≤1/2
  · simp only[oneLandedExteriorLogPath,e,ite_false,V,ActualB13LandedPathClass.join,if_pos he]
    exact (hLP _ ⟨by linarith[ht.1],by linarith⟩).2
  · have ht':2*t-1∈Icc (0:ℝ) 1:=⟨by linarith[not_le.1 he],by linarith[ht.2]⟩
    have hne:2*t-1≠1:=by intro HH;apply e;linarith
    simp only[oneLandedExteriorLogPath,e,ite_false,V,ActualB13LandedPathClass.join,if_neg he,G',exp_add,hExpδ,mul_one,
      hP ht',hne]

end GeneralMultibrot.ActualNormalizedFilledEnd
