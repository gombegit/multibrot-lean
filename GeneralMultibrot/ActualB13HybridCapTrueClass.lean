/- Genuine fixed-end cap class under a globally extended hybrid
homeomorphism. Both real endpoints use the SAME continuous
global exterior logarithm and the ACTUAL conical transformed
ray tails. Thus no extra deck twist is inserted. -/
module
public import GeneralMultibrot.ActualB13SharedLogConeMark
public import GeneralMultibrot.ActualB13FullExteriorLogPathClass
public import GeneralMultibrot.ActualB13PhysicalCapFromRayPt
public import GeneralMultibrot.ActualCanonicalExteriorPair
public import GeneralMultibrot.CanonicalIncidence
public import GeneralMultibrot.TauCeti.Topology.Order.ExtendIoo
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open scoped Real
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualRayReturnOrder
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3200000

def rankCapLog (A B:ℝ)(t:ℝ):ℂ:=(directCapPotential t:ℂ)+(2*Real.pi*directCapAngle A B t:ℝ)*I

theorem actual_hybrid_cap_true_class {d:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    {K:Set ℂ}(hK:K⊆filledJuliaSet d c)(J:ℂ≃ₜℂ)(hImg:J '' K=filledJuliaSet d a)
    {L:ℂ→ℂ}(hL:ContinuousOn L exteriorLogHalf)
    (hExp:∀z∈exteriorLogHalf,exp (L z)=globalPhi d hd a (J (globalChi d hd c (exp z))))
    (hPos:∀z∈exteriorLogHalf,0<(L z).re)
    {x y:ℂ}(hx:J x∉positivePostcritical d a)
    {A B U V:ℝ}
    (hStart:U∈landingAngles d hd a (J x))(hEnd:V∈landingAngles d hd a (J y))
    {r₀ r₁ C₀ C₁:ℝ}(hr₀:0<r₀)(hr₁:0<r₁)(hC₀:0≤C₀)(hC₁:0≤C₁)
    (hLim₀:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)) (𝓝[>]0)
      (𝓝 ((2*Real.pi*U:ℝ)*I)))
    (hLim₁:Tendsto (fun t:ℝ=>L ((t:ℂ)+(2*Real.pi*B:ℝ)*I)) (𝓝[>]0)
      (𝓝 ((2*Real.pi*V:ℝ)*I)))
    (hCone₀:∀t∈Ioo 0 r₀,‖L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)-(2*Real.pi*U:ℝ)*I‖≤
      C₀*(L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)).re)
    (hCone₁:∀t∈Ioo 0 r₁,‖L ((t:ℂ)+(2*Real.pi*B:ℝ)*I)-(2*Real.pi*V:ℝ)*I‖≤
      C₁*(L ((t:ℂ)+(2*Real.pi*B:ℝ)*I)).re):
    Lnd (positivePostcritical d a)ᶜ
      (J ∘ directPhysicalRankCap hd c x y A B 1)
      (directPhysicalRankCap hd a (J x) (J y) U V 1):=by
  let A₀:ℂ:=(2*Real.pi*U:ℝ)*I
  let A₁:ℂ:=(2*Real.pi*V:ℝ)*I
  have hA₀:A₀.re=0:=by simp[A₀,mul_re]
  have hA₁:A₁.re=0:=by simp[A₁,mul_re]
  let Z:=rankCapLog A B
  let W:=rankCapLog U V
  have hZC:Continuous Z:=by
    change Continuous (fun t:ℝ=>rankCapLog A B t)
    unfold rankCapLog directCapPotential directCapAngle
    fun_prop
  have hWC:Continuous W:=by
    change Continuous (fun t:ℝ=>rankCapLog U V t)
    unfold rankCapLog directCapPotential directCapAngle
    fun_prop
  have hRe(a b t:ℝ):(rankCapLog a b t).re=directCapPotential t:=by
    simp[rankCapLog,add_re,mul_re]
  have hZP:∀t∈Ioo (0:ℝ) 1,Z t∈exteriorLogHalf:=by
    intro t ht
    change 0<(rankCapLog A B t).re
    rw[hRe]
    exact (directCapPotential_mem ht).1
  have hW0:W 0=A₀:=by
    dsimp[W,rankCapLog,A₀]
    rw[(directCap_beg U V (s:=0) (by norm_num)).1,(directCap_beg U V (s:=0) (by norm_num)).2]
    simp
  have hW1:W 1=A₁:=by
    dsimp[W,rankCapLog,A₁]
    rw[(directCap_end U V (s:=1) (by norm_num)).1,(directCap_end U V (s:=1) (by norm_num)).2]
    simp
  have hLo:∀ᶠ t:ℝ in 𝓝[>]0,Z t=(t:ℂ)+(2*Real.pi*A:ℝ)*I:=by
    filter_upwards [show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 (1/3) from Ioo_mem_nhdsGT (by norm_num)] with t ht
    simp only[Z,rankCapLog,(directCap_beg A B ht.2.le).1,(directCap_beg A B ht.2.le).2]
  have hHi:∀ᶠ t:ℝ in 𝓝[<]1,Z t=((1-t:ℝ):ℂ)+(2*Real.pi*B:ℝ)*I:=by
    filter_upwards [show ∀ᶠ t:ℝ in 𝓝[<]1,t∈Ioo (2/3) 1 from Ioo_mem_nhdsLT (by norm_num)] with t ht
    simp only[Z,rankCapLog,(directCap_end A B ht.1.le).1,(directCap_end A B ht.1.le).2]
  have hOne:Tendsto (fun t:ℝ=>1-t) (𝓝[<]1) (𝓝[>]0):=by
    exact tendsto_nhdsWithin_iff.2 ⟨by
      have H:Continuous (fun t:ℝ=>1-t):=by fun_prop
      have HT:Tendsto (fun t:ℝ=>1-t) (𝓝 1) (𝓝 (1-1)):=H.continuousAt.tendsto
      simpa using HT.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ t:ℝ in 𝓝[<]1,t∈Iio 1 from self_mem_nhdsWithin).mono
        (fun t ht=>sub_pos.mpr ht)⟩
  let G:=TauCeti.extendIoo (0:ℝ) 1 A₀ A₁ (L∘Z)
  have hGC:ContinuousOn G (Icc 0 1):=TauCeti.continuousOn_Icc_extendIoo
    (hL.comp hZC.continuousOn hZP)
    (hLim₀.congr' (hLo.mono fun t ht=>congrArg L ht.symm))
    ((hLim₁.comp hOne).congr' (hHi.mono fun t ht=>congrArg L ht.symm))
  have hG0:G 0=A₀:=TauCeti.extendIoo_apply_of_le_left le_rfl
  have hG1:G 1=A₁:=TauCeti.extendIoo_apply_of_left_lt_of_right_le one_pos le_rfl
  have hGI:∀t∈Ioo (0:ℝ) 1,G t=L (Z t):=fun t ht=>TauCeti.extendIoo_apply_of_mem_Ioo ht
  have hGCone0:∀ᶠ t in 𝓝[>] (0:ℝ),‖G t-A₀‖≤max C₀ 1*(G t).re∧
      ‖W t-A₀‖≤max C₀ 1*(W t).re:=by
    have hE:∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 (min r₀ (1/3)):=Ioo_mem_nhdsGT (lt_min hr₀ (by norm_num))
    filter_upwards[hE] with t ht
    have hSmall:t<1/3:=ht.2.trans_le (min_le_right _ _)
    have hI:t∈Ioo (0:ℝ) 1:=⟨ht.1,hSmall.trans (by norm_num)⟩
    have hZt:Z t=(t:ℂ)+(2*Real.pi*A:ℝ)*I:=by
      simp only[Z,rankCapLog,(directCap_beg A B hSmall.le).1,(directCap_beg A B hSmall.le).2]
    have hWt:W t=(t:ℂ)+A₀:=by
      simp only[W,rankCapLog,A₀,(directCap_beg U V hSmall.le).1,(directCap_beg U V hSmall.le).2]
    constructor
    · rw[hGI _ hI,hZt]
      have hP:0≤(L ((t:ℂ)+(2*Real.pi*A:ℝ)*I)).re:=by
        rw[←hZt];exact (hPos _ (hZP t hI)).le
      exact (hCone₀ t ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)
    · rw[hWt,add_sub_cancel_right,add_re,hA₀,add_zero,ofReal_re,norm_real,Real.norm_of_nonneg ht.1.le]
      exact le_mul_of_one_le_left ht.1.le (le_max_right _ _)
  have hGCone1:∀ᶠ t in 𝓝[<] (1:ℝ),‖G t-A₁‖≤max C₁ 1*(G t).re∧
      ‖W t-A₁‖≤max C₁ 1*(W t).re:=by
    have hE:∀ᶠ t in 𝓝[<] (1:ℝ),(1-t)∈Ioo 0 (min r₁ (1/3)):=
      hOne.eventually (Ioo_mem_nhdsGT (lt_min hr₁ (by norm_num)))
    filter_upwards[hE] with t ht
    have hSmall:2/3<t:=by have hh:=ht.2.trans_le (min_le_right _ _);linarith
    have hI:t∈Ioo (0:ℝ) 1:=⟨(by linarith),by linarith[ht.1]⟩
    have hZt:Z t=((1-t:ℝ):ℂ)+(2*Real.pi*B:ℝ)*I:=by
      simp only[Z,rankCapLog,(directCap_end A B hSmall.le).1,(directCap_end A B hSmall.le).2]
    have hWt:W t=((1-t:ℝ):ℂ)+A₁:=by
      simp only[W,rankCapLog,A₁,(directCap_end U V hSmall.le).1,(directCap_end U V hSmall.le).2]
    constructor
    · rw[hGI _ hI,hZt]
      have hP:0≤(L (((1-t:ℝ):ℂ)+(2*Real.pi*B:ℝ)*I)).re:=by
        rw[←hZt];exact (hPos _ (hZP t hI)).le
      exact (hCone₁ _ ⟨ht.1,ht.2.trans_le (min_le_left _ _)⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hP)
    · rw[hWt,add_sub_cancel_right,add_re,hA₁,add_zero,ofReal_re,norm_real,Real.norm_of_nonneg ht.1.le]
      exact le_mul_of_one_le_left ht.1.le (le_max_right _ _)
  have hGpos:∀t∈Ioo (0:ℝ) 1,0<(G t).re∧0<(W t).re:=by
    intro t ht
    rw[hGI _ ht]
    exact ⟨hPos _ (hZP t ht),by rw[hRe];exact (directCapPotential_mem ht).1⟩
  have hLand0:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (exp A₀)) (𝓝[>]0) (𝓝 (J x)):=hStart
  have hLand1:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (exp A₁)) (𝓝[>]0) (𝓝 (J y)):=hEnd
  have hClass:=actual_full_landed_exterior_log_class hd ha hx hA₀ hA₁ hLand0 hLand1 hGC hWC.continuousOn
    hG0 hW0 hG1 hW1 hGpos (zero_le_one.trans (le_max_right _ _)) (zero_le_one.trans (le_max_right _ _))
    hGCone0 hGCone1
  let Ec:=actual_global_exterior_pair hd hc
  let Ea:=actual_global_exterior_pair hd ha
  refine hClass.congr ?_ ?_
  · intro t ht
    rcases ht.1.eq_or_lt with rfl|ht0
    · simp[completedExteriorLogPath,directPhysicalRankCap,Function.comp_def]
    rcases ht.2.eq_or_lt with rfl|ht1
    · simp[completedExteriorLogPath,directPhysicalRankCap,Function.comp_def]
    have hI:t∈Ioo (0:ℝ) 1:=⟨ht0,ht1⟩
    have hE:exp (Z t)∈GeneralMultibrot.ExteriorWinding.exterior:=by
      change 1<‖exp (Z t)‖
      rw[norm_exp,Real.one_lt_exp_iff]
      exact hZP t hI
    have hY:J (globalChi d hd c (exp (Z t)))∈(filledJuliaSet d a)ᶜ:=by
      intro hy
      obtain ⟨u,hu,he⟩:=(hImg.symm ▸ hy:J (globalChi d hd c (exp (Z t)))∈J '' K)
      exact Ec.phi_maps hE (J.injective he ▸ hK hu)
    simp only[completedExteriorLogPath,directPhysicalRankCap,Function.comp_def,ne_of_gt ht0,ne_of_lt ht1,
      if_false,one_mul,hGI _ hI,hExp _ (hZP t hI),Ea.right _ hY]
    dsimp[Z,rankCapLog,directPhysicalStrip,rayPt,phaseAngle]
    rw[exp_add,←ofReal_exp]
  · intro t ht
    rcases ht.1.eq_or_lt with rfl|ht0
    · simp[completedExteriorLogPath,directPhysicalRankCap]
    rcases ht.2.eq_or_lt with rfl|ht1
    · simp[completedExteriorLogPath,directPhysicalRankCap]
    simp only[completedExteriorLogPath,directPhysicalRankCap,ne_of_gt ht0,ne_of_lt ht1,if_false,one_mul]
    dsimp[W,rankCapLog,directPhysicalStrip,rayPt,phaseAngle]
    rw[exp_add,←ofReal_exp]

end GeneralMultibrot.ActualNormalizedFilledEnd
