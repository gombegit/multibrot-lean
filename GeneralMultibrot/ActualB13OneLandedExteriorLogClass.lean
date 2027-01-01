/- Exact one-landed-end exterior homotopy: two complete real
logarithmic paths share their actual positive-height starting
coordinate and their literal real lower mark. Only the terminal
end needs the genuine non-tangential landing cone. -/
module
public import GeneralMultibrot.ActualB13ConeProjectionLimit
public import GeneralMultibrot.ActualB13LandedPathClassCore
public import GeneralMultibrot.ActualB13PostcriticalAvoidanceCore
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3200000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

def oneLandedExteriorLogPath {d:ℕ}(hd:2≤d)(c y:ℂ)(G:ℝ→ℂ)(t:ℝ):ℂ:=
  if t=1 then y else globalChi d hd c (exp (G t))

theorem actual_one_landed_exterior_log_class {d:ℕ}(hd:2≤d){c y A B:ℂ}
    (hc:c∈multibrotSet d)(hA:0<A.re)(hB:B.re=0)
    (hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (exp B)) (𝓝[>]0) (𝓝 y))
    {G J:ℝ→ℂ}(hG:ContinuousOn G I₁)(hJ:ContinuousOn J I₁)
    (hG0:G 0=A)(hJ0:J 0=A)(hG1:G 1=B)(hJ1:J 1=B)
    (hPos:∀t∈I₀,0<(G t).re∧0<(J t).re)
    {C:ℝ}(hC:0≤C)
    (hCone:∀ᶠ t in 𝓝[<] (1:ℝ),‖G t-B‖≤C*(G t).re∧‖J t-B‖≤C*(J t).re):
    Lnd (positivePostcritical d c)ᶜ (oneLandedExteriorLogPath hd c y G)
      (oneLandedExteriorLogPath hd c y J):=by
  let U:=I₁×ˢI₁
  let V:=I₁×ˢI₀
  let E:=I₁×ˢ({1}:Set ℝ)
  let W:=fun q:ℝ×ℝ=>((1-q.1:ℝ):ℂ)*G q.2+(q.1:ℂ)*J q.2
  let R:=fun q:ℝ×ℝ=>globalChi d hd c (exp (W q))
  let H:=fun q:ℝ×ℝ=>if q.2=1 then y else R q
  have hSnd:MapsTo Prod.snd U I₁:=fun _ h=>h.2
  have hW:ContinuousOn W U:=by
    exact ((continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn.mul
      (hG.comp continuous_snd.continuousOn hSnd)).add
      ((continuous_ofReal.comp continuous_fst).continuousOn.mul
      (hJ.comp continuous_snd.continuousOn hSnd))
  have hRe(q:ℝ×ℝ):(W q).re=(1-q.1)*(G q.2).re+q.1*(J q.2).re:=by
    simp only[W,Complex.add_re,Complex.re_ofReal_mul]
  have hPosW(q:ℝ×ℝ)(hq:q∈V):0<(W q).re:=by
    rw[hRe]
    by_cases e:q.1=0
    · simpa[e] using (hPos q.2 hq.2).1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hq.1.2) (hPos q.2 hq.2).1.le)
        (mul_pos (lt_of_le_of_ne hq.1.1 (Ne.symm e)) (hPos q.2 hq.2).2)
  have hVU:V⊆U:=prod_mono_right Ico_subset_Icc_self
  have hDom(q:ℝ×ℝ)(hq:q∈V):(c,exp (W q))∈dynamicalRound d:=by
    change Real.exp (greenPotential d c 0)<‖exp (W q)‖
    rw[greenPotential_zero_of_mem hd hc,Real.exp_zero,norm_exp,Real.one_lt_exp_iff]
    exact hPosW q hq
  have hR:ContinuousOn R V:=(globalChart d hd).chi_cont.comp
    (continuousOn_const.prodMk (continuous_exp.comp_continuousOn (hW.mono hVU))) hDom
  have hEq(q:ℝ×ℝ)(hq:q∈V):H q=R q:=by simp[H,ne_of_lt hq.2.2]
  have hHV:ContinuousOn H V:=hR.congr hEq
  have hW0(s:ℝ):W (s,0)=A:=by simp[W,hG0,hJ0];ring
  have hW1(s:ℝ):W (s,1)=B:=by simp[W,hG1,hJ1];ring
  have hL(q:ℝ×ℝ)(hq:q∈U)(h:q.2=1):Tendsto H (𝓝[V] q) (𝓝 y):=by
    have hT:Tendsto W (𝓝[V] q) (𝓝 B):=by
      have he:W q=B:=by rcases q with ⟨s,t⟩;dsimp at h;subst t;exact hW1 s
      rw[←he];exact (hW q hq).mono_left (nhdsWithin_mono _ hVU)
    have hS:Tendsto Prod.snd (𝓝[V] q) (𝓝[<] (1:ℝ)):=tendsto_nhdsWithin_iff.2 ⟨
      by rw[←h];exact continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ z in 𝓝[V] q,z∈V from self_mem_nhdsWithin).mono fun _ hz=>hz.2.2⟩
    have hv:‖exp B‖=1:=by rw[norm_exp,hB,Real.exp_zero]
    have hSub:Tendsto (fun q=>W q-B) (𝓝[V] q) (𝓝 0):=by simpa using hT.sub_const B
    have hConeW:∀ᶠ z in 𝓝[V] q,0<(W z-B).re∧‖W z-B‖≤C*(W z-B).re:=by
      filter_upwards[self_mem_nhdsWithin,hS.eventually hCone] with z hz hzC
      rw[sub_re,hB,sub_zero]
      refine ⟨hPosW z hz,?_⟩
      have hSplit:W z-B=((1-z.1:ℝ):ℂ)*(G z.2-B)+(z.1:ℂ)*(J z.2-B):=by dsimp[W];push_cast;ring
      calc
        ‖W z-B‖≤‖((1-z.1:ℝ):ℂ)*(G z.2-B)‖+‖(z.1:ℂ)*(J z.2-B)‖:=by rw[hSplit];exact norm_add_le _ _
        _=(1-z.1)*‖G z.2-B‖+z.1*‖J z.2-B‖:=by
          rw[norm_mul,norm_mul,norm_real,norm_real,Real.norm_of_nonneg (sub_nonneg.2 hz.1.2),
            Real.norm_of_nonneg hz.1.1]
        _≤(1-z.1)*(C*(G z.2).re)+z.1*(C*(J z.2).re):=add_le_add
          (mul_le_mul_of_nonneg_left hzC.1 (sub_nonneg.2 hz.1.2))
          (mul_le_mul_of_nonneg_left hzC.2 hz.1.1)
        _=C*(W z).re:=by rw[hRe];ring
    have hL:=actual_cone_projection_tendsto hd hc hv hLand hC hSub hConeW
    refine hL.congr' ?_
    filter_upwards[self_mem_nhdsWithin] with z hz
    rw[hEq z hz]
    change globalChi d hd c (exp (W z-B)*exp B)=globalChi d hd c (exp (W z))
    rw[←exp_add,sub_add_cancel]
  have hUnion:U=V∪E:=by
    ext q
    constructor
    · intro hq
      by_cases e:q.2=1
      · exact Or.inr ⟨hq.1,e⟩
      · exact Or.inl ⟨hq.1,hq.2.1,lt_of_le_of_ne hq.2.2 e⟩
    · rintro (h|h)
      · exact hVU h
      · exact ⟨h.1,(mem_singleton_iff.1 h.2).symm ▸ oI⟩
  have hCont:ContinuousOn H U:=by
    intro q hq
    by_cases h:q.2=1
    · have he:H q=y:=if_pos h
      rw[ContinuousWithinAt,he,hUnion,nhdsWithin_union,tendsto_sup]
      refine ⟨hL q hq h,?_⟩
      exact (show Tendsto (fun _:ℝ×ℝ=>y) (𝓝[E] q) (𝓝 y) from tendsto_const_nhds).congr'
        ((show ∀ᶠ z in 𝓝[E] q,z∈E from self_mem_nhdsWithin).mono fun z hz=>by simp[H,mem_singleton_iff.1 hz.2])
    · have hlt:q.2<1:=lt_of_le_of_ne hq.2.2 h
      have h:=hHV q ⟨hq.1,hq.2.1,hlt⟩
      have he:V=U∩(Prod.snd ⁻¹' Iio 1):=by
        ext z
        exact ⟨fun hz=>⟨hVU hz,hz.2.2⟩,fun hz=>⟨hz.1.1,hz.1.2.1,hz.2⟩⟩
      have hN:Prod.snd ⁻¹' Iio 1∈𝓝 q:=(isOpen_Iio.preimage continuous_snd).mem_nhds hlt
      rw[ContinuousWithinAt,he,nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hN)] at h
      exact h
  refine ⟨H,hCont,?_,?_,?_⟩
  · intro q hq
    change H q∉positivePostcritical d c
    rw[hEq _ hq]
    have hGreen:greenPotential d c (R q)=(W q).re:=by
      have HH:=(globalChart d hd).phi_norm _ ((globalChart d hd).chi_maps _ (hDom q hq))
      have HE:=(globalChart d hd).phi_chi _ (hDom q hq)
      change ‖globalPhi d hd c (R q)‖=Real.exp (greenPotential d c (R q)) at HH
      change globalPhi d hd c (R q)=exp (W q) at HE
      rw[HE,norm_exp,Real.exp_eq_exp] at HH
      exact HH.symm
    intro hz
    have HE:=greenPotential_zero_of_mem_filled hd (actual_positive_postcritical_in_filled hd hc hz)
    rw[hGreen] at HE
    exact (hPosW q hq).ne' HE
  · intro t ht
    by_cases e:t=1
    · simp[H,e,oneLandedExteriorLogPath]
    · simp[H,R,W,e,oneLandedExteriorLogPath]
  · intro s hs
    constructor
    · simp[H,R,hW0,oneLandedExteriorLogPath,hG0]
    · simp[H,oneLandedExteriorLogPath]

end GeneralMultibrot.ActualNormalizedFilledEnd
