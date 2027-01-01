/- Exact proper physical class of TWO completed original/model
exterior cap paths. Their real logarithmic endpoints are the
SAME numerical lifts (not just phase equality), and both actual
endpoint approaches are in finite non-tangential cones. Linear
interpolation of the logarithms gives the whole physical homotopy,
including BOTH actual ray landing points and full orbit avoidance. -/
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
set_option maxHeartbeats 4000000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1
local notation "Iᵒ"=>Ioo (0:ℝ) 1

def completedExteriorLogPath {d:ℕ}(hd:2≤d)(c x y:ℂ)(G:ℝ→ℂ)(t:ℝ):ℂ:=
  if t=0 then x else if t=1 then y else globalChi d hd c (exp (G t))

theorem actual_full_landed_exterior_log_class {d:ℕ}(hd:2≤d){c x y A B:ℂ}
    (hc:c∈multibrotSet d)(hx:x∉positivePostcritical d c)
    (hA:A.re=0)(hB:B.re=0)
    (hLandA:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (exp A)) (𝓝[>]0) (𝓝 x))
    (hLandB:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (exp B)) (𝓝[>]0) (𝓝 y))
    {G J:ℝ→ℂ}(hG:ContinuousOn G I₁)(hJ:ContinuousOn J I₁)
    (hG0:G 0=A)(hJ0:J 0=A)(hG1:G 1=B)(hJ1:J 1=B)
    (hPos:∀t∈Iᵒ,0<(G t).re∧0<(J t).re)
    {C₀ C₁:ℝ}(hC₀:0≤C₀)(hC₁:0≤C₁)
    (hCone₀:∀ᶠ t in 𝓝[>] (0:ℝ),‖G t-A‖≤C₀*(G t).re∧‖J t-A‖≤C₀*(J t).re)
    (hCone₁:∀ᶠ t in 𝓝[<] (1:ℝ),‖G t-B‖≤C₁*(G t).re∧‖J t-B‖≤C₁*(J t).re):
    Lnd (positivePostcritical d c)ᶜ (completedExteriorLogPath hd c x y G)
      (completedExteriorLogPath hd c x y J):=by
  let U:=I₁×ˢI₁
  let V:=I₁×ˢIᵒ
  let U₀:=I₁×ˢ({0}:Set ℝ)
  let U₁:=I₁×ˢ({1}:Set ℝ)
  let W:=fun q:ℝ×ℝ=>((1-q.1:ℝ):ℂ)*G q.2+(q.1:ℂ)*J q.2
  let R:=fun q:ℝ×ℝ=>globalChi d hd c (exp (W q))
  let H:=fun q:ℝ×ℝ=>if q.2=0 then x else if q.2=1 then y else R q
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
  have hVU:V⊆U:=prod_mono_right Ioo_subset_Icc_self
  have hDom(q:ℝ×ℝ)(hq:q∈V):(c,exp (W q))∈dynamicalRound d:=by
    change Real.exp (greenPotential d c 0)<‖exp (W q)‖
    rw[greenPotential_zero_of_mem hd hc,Real.exp_zero,norm_exp,Real.one_lt_exp_iff]
    exact hPosW q hq
  have hR:ContinuousOn R V:=(globalChart d hd).chi_cont.comp
    (continuousOn_const.prodMk (continuous_exp.comp_continuousOn (hW.mono hVU))) hDom
  have hEq(q:ℝ×ℝ)(hq:q∈V):H q=R q:=by
    simp[H,ne_of_gt hq.2.1,ne_of_lt hq.2.2]
  have hHV:ContinuousOn H V:=hR.congr hEq
  have hW0(s:ℝ):W (s,0)=A:=by simp[W,hG0,hJ0];ring
  have hW1(s:ℝ):W (s,1)=B:=by simp[W,hG1,hJ1];ring
  have hQ {Z:ℂ}(hZ:Z.re=0){l:Filter (ℝ×ℝ)}
      (hT:Tendsto W l (𝓝 Z)){C:ℝ}(hC:0≤C)
      (hEv:∀ᶠ q in l,q∈V∧‖G q.2-Z‖≤C*(G q.2).re∧‖J q.2-Z‖≤C*(J q.2).re)
      {z:ℂ}(hLand:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (exp Z)) (𝓝[>]0) (𝓝 z)):
      Tendsto H l (𝓝 z):=by
    have hv:‖exp Z‖=1:=by rw[norm_exp,hZ,Real.exp_zero]
    have hSub:Tendsto (fun q=>W q-Z) l (𝓝 0):=by simpa using hT.sub_const Z
    have hCone:∀ᶠ q in l,0<(W q-Z).re∧‖W q-Z‖≤C*(W q-Z).re:=by
      filter_upwards[hEv] with q hq
      have he:(W q-Z).re=(W q).re:=by rw[sub_re,hZ,sub_zero]
      rw[he]
      refine ⟨hPosW q hq.1,?_⟩
      have hSplit:W q-Z=((1-q.1:ℝ):ℂ)*(G q.2-Z)+(q.1:ℂ)*(J q.2-Z):=by dsimp[W];push_cast;ring
      calc
        ‖W q-Z‖≤‖((1-q.1:ℝ):ℂ)*(G q.2-Z)‖+‖(q.1:ℂ)*(J q.2-Z)‖:=by rw[hSplit];exact norm_add_le _ _
        _=(1-q.1)*‖G q.2-Z‖+q.1*‖J q.2-Z‖:=by
          rw[norm_mul,norm_mul,norm_real,norm_real,Real.norm_of_nonneg (sub_nonneg.2 hq.1.1.2),
            Real.norm_of_nonneg hq.1.1.1]
        _≤(1-q.1)*(C*(G q.2).re)+q.1*(C*(J q.2).re):=add_le_add
          (mul_le_mul_of_nonneg_left hq.2.1 (sub_nonneg.2 hq.1.1.2))
          (mul_le_mul_of_nonneg_left hq.2.2 hq.1.1.1)
        _=C*(W q).re:=by rw[hRe];ring
    have hL:=actual_cone_projection_tendsto hd hc hv hLand hC hSub hCone
    refine hL.congr' ?_
    filter_upwards[hEv] with q hq
    rw[hEq q hq.1]
    change globalChi d hd c (exp (W q-Z)*exp Z)=globalChi d hd c (exp (W q))
    rw[←exp_add,sub_add_cancel]
  have hL0(q:ℝ×ℝ)(hq:q∈U)(h:q.2=0):Tendsto H (𝓝[V] q) (𝓝 x):=by
    have hT:Tendsto W (𝓝[V] q) (𝓝 A):=by
      have he:W q=A:=by rcases q with ⟨s,t⟩;dsimp at h;subst t;exact hW0 s
      rw[←he]
      exact (hW q hq).mono_left (nhdsWithin_mono _ hVU)
    have hS:Tendsto Prod.snd (𝓝[V] q) (𝓝[>] (0:ℝ)):=tendsto_nhdsWithin_iff.2 ⟨
      by rw[←h];exact continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ z in 𝓝[V] q,z∈V from self_mem_nhdsWithin).mono fun _ hz=>hz.2.1⟩
    apply hQ hA hT hC₀ _ hLandA
    filter_upwards[self_mem_nhdsWithin,hS.eventually hCone₀] with z hz hCo
    exact ⟨hz,hCo⟩
  have hL1(q:ℝ×ℝ)(hq:q∈U)(h:q.2=1):Tendsto H (𝓝[V] q) (𝓝 y):=by
    have hT:Tendsto W (𝓝[V] q) (𝓝 B):=by
      have he:W q=B:=by rcases q with ⟨s,t⟩;dsimp at h;subst t;exact hW1 s
      rw[←he]
      exact (hW q hq).mono_left (nhdsWithin_mono _ hVU)
    have hS:Tendsto Prod.snd (𝓝[V] q) (𝓝[<] (1:ℝ)):=tendsto_nhdsWithin_iff.2 ⟨
      by rw[←h];exact continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      (show ∀ᶠ z in 𝓝[V] q,z∈V from self_mem_nhdsWithin).mono fun _ hz=>hz.2.2⟩
    apply hQ hB hT hC₁ _ hLandB
    filter_upwards[self_mem_nhdsWithin,hS.eventually hCone₁] with z hz hCo
    exact ⟨hz,hCo⟩
  have hUnion:U=V∪U₀∪U₁:=by
    ext q
    constructor
    · intro hq
      by_cases h0:q.2=0
      · exact Or.inl (Or.inr ⟨hq.1,h0⟩)
      · by_cases h1:q.2=1
        · exact Or.inr ⟨hq.1,h1⟩
        · exact Or.inl (Or.inl ⟨hq.1,lt_of_le_of_ne hq.2.1 (Ne.symm h0),lt_of_le_of_ne hq.2.2 h1⟩)
    · rintro ((hq|hq)|hq)
      · exact hVU hq
      · exact ⟨hq.1,(mem_singleton_iff.1 hq.2).symm ▸ zI⟩
      · exact ⟨hq.1,(mem_singleton_iff.1 hq.2).symm ▸ oI⟩
  have hCont:ContinuousOn H U:=by
    intro q hq
    by_cases h0:q.2=0
    · have he:H q=x:=if_pos h0
      have hn:q∉U₁:=fun h=>by have he:=mem_singleton_iff.1 h.2;rw[h0] at he;norm_num at he
      have hb:𝓝[U₁] q=⊥:=by
        have hN:U₁ᶜ∈𝓝 q:=(isClosed_Icc.prod isClosed_singleton : IsClosed U₁).isOpen_compl.mem_nhds hn
        rw[←nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hN),inter_compl_self,nhdsWithin_empty]
      rw[ContinuousWithinAt,he,hUnion,nhdsWithin_union,nhdsWithin_union,hb,sup_bot_eq,tendsto_sup]
      refine ⟨hL0 q hq h0,?_⟩
      exact (show Tendsto (fun _:ℝ×ℝ=>x) (𝓝[U₀] q) (𝓝 x) from tendsto_const_nhds).congr'
        ((show ∀ᶠ z in 𝓝[U₀] q,z∈U₀ from self_mem_nhdsWithin).mono fun z hz=>by simp[H,mem_singleton_iff.1 hz.2])
    · by_cases h1:q.2=1
      · have he:H q=y:=by simp[H,h1]
        have hn:q∉U₀:=fun h=>by have he:=mem_singleton_iff.1 h.2;rw[h1] at he;norm_num at he
        have hb:𝓝[U₀] q=⊥:=by
          have hN:U₀ᶜ∈𝓝 q:=(isClosed_Icc.prod isClosed_singleton : IsClosed U₀).isOpen_compl.mem_nhds hn
          rw[←nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hN),inter_compl_self,nhdsWithin_empty]
        rw[ContinuousWithinAt,he,hUnion,nhdsWithin_union,nhdsWithin_union,hb,sup_bot_eq,tendsto_sup]
        refine ⟨hL1 q hq h1,?_⟩
        exact (show Tendsto (fun _:ℝ×ℝ=>y) (𝓝[U₁] q) (𝓝 y) from tendsto_const_nhds).congr'
          ((show ∀ᶠ z in 𝓝[U₁] q,z∈U₁ from self_mem_nhdsWithin).mono fun z hz=>by simp[H,mem_singleton_iff.1 hz.2])
      · have hp:q.2∈Iᵒ:=⟨lt_of_le_of_ne hq.2.1 (Ne.symm h0),lt_of_le_of_ne hq.2.2 h1⟩
        have h:=hHV q ⟨hq.1,hp⟩
        have he:V=U∩(Prod.snd ⁻¹' Iᵒ):=by
          ext z;exact ⟨fun hz=>⟨hVU hz,hz.2⟩,fun hz=>⟨hz.1.1,hz.2⟩⟩
        have hN:Prod.snd ⁻¹' Iᵒ∈𝓝 q:=(isOpen_Ioo.preimage continuous_snd).mem_nhds hp
        rw[ContinuousWithinAt,he,nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hN)] at h
        exact h
  refine ⟨H,hCont,?_,?_,?_⟩
  · intro q hq
    by_cases h:q.2=0
    · change H q∉positivePostcritical d c
      rwa[show H q=x from if_pos h]
    · have hqV:q∈V:=⟨hq.1,lt_of_le_of_ne hq.2.1 (Ne.symm h),hq.2.2⟩
      have hG:greenPotential d c (R q)=(W q).re:=by
        have h':=(globalChart d hd).phi_norm _ ((globalChart d hd).chi_maps _ (hDom q hqV))
        have hE:=(globalChart d hd).phi_chi _ (hDom q hqV)
        change ‖globalPhi d hd c (R q)‖=Real.exp (greenPotential d c (R q)) at h'
        change globalPhi d hd c (R q)=exp (W q) at hE
        rw[hE,norm_exp,Real.exp_eq_exp] at h'
        exact h'.symm
      rw[hEq q hqV]
      intro hz
      exact (hPosW q hqV).ne' (hG.symm.trans (greenPotential_zero_of_mem_filled hd (actual_positive_postcritical_in_filled hd hc hz)))
  · intro t ht
    simp[H,R,W,completedExteriorLogPath]
  · intro s hs
    simp[H,completedExteriorLogPath]

end GeneralMultibrot.ActualNormalizedFilledEnd
