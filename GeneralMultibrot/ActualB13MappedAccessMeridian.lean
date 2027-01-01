/- Exact image of a true peripheral meridian under an
orientation-preserving ambient comparison, within a selected
small terminal punctured ball. The whole preceding access is
unchanged; only the terminal circle is normalized. -/
module
public import GeneralMultibrot.ActualB13LandedAccessMeridianClass
public import GeneralMultibrot.ActualB13LandedPrefixCmp
public import GeneralMultibrot.ActualB13FullLoopOrientationWind
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open scoped Real
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2400000
local notation "I₁"=>Icc (0:ℝ) 1

theorem actual_punctured_ball_same_wind {q a:ℂ}{ε:ℝ}(hε:0<ε)
    {g h:ℝ→ℂ}(G:FullPath (ball q ε\{q}) a a g)
    (H:FullPath (ball q ε\{q}) a a h)
    (hWind:wind g q=wind h q):
    Lnd (ball q ε\{q}) g h:=by
  obtain ⟨L,hLc,hLe⟩:=exists_log_path G.1 (q:=q)
    (fun t ht he=>(G.2.1 ht).2 (mem_singleton_iff.2 he))
  obtain ⟨M,hMc,hMe⟩:=exists_log_path H.1 (q:=q)
    (fun t ht he=>(H.2.1 ht).2 (mem_singleton_iff.2 he))
  let δ:=L 0-M 0
  let N:=fun t=>M t+δ
  have hδ:exp δ=1:=by
    rw[show δ=L 0-M 0 from rfl,exp_sub,hLe 0 zI,hMe 0 zI,G.2.2.1,H.2.2.1]
    refine div_self (fun e=>exp_ne_zero (M 0) ?_)
    rw[hMe 0 zI,H.2.2.1,e]
  have hNe(t:ℝ)(ht:t∈I₁):exp (N t)=h t-q:=by
    rw[show N t=M t+δ from rfl,exp_add,hMe _ ht,hδ,mul_one]
  have hN0:N 0=L 0:=by dsimp[N,δ];ring
  have hN1:N 1=L 1:=by
    have hl:=wind_eq hLc hLe
    have hm:=wind_eq hMc hMe
    rw[hWind] at hl
    dsimp[N,δ]
    linear_combination hm-hl
  let V:={z:ℂ|z.re<Real.log ε}
  have hV:Convex ℝ V:=convex_halfSpace_re_lt _
  let Ψ:ℂ→ℂ:=fun z=>q+exp z
  have hΨ:Continuous Ψ:=by dsimp[Ψ];fun_prop
  have hΨM:MapsTo Ψ V (ball q ε\{q}):=by
    intro z hz
    refine ⟨?_,?_⟩
    · rw[mem_ball,dist_eq_norm,show Ψ z-q=exp z by dsimp[Ψ];ring,norm_exp]
      exact (Real.exp_lt_exp.2 hz).trans_eq (Real.exp_log hε)
    · intro h
      exact exp_ne_zero _ (by have e:=mem_singleton_iff.1 h;dsimp[Ψ] at e;linear_combination e)
  have hLR(t:ℝ)(ht:t∈I₁):(L t).re<Real.log ε:=by
    have e:‖exp (L t)‖<ε:=by
      rw[hLe t ht]
      simpa only[dist_eq_norm] using mem_ball.1 (G.2.1 ht).1
    rw[norm_exp,←Real.exp_log hε] at e
    exact Real.exp_lt_exp.1 e
  have hNR(t:ℝ)(ht:t∈I₁):(N t).re<Real.log ε:=by
    have e:‖exp (N t)‖<ε:=by
      rw[hNe t ht]
      simpa only[dist_eq_norm] using mem_ball.1 (H.2.1 ht).1
    rw[norm_exp,←Real.exp_log hε] at e
    exact Real.exp_lt_exp.1 e
  have P:FullPath V (L 0) (L 1) L:=⟨hLc,fun t ht=>hLR t ht,rfl,rfl⟩
  have Q:FullPath V (L 0) (L 1) N:=⟨hMc.add_const δ,fun t ht=>hNR t ht,hN0,hN1⟩
  refine (actual_convex_projection_class hV hΨ.continuousOn hΨM P Q).congr ?_ ?_
  · intro t ht
    change q+exp (L t)=g t
    rw[hLe _ ht];ring
  · intro t ht
    change q+exp (N t)=h t
    rw[hNe _ ht];ring

def unitMeridian (q a:ℂ)(t:ℝ):ℂ:=q+(a-q)*exp ((t:ℂ)*(2*π*I))

theorem actual_unit_meridian_path {q a:ℂ}{ε:ℝ}(ha:a∈ball q ε\{q}):
    FullPath (ball q ε\{q}) a a (unitMeridian q a)∧wind (unitMeridian q a) q=1:=by
  have hN:a-q≠0:=sub_ne_zero.2 (fun h=>ha.2 (mem_singleton_iff.2 h))
  have hE(t:ℝ):unitMeridian q a t-q=(a-q)*exp ((t:ℂ)*(2*π*I)):=by dsimp[unitMeridian];ring
  have hC:Continuous (unitMeridian q a):=by unfold unitMeridian; fun_prop
  refine ⟨⟨hC.continuousOn,?_,by simp[unitMeridian],by simp[unitMeridian,exp_two_pi_mul_I]⟩,?_⟩
  · intro t ht
    refine ⟨?_,?_⟩
    · rw[mem_ball,dist_eq_norm,hE,norm_mul,norm_exp]
      simpa[Complex.mul_re,Complex.mul_im,mem_ball,dist_eq_norm] using ha.1
    · intro h
      have e:=mem_singleton_iff.1 h
      have hT:=hE t
      rw[e,sub_self] at hT
      exact mul_ne_zero hN (exp_ne_zero _) hT.symm
  · let L:ℝ→ℂ:=fun t=>Complex.log (a-q)+(t:ℂ)*(2*π*I)
    have hLc:Continuous L:=by dsimp[L];fun_prop
    have hLe(t:ℝ)(ht:t∈I₁):exp (L t)=unitMeridian q a t-q:=by
      rw[show L t=Complex.log (a-q)+(t:ℂ)*(2*π*I) from rfl,exp_add,Complex.exp_log hN,hE]
    have hW:=wind_eq hLc.continuousOn hLe
    apply mul_left_cancel₀ two_pi_I_ne_zero
    rw[←hW,mul_one]
    simp[L]

/-- Preserve the complete based meridian class under F, when
the selected terminal source circle maps into one true small
target punctured ball. This follows from orientation and the
explicit one-puncture logarithmic homotopy above. -/
theorem actual_mapped_unit_meridian {F:ℂ→ℂ}
    (hF:NoWanderingDomains.SensePreserving F)
    {q a:ℂ}{ε ε':ℝ}(hε':0<ε')
    (ha:a∈ball q ε\{q})
    (hSmall:MapsTo F (ball q ε) (ball (F q) ε')):
    Lnd (ball (F q) ε'\{F q}) (F∘unitMeridian q a) (unitMeridian (F q) (F a)):=by
  obtain ⟨G,hWind⟩:=actual_unit_meridian_path ha
  have hMap:MapsTo F (ball q ε\{q}) (ball (F q) ε'\{F q}):=by
    intro z hz
    refine ⟨hSmall hz.1,?_⟩
    intro h
    exact hz.2 (mem_singleton_iff.2 (hF.1.injective (mem_singleton_iff.1 h)))
  have A:=G.compOn hF.1.continuous.continuousOn hMap
  obtain ⟨B,hW⟩:=actual_unit_meridian_path (hMap ha)
  have hw:=actual_full_loop_orientation_wind hF G.1 (G.2.2.1.trans G.2.2.2.symm)
    (fun t ht e=>(G.2.1 ht).2 (mem_singleton_iff.2 e))
  exact actual_punctured_ball_same_wind hε' A B (hw.trans (hWind.trans hW.symm))


theorem actual_mapped_access_meridian_class {F:ℂ→ℂ}
    (hF:NoWanderingDomains.SensePreserving F)
    {O O':Set ℂ}(hFO:MapsTo F O O')
    {p q:ℂ}{g:ℝ→ℂ}(G:LandedPath O p q g)
    {u ε ε':ℝ}(hu:0<u)(hu1:u<1)
    (hε':0<ε')(hB:ball q ε \ {q}⊆O)
    (hB':ball (F q) ε' \ {F q}⊆O')
    (hSmall:MapsTo F (ball q ε) (ball (F q) ε'))
    (hgu:g u∈ball q ε \ {q}):
    Lnd O' (F∘accessMeridian q g u) (accessMeridian (F q) (F∘g) u):=by
  let s:ℝ→ℂ:=fun t=>g (u*t)
  have hm:MapsTo (fun t:ℝ=>u*t) I₁ (Ico (0:ℝ) 1):=by
    intro t ht
    exact ⟨mul_nonneg hu.le ht.1,(mul_le_mul_of_nonneg_left ht.2 hu.le).trans_lt (by simpa using hu1)⟩
  have S:FullPath O p (g u) s:=
    ⟨G.1.comp (by fun_prop) (fun t ht=>landed_sub (hm ht)),G.2.1.comp hm,
      by simp[s,G.2.2.1],by simp[s]⟩
  have S':FullPath O' (F p) (F (g u)) (F∘s):=S.compOn hF.1.continuous.continuousOn hFO
  obtain ⟨C,hC⟩:=actual_unit_meridian_path hgu
  have C':FullPath O' (F (g u)) (F (g u)) (F∘unitMeridian q (g u)):=
    (show FullPath O (g u) (g u) (unitMeridian q (g u)) from
      ⟨C.1,C.2.1.mono_right hB,C.2.2⟩).compOn hF.1.continuous.continuousOn hFO
  have hL: Lnd O' (F∘unitMeridian q (g u)) (unitMeridian (F q) (F (g u))):=
    (actual_mapped_unit_meridian hF hε' hgu hSmall).mono hB'
  have hM:=S'.refl_class.cat (hL.cat S'.reverse.refl_class
    (C'.2.2.2.trans S'.reverse.2.2.1.symm))
    (S'.2.2.2.trans ((join_zero _ _).trans C'.2.2.1).symm)
  change Lnd O' (F∘join s (join (unitMeridian q (g u)) (reversePath s)))
    (join (F∘s) (join (unitMeridian (F q) (F (g u))) (reversePath (F∘s))))
  rw[comp_join_eq,comp_join_eq]
  exact hM

/-- Same actual source meridian (one common truncation and circle)
has the same full based class after F and J if they preserve the
proper landed class to this actual mark and both carry the other
marks to the target omitted set. -/
theorem actual_two_maps_landed_meridian_agree
    {F J:ℂ→ℂ}(hF:NoWanderingDomains.SensePreserving F)
    (hJ:NoWanderingDomains.SensePreserving J)
    {O O':Set ℂ}(hFO:MapsTo F O O')(hJO:MapsTo J O O')
    {p q:ℂ}{g:ℝ→ℂ}(G:LandedPath O p q g)
    (hq:q∉O)(hq':F q∉O')(hQ:F q=J q)
    (S:Lnd O' (F∘g) (J∘g))
    {ε ε':ℝ}(hε:0<ε)(hε':0<ε')
    (hB:ball q ε \ {q}⊆O)(hB':ball (F q) ε' \ {F q}⊆O')
    (hFSmall:MapsTo F (ball q ε) (ball (F q) ε'))
    (hJSmall:MapsTo J (ball q ε) (ball (J q) ε')):
    ∃u:ℝ,0<u∧u<1∧g u∈ball q ε \ {q}∧
      Lnd O' (F∘accessMeridian q g u) (J∘accessMeridian q g u):=by
  have hEnd:(F∘g) 1=F q:=congrArg F G.2.2.2
  obtain ⟨u₀,hu₀,hu₀',hS⟩:=actual_landed_access_meridian_class S hEnd hq' hε' hB'
  obtain ⟨δ,hδ,hNear⟩:=Metric.continuousWithinAt_iff.1 (G.1 1 oI) ε hε
  let u:=1-min (δ/2) ((1-u₀)/2)
  have hu:0<u:=by dsimp[u];linarith[min_le_right (δ/2) ((1-u₀)/2)]
  have hu1:u<1:=by dsimp[u];linarith[lt_min (half_pos hδ) (half_pos (sub_pos.2 hu₀'))]
  have huL:u₀≤u:=by dsimp[u];linarith[min_le_right (δ/2) ((1-u₀)/2)]
  have hdu:dist u 1<δ:=by
    rw[Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hu1.le)]
    dsimp[u]
    linarith[min_le_left (δ/2) ((1-u₀)/2)]
  have hgu:g u∈ball q ε \ {q}:=by
    have h:=hNear ⟨hu.le,hu1.le⟩ hdu
    rw[G.2.2.2] at h
    exact ⟨h,fun he=>hq ((mem_singleton_iff.1 he) ▸ G.2.1 ⟨hu.le,hu1⟩)⟩
  have hFM:=actual_mapped_access_meridian_class hF hFO G hu hu1 hε' hB hB' hFSmall hgu
  have hJM:=actual_mapped_access_meridian_class hJ hJO G hu hu1 hε' hB
    (hQ ▸ hB') hJSmall hgu
  have hRel:=hS u ⟨huL,hu1.le⟩ hu1
  have hRel':Lnd O' (accessMeridian (F q) (F∘g) u)
      (accessMeridian (J q) (J∘g) u):=by simpa only[←hQ] using hRel
  exact ⟨u,hu,hu1,hgu,hFM.trans (hRel'.trans hJM.symm)⟩


end GeneralMultibrot.ActualNormalizedFilledEnd
