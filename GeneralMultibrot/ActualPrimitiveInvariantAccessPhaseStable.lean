/- Stability of the actual fixed external phase from one compact
positive-height fundamental interval of a true invariant curve.
No uniform control at height zero and no convergence of the limiting
hybrid derivatives is needed. -/
module
public import GeneralMultibrot.ActualPrimitiveFullInvariantAccess
public import GeneralMultibrot.ActualPrimitiveInvariantMarkedHomotopy
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.ActualPrimitiveFullInvariantAccess
namespace GeneralMultibrot.ActualPrimitiveInvariantAccessPhaseStable
set_option maxHeartbeats 2800000

/-- A normalized logarithm tending to zero has literal multiplicative
scaling, even if only its exponential was initially specified. -/
theorem actual_normalized_access_log_step {d:ℕ}(hd:2≤d){L r:ℝ}(hL:1<L)(hr:0<r)
    {u:ℂ}(hu:u≠0)(huP:u^d=u){W F:ℝ→ℂ}
    (hWc:ContinuousOn W (Ioo 0 r))(hExp:∀t∈Ioo 0 r,F t=Complex.exp (W t)*u)
    (hEq:∀t∈Ioo 0 (r/L),F (L*t)=(F t)^d)
    (hLim:Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0)):
    ∀t∈Ioo 0 (r/L),W (L*t)=(d:ℂ)*W t:=by
  have hL0:0<L:=zero_lt_one.trans hL
  have hSub:Ioo (0:ℝ) (r/L)⊆Ioo 0 r:=fun t ht=>⟨ht.1,ht.2.trans (div_lt_self hr hL)⟩
  have hMap:MapsTo (fun t:ℝ=>L*t) (Ioo 0 (r/L)) (Ioo 0 r):=fun t ht=>
    ⟨mul_pos hL0 ht.1,by have h: t*L<r:=(lt_div_iff₀ hL0).1 ht.2;simpa only[mul_comm] using h⟩
  let Q:=fun t:ℝ=>W (L*t)-(d:ℂ)*W t
  have hQc:ContinuousOn Q (Ioo 0 (r/L)):=
    (hWc.comp (continuous_const.mul continuous_id).continuousOn hMap).sub
      (continuousOn_const.mul (hWc.mono hSub))
  have hQE:∀t∈Ioo 0 (r/L),Complex.exp (Q t)=1:=by
    intro t ht
    have he:=hEq t ht
    rw[hExp _ (hSub ht),hExp _ (hMap ht),mul_pow,huP,←exp_nat_mul] at he
    have he':Complex.exp (W (L*t))=Complex.exp ((d:ℂ)*W t):=mul_right_cancel₀ hu he
    simpa only[Q,exp_sub,he',div_self (Complex.exp_ne_zero _)]
  have hScale:Tendsto (fun t:ℝ=>L*t) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hId:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only[mul_zero] using hId.const_mul L
    · have hPos:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioi 0:=self_mem_nhdsWithin
      filter_upwards[hPos] with t ht
      exact mul_pos hL0 ht
  have hQLim:Tendsto Q (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa[Q] using (hLim.comp hScale).sub (hLim.const_mul (d:ℂ))
  intro t ht
  have hLocal:∀ᶠ w:ℝ in 𝓝[>] (0:ℝ),w∈Ioo 0 (r/L):=
    Ioo_mem_nhdsGT (div_pos hr hL0)
  have hConst:Q=ᶠ[𝓝[>] (0:ℝ)](fun _=>Q t):=by
    filter_upwards[hLocal] with w hw
    exact exp_fiber_const isPreconnected_Ioo hQc hQE hw ht
  have hz:Q t=0:=tendsto_nhds_unique ((tendsto_const_nhds (x:=Q t)).congr' hConst.symm) hQLim
  exact sub_eq_zero.1 hz

/-- Fixed phase stability from a single actual deck interval. -/
theorem actual_access_phase_equal_fundamental_interval {d:ℕ}(hd:2≤d){L s:ℝ}(hL:1<L)(hs:0<s)
    {F G W Z:ℝ→ℂ}{u v:ℂ}(hu:u≠0)(hv:v≠0)
    (huP:u^d=u)(hvP:v^d=v)
    (hFc:ContinuousOn F (Icc s (L*s)))(hGc:ContinuousOn G (Icc s (L*s)))
    (hWc:ContinuousOn W (Icc s (L*s)))(hZc:ContinuousOn Z (Icc s (L*s)))
    (hW:∀t∈Icc s (L*s),F t=Complex.exp (W t)*u)
    (hZ:∀t∈Icc s (L*s),G t=Complex.exp (Z t)*v)
    (hWs:W (L*s)=(d:ℂ)*W s)(hZs:Z (L*s)=(d:ℂ)*Z s)
    (hNear:∀t∈Icc s (L*s),G t/F t∈slitPlane∧‖Complex.log (G t/F t)‖<1/((d:ℝ)+1)):
    v=u:=by
  let I:=Icc s (L*s)
  have hsL:s≤L*s:=by nlinarith[show 0≤(L-1)*s from mul_nonneg (by linarith) hs.le]
  have hsI:s∈I:=⟨le_rfl,hsL⟩
  have hLsI:L*s∈I:=⟨hsL,le_rfl⟩
  have hFn:∀t∈I,F t≠0:=fun t ht=>by rw[hW t ht];exact mul_ne_zero (exp_ne_zero _) hu
  have hGn:∀t∈I,G t≠0:=fun t ht=>by rw[hZ t ht];exact mul_ne_zero (exp_ne_zero _) hv
  let ℓ:=fun t:ℝ=>Complex.log (G t/F t)
  have hℓc:ContinuousOn ℓ I:=(hGc.div hFc hFn).clog fun t ht=>(hNear t ht).1
  have hℓExp:∀t∈I,Complex.exp (ℓ t)=G t/F t:=
    fun t ht=>exp_log (div_ne_zero (hGn t ht) (hFn t ht))
  have hFs:F (L*s)=(F s)^d:=by rw[hW _ hLsI,hW _ hsI,hWs,mul_pow,huP,←exp_nat_mul]
  have hGs:G (L*s)=(G s)^d:=by rw[hZ _ hLsI,hZ _ hsI,hZs,mul_pow,hvP,←exp_nat_mul]
  have hℓExpStep:Complex.exp (ℓ (L*s)-(d:ℂ)*ℓ s)=1:=by
    rw[exp_sub,exp_nat_mul,hℓExp _ hLsI,hℓExp _ hsI,hFs,hGs,←div_pow,
      div_self (pow_ne_zero _ (div_ne_zero (hGn s hsI) (hFn s hsI)))]
  let q:= ℓ (L*s)-(d:ℂ)*ℓ s
  have hqN:‖q‖<1:=by
    have hh:=norm_sub_le (ℓ (L*s)) ((d:ℂ)*ℓ s)
    rw[norm_mul,Complex.norm_natCast] at hh
    have h₀:‖ℓ (L*s)‖<1/((d:ℝ)+1):=(hNear _ hLsI).2
    have h₁:‖ℓ s‖<1/((d:ℝ)+1):=(hNear _ hsI).2
    have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
    have hInv:1/((d:ℝ)+1)+(d:ℝ)*(1/((d:ℝ)+1))=1:=by field_simp;ring
    change ‖ℓ (L*s)-(d:ℂ)*ℓ s‖<1
    linarith[mul_lt_mul_of_pos_left h₁ hdR]
  have hqZ:q=0:=by
    have hi:|q.im|≤‖q‖:=abs_im_le_norm _
    have he:Complex.log (Complex.exp q)=q:=Complex.log_exp (by linarith[neg_le_abs q.im,Real.pi_gt_three]) (by linarith[le_abs_self q.im,Real.pi_gt_three])
    rw[show Complex.exp q=1 from hℓExpStep,Complex.log_one] at he
    exact he.symm
  have hℓStep:ℓ (L*s)=(d:ℂ)*ℓ s:=sub_eq_zero.1 hqZ
  let T:=fun t:ℝ=>Z t-W t-ℓ t
  have hTc:ContinuousOn T I:=(hZc.sub hWc).sub hℓc
  have hTE:∀t∈I,Complex.exp (T t)=u/v:=by
    intro t ht
    dsimp[T]
    rw[exp_sub,exp_sub,hℓExp t ht,hW t ht,hZ t ht]
    field_simp[hu,hv,exp_ne_zero] <;> ring
  let D:=fun t:ℝ=>T t-T s
  have hDE:∀t∈I,Complex.exp (D t)=1:=by
    intro t ht
    rw[show D t=T t-T s from rfl,exp_sub,hTE t ht,hTE s hsI,div_self (div_ne_zero hu hv)]
  have hD:=exp_fiber_const isPreconnected_Icc (hTc.sub continuousOn_const) hDE hLsI hsI
  have hConst:T (L*s)=T s:=by
    change T (L*s)-T s=T s-T s at hD
    linear_combination hD
  have hStep:T (L*s)=(d:ℂ)*T s:=by
    dsimp[T]
    rw[hWs,hZs,hℓStep]
    ring
  have hTs:T s=0:=by
    have hDen:(d:ℂ)-1≠0:=sub_ne_zero.mpr (by exact_mod_cast (show d≠1 by omega))
    apply (mul_eq_zero.1 (show ((d:ℂ)-1)*T s=0 by linear_combination hConst-hStep)).resolve_left hDen
  have hvu:u/v=1:=by rw[←hTE s hsI,hTs,exp_zero]
  exact ((div_eq_one_iff_eq hv).1 hvu).symm


/-- Uniform convergence on a single positive-height scaling interval
forces eventual equality of the discrete fixed accesses. -/
theorem actual_access_phase_eventually_stable {d:ℕ}(hd:2≤d){L r s:ℝ}(hL:1<L)
    (hr:0<r)(hs:0<s)(hsr:L*s<r)
    {F W:ℝ→ℂ}{u:ℂ}(hu:‖u‖=1)(huP:u^d=u)
    (hFc:ContinuousOn F (Ioo 0 r))(hWc:ContinuousOn W (Ioo 0 r))
    (hF:∀t∈Ioo 0 r,F t=Complex.exp (W t)*u)
    (hN:∀t∈Ioo 0 r,1<‖F t‖)
    (hEq:∀t∈Ioo 0 (r/L),F (L*t)=(F t)^d)
    (hLim:Tendsto W (𝓝[>] (0:ℝ)) (𝓝 0))
    {G Z:ℕ→ℝ→ℂ}{v:ℕ→ℂ}
    (hv:∀j,‖v j‖=1)(hvP:∀j,(v j)^d=v j)
    (hGc:∀j,ContinuousOn (G j) (Ioo 0 r))(hZc:∀j,ContinuousOn (Z j) (Ioo 0 r))
    (hG:∀j t,t∈Ioo 0 r→G j t=Complex.exp (Z j t)*v j)
    (hGEq:∀j t,t∈Ioo 0 (r/L)→G j (L*t)=(G j t)^d)
    (hZLim:∀j,Tendsto (Z j) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hConv:TendstoUniformlyOn G F atTop (Icc s (L*s))):
    ∀ᶠ j in atTop,v j=u:=by
  have hL0:0<L:=zero_lt_one.trans hL
  have hs':s∈Ioo (0:ℝ) (r/L):=⟨hs,(lt_div_iff₀ hL0).2 (by simpa only[mul_comm] using hsr)⟩
  have hSub:Icc s (L*s)⊆Ioo 0 r:=fun t ht=>⟨hs.trans_le ht.1,ht.2.trans_lt hsr⟩
  have hu0:u≠0:=by intro he;rw[he,norm_zero] at hu;exact zero_ne_one hu
  have hv0(j:ℕ):v j≠0:=by intro he;have h:=hv j;rw[he,norm_zero] at h;exact zero_ne_one h
  have hdR:0<(d:ℝ)+1:=by positivity
  have hB:{z:ℂ|z∈slitPlane∧‖Complex.log z‖<1/((d:ℝ)+1)}∈𝓝 (1:ℂ):=by
    have hc:=continuousAt_clog Complex.one_mem_slitPlane
    have hnear:∀ᶠ z:ℂ in 𝓝 (1:ℂ),‖Complex.log z‖<1/((d:ℝ)+1):=
      hc.norm.eventually_lt
        (continuousAt_const : ContinuousAt (fun _ : ℂ=>1/((d:ℝ)+1)) 1)
        (by rw[Complex.log_one,norm_zero];exact div_pos one_pos hdR)
    have hslit:∀ᶠ z:ℂ in 𝓝 (1:ℂ),z∈slitPlane:=
      Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
    exact hslit.and hnear
  obtain ⟨ε,hε,hRoom⟩:=Metric.mem_nhds_iff.1 hB
  have hWs:=actual_normalized_access_log_step hd hL hr hu0 huP hWc hF hEq hLim s hs'
  filter_upwards[Metric.tendstoUniformlyOn_iff.1 hConv ε hε] with j hj
  have hZs:=actual_normalized_access_log_step hd hL hr (hv0 j) (hvP j)
    (hZc j) (hG j) (hGEq j) (hZLim j) s hs'
  apply actual_access_phase_equal_fundamental_interval hd hL hs hu0 (hv0 j) huP (hvP j)
    (hFc.mono hSub) ((hGc j).mono hSub) (hWc.mono hSub) ((hZc j).mono hSub)
    (fun t ht=>hF t (hSub ht)) (fun t ht=>hG j t (hSub ht)) hWs hZs
  intro t ht
  have hFt:F t≠0:=norm_ne_zero_iff.1 (ne_of_gt (zero_lt_one.trans (hN t (hSub ht))))
  apply hRoom
  rw[mem_ball,dist_eq_norm,show G j t/F t-1=(G j t-F t)/F t from by field_simp[hFt],norm_div]
  have hClose:‖G j t-F t‖<ε:=by simpa only[dist_eq_norm,norm_sub_rev] using hj t ht
  exact (div_le_self (norm_nonneg _) (hN t (hSub ht)).le).trans_lt hClose

end GeneralMultibrot.ActualPrimitiveInvariantAccessPhaseStable
