/- Fixed-chart normalization of a genuine holomorphic moving return
family, not necessarily a globally polynomial iterate. Generalizes
the verified ActualGRFixedChartMotion proof to the literal Tan family
on its common analytic source domain. -/
module
public import GeneralMultibrot.ActualGRFixedChartMotion
public import GeneralMultibrot.ActualPrimitiveNormalizedCriticalOrder

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Asymptotics
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualGRFixedChartMotion GeneralMultibrot.CriticalValueBlaschkeMotion
open GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.ActualPrimitiveBanachSlice
namespace GeneralMultibrot.ActualPrimitiveGenericFixedChartMotion
set_option maxHeartbeats 3000000

def normalizedReturn {U V:Set ℂ}(F:ℂ→ℂ→ℂ)(p₀:ℂ)
    (D₁:DiskCoordinates U 0)(D₂:DiskCoordinates V (F p₀ 0))(p w:ℂ):ℂ:=
  m (D₂.ψ (F p 0)) (D₂.ψ (F p (D₁.φ w)))

theorem actual_generic_fixed_chart_return_uniform {d:ℕ}
    {U V:Set ℂ}(hU:IsOpen U)(hV:IsOpen V)
    {p₀:ℂ}{F:ℂ→ℂ→ℂ}
    (hF:∀z∈U,ContinuousAt (fun q:ℂ × ℂ=>F q.1 q.2) (p₀,z))
    (hFdiff:∀ᶠ p in 𝓝 p₀,DifferentiableOn ℂ (F p) U)
    (hForder:∀ᶠ p in 𝓝 p₀,analyticOrderAt (fun z=>F p z-F p 0) 0=(d:ℕ∞))
    (hMap:MapsTo (F p₀) U V)
    (D₁:DiskCoordinates U 0)(D₂:DiskCoordinates V (F p₀ 0))
    {ω:ℂ}(hPow:∀w∈ball (0:ℂ) 1,D₂.ψ (F p₀ (D₁.φ w))=ω*w^d)
    {r ε:ℝ}(hr:r∈Ioo (0:ℝ) 1)(hε:0<ε):
    ∀ᶠ p in 𝓝 p₀,
      F p 0∈V∧(∀w∈closedBall (0:ℂ) r,F p (D₁.φ w)∈V)∧
      DifferentiableOn ℂ (normalizedReturn F p₀ D₁ D₂ p) (ball 0 r)∧
      analyticOrderAt (normalizedReturn F p₀ D₁ D₂ p) 0=(d:ℕ∞)∧
      (∀w∈closedBall (0:ℂ) r,‖normalizedReturn F p₀ D₁ D₂ p w-ω*w^d‖<ε):=by
  let A:ℂ × ℂ→ℂ:=fun q=>F q.1 (D₁.φ q.2)
  let a:ℂ→ℂ:=fun p=>D₂.ψ (F p 0)
  let Z:ℂ × ℂ→ℂ:=fun q=>D₂.ψ (A q)
  have h0U:(0:ℂ)∈U:=D₁.φ0 ▸ D₁.φb.mapsTo (mem_ball_self one_pos)
  have h0V:F p₀ 0∈V:=hMap h0U
  have hFc:ContinuousAt (fun p:ℂ=>F p 0) p₀:=
    (hF 0 h0U).comp (f := fun p : ℂ => (p, (0:ℂ)))
      (continuous_id.continuousAt.prodMk continuousAt_const)
  have ha:ContinuousAt a p₀:=
    (D₂.ψd.continuousOn.continuousAt (hV.mem_nhds h0V)).comp (f := fun p => F p 0) hFc
  have ha0:‖a p₀‖<1:=mem_ball_zero_iff.1 (D₂.ψb.mapsTo h0V)
  have hSub:closedBall (0:ℂ) r⊆ball 0 1:=closedBall_subset_ball hr.2
  have hBase(w:ℂ)(hw:w∈closedBall (0:ℂ) r):A (p₀,w)∈V:=
    hMap (D₁.φb.mapsTo (hSub hw))
  have hAC(w:ℂ)(hw:w∈closedBall (0:ℂ) r):ContinuousAt A (p₀,w):=
    (hF (D₁.φ w) (D₁.φb.mapsTo (hSub hw))).comp
      (f := fun q : ℂ × ℂ => (q.1, D₁.φ q.2)) (x := (p₀,w))
      (continuous_fst.continuousAt.prodMk
        ((D₁.φd.continuousOn.continuousAt (isOpen_ball.mem_nhds (hSub hw))).comp
          (f := Prod.snd) (x := (p₀,w)) continuous_snd.continuousAt))
  have hZC(w:ℂ)(hw:w∈closedBall (0:ℂ) r):ContinuousAt Z (p₀,w):=
    (D₂.ψd.continuousOn.continuousAt (hV.mem_nhds (hBase w hw))).comp (hAC w hw)
  have hNorm(w:ℂ)(hw:w∈closedBall (0:ℂ) r):
      ContinuousAt (fun q:ℂ × ℂ=>normalizedReturn F p₀ D₁ D₂ q.1 q.2) (p₀,w):=
    m_continuousAt (ha.comp (f := Prod.fst) (x := (p₀,w)) continuous_fst.continuousAt) (hZC w hw) ha0
      (mem_ball_zero_iff.1 (D₂.ψb.mapsTo (hBase w hw)))
  have hRef(w:ℂ)(hw:w∈ball (0:ℂ) 1):normalizedReturn F p₀ D₁ D₂ p₀ w=ω*w^d:=by
    unfold normalizedReturn
    rw[D₂.ψ0,hPow w hw]
    simp[m]
  have hAll:∀ᶠ p in 𝓝 p₀,∀w∈closedBall (0:ℂ) r,
      A (p,w)∈V∧‖normalizedReturn F p₀ D₁ D₂ p w-ω*w^d‖<ε:=by
    apply (isCompact_closedBall (0:ℂ) r).eventually_forall_of_forall_eventually
    intro w hw
    have h1:∀ᶠ q:ℂ × ℂ in 𝓝 (p₀,w),A q∈V:=
      (hAC w hw).eventually (hV.mem_nhds (hBase w hw))
    have h2:∀ᶠ q:ℂ × ℂ in 𝓝 (p₀,w),‖normalizedReturn F p₀ D₁ D₂ q.1 q.2-ω*q.2^d‖<ε:=by
      have hc : ContinuousAt (fun q : ℂ × ℂ => ‖normalizedReturn F p₀ D₁ D₂ q.1 q.2-ω*q.2^d‖) (p₀,w) :=
        ((hNorm w hw).sub (show ContinuousAt (fun q:ℂ × ℂ=>ω*q.2^d) (p₀,w) by fun_prop)).norm
      exact hc.eventually (Iio_mem_nhds (show ‖normalizedReturn F p₀ D₁ D₂ p₀ w-ω*w^d‖ < ε by
        rw[hRef w (hSub hw),sub_self,norm_zero];exact hε))
    exact h1.and h2
  filter_upwards[hFc.eventually (hV.mem_nhds h0V),hAll,hFdiff,hForder] with p hp hA hdF ho
  let D:=recenterDiskCoordinates D₂ hp
  have hEq:normalizedReturn F p₀ D₁ D₂ p=(D.ψ∘F p)∘D₁.φ:=rfl
  refine ⟨hp,fun w hw=>(hA w hw).1,?_,?_,fun w hw=>(hA w hw).2⟩
  · rw[hEq]
    exact D.ψd.comp (hdF.comp (D₁.φd.mono (ball_subset_ball hr.2.le))
      (fun z hz=>D₁.φb.mapsTo (ball_subset_ball hr.2.le hz))) (fun z hz=>(hA z (ball_subset_closedBall hz)).1)
  · have hψ:AnalyticAt ℂ D.ψ (F p 0):=D.ψd.analyticAt (hV.mem_nhds hp)
    have hψder:deriv D.ψ (F p 0)≠0:=
      GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn hV D.ψd D.ψb.injOn hp
    have hφ:AnalyticAt ℂ D₁.φ 0:=D₁.φd.analyticAt (ball_mem_nhds _ one_pos)
    have hφder:deriv D₁.φ 0≠0:=
      GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn isOpen_ball D₁.φd D₁.φb.injOn (mem_ball_self one_pos)
    have hF0:AnalyticAt ℂ (F p) 0:=hdF.analyticAt (hU.mem_nhds h0U)
    have hP:analyticOrderAt D.ψ (F p 0)=1:=hψ.analyticOrderAt_eq_one_of_zero_deriv_ne_zero D.ψ0 hψder
    rw[hEq,analyticOrderAt_comp_of_deriv_ne_zero hφ hφder,D₁.φ0,
      hψ.analyticOrderAt_comp hF0,hP,one_mul,ho]

/-- A literal normalized Tan jet has exact local degree d.
The coefficient is exactly the prescribed one; no derivative-order
converse or a priori nonvanishing of other roots is invoked. -/
theorem actual_Nrm_local_degree {d:ℕ}(hd:0<d)
    {f:ℂ→ℂ}(hf:AnalyticAt ℂ f 0)(hn:Nrm d f):
    analyticOrderAt (fun z=>f z-f 0) 0=(d:ℕ∞):=by
  let g:ℂ→ℂ:=fun z=>f z-f 0-z^d
  have hg:AnalyticAt ℂ g 0:=(hf.sub analyticAt_const).sub (analyticAt_id.pow d)
  have hDom:g=O[𝓝 0](fun z:ℂ=>z^(d+1)):=hn
  have hHigh:((d+1:ℕ):ℕ∞)≤analyticOrderAt g 0:=by
    have he:=hg.analyticOrderAt_le_of_isBigO hDom
    rw[show (fun z:ℂ=>z^(d+1))=(id:ℂ→ℂ)^(d+1) from rfl,
      analyticOrderAt_pow analyticAt_id,analyticOrderAt_id] at he
    simpa using he
  have hLow:analyticOrderAt (fun z:ℂ=>z^d) 0=d:=by
    rw[show (fun z:ℂ=>z^d)=(id:ℂ→ℂ)^d from rfl,
      analyticOrderAt_pow analyticAt_id,analyticOrderAt_id]
    simp
  have hlt:analyticOrderAt (fun z:ℂ=>z^d) 0<analyticOrderAt g 0:=by
    rw[hLow]
    exact (by exact_mod_cast (Nat.lt_succ_self d) : (d:ℕ∞)<((d+1:ℕ):ℕ∞)).trans_le hHigh
  have he:(fun z:ℂ=>f z-f 0)= (fun z=>z^d)+g:=by funext z;dsimp[g];ring
  rw[he,analyticOrderAt_add_eq_left_of_lt hlt,hLow]

end GeneralMultibrot.ActualPrimitiveGenericFixedChartMotion
