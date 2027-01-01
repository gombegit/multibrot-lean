/- A true scalar graph on a fixed ball; a Banach-valued analytic
residual vanishing near one seed vanishes on the entire graph.
This is the analytic continuation needed for the MOVED family; it
does not identify the moving family with a fresh fixed-model projector. -/
module
public import GeneralMultibrot.ActualPrimitiveAnalyticGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open GeneralMultibrot.ActualPrimitiveAnalyticGraph
namespace GeneralMultibrot.ActualPrimitiveScalarGraphVectorIdentity
set_option autoImplicit false
set_option maxHeartbeats 5000000

variable {E F:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]
    [NormedAddCommGroup F][NormedSpace ℂ F]

/-- On one convex physical neighborhood, uniform control of a fixed
direction bounds the exact line increment relative to a nonzero slope. -/
theorem line_increment {W:Set E}(hW:IsOpen W)(hConv:Convex ℝ W)
    {f:E→ℂ}(hf:AnalyticOnNhd ℂ f W)
    {a:ℂ}{v:E}{ε:ℝ}
    (hDer:∀q∈W,‖fderiv ℂ f q v-a‖≤ε)
    {q:E}(hq:q∈W){l:ℂ}(hl:q+l•v∈W):
    ‖f (q+l•v)-f q-a*l‖≤ε*‖l‖:=by
  let S:Set ℂ:=(fun t:ℂ=>q+t•v)⁻¹'W
  let L:ℂ→L[ℂ] E:=(ContinuousLinearMap.id ℂ ℂ).smulRight v
  have hCv:Convex ℝ S:=by
    have h:= (hConv.translate_preimage_right q).linear_preimage (L.toLinearMap.restrictScalars ℝ)
    simpa [S,L,Set.preimage] using h
  let k:ℂ→ℂ:=fun t=>f (q+t•v)-a*t
  have hk(t:ℂ)(ht:t∈S):HasDerivAt k (fderiv ℂ f (q+t•v) v-a) t:=by
    have hLine:HasDerivAt (fun s:ℂ=>q+s•v) v t:=by
      simpa using ((hasDerivAt_id t).smul_const v).const_add q
    exact ((hf _ ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t hLine).sub
      (by simpa using (hasDerivAt_id t).const_mul a)
  have h0:(0:ℂ)∈S:=by simpa[S] using hq
  have h1:l∈S:=hl
  have he:=hCv.norm_image_sub_le_of_norm_deriv_le
    (fun t ht=>(hk t ht).differentiableAt)
    (fun t ht=>by rw[(hk t ht).deriv];exact hDer _ ht) h0 h1
  have heq:k l-k 0=f (q+l•v)-f q-a*l:=by simp[k];ring
  rw[heq,sub_zero] at he
  exact he

/-- Uniform nonzero transverse derivative, a small horizontal scalar, and
one true seed force a connected analytic zero graph. Only the genuine
scalar is used; no assumed rank of a moved vector projector. -/
theorem actual_uniform_transverse_scalar_graph
    {p₀:E}{W:Set E}(hW:IsOpen W)(hConv:Convex ℝ W)
    {ρ r:ℝ}(hr:0<r){f:E→ℂ}(hf:AnalyticOnNhd ℂ f W)
    {v:E}{a:ℂ}(ha:a≠0)
    (hDer:∀q∈W,‖fderiv ℂ f q v-a‖≤‖a‖/4)
    (hBW:∀h∈ball p₀ ρ,∀l:ℂ,‖l‖≤r→h+l•v∈W)
    (hSmall:∀h∈ball p₀ ρ,‖f h‖<‖a‖*r/8)
    (hSeed:∃h∈ball p₀ ρ,f h=0):
    ∃Λ:E→ℂ,AnalyticOnNhd ℂ Λ (ball p₀ ρ)∧
      ∀ h∈ball p₀ ρ,‖Λ h‖<r/2∧
        ∀l:ℂ,‖l‖≤r→(f (h+l•v)=0↔l=Λ h):=by
  have hapos:0<‖a‖:=norm_pos_iff.2 ha
  have huniq:∀q∈W,∀l:ℂ,q+l•v∈W→f q=0→f (q+l•v)=0→l=0:=by
    intro q hq l hl hz hz'
    have he:=line_increment hW hConv hf hDer hq hl
    rw[hz,hz'] at he
    simp only [sub_zero,zero_sub,norm_neg,norm_mul] at he
    by_contra hne
    have hpos:0<‖l‖:=norm_pos_iff.2 hne
    nlinarith[mul_pos hapos hpos]
  have hloc:∀q∈W,f q=0→∃Ψ:E→ℂ,AnalyticAt ℂ Ψ q∧
      (∀ᶠ h in 𝓝 q,(f h=0↔Ψ h=0))∧∃w,fderiv ℂ Ψ q w≠0:=by
    intro q hq _
    refine ⟨f,hf q hq,Eventually.of_forall (fun _=>Iff.rfl),v,?_⟩
    intro hzero
    have he:=hDer q hq
    rw[hzero,zero_sub,norm_neg] at he
    linarith
  have hcl:∀(h:ℕ→E)(q:E),(∀n,h n∈W)→q∈W→
      Tendsto h atTop (𝓝 q)→(∀n,f (h n)=0)→f q=0:=by
    intro h q _ hq hLim hZero
    have hL:=((hf q hq).continuousAt.tendsto).comp hLim
    exact tendsto_nhds_unique hL (by simpa [Function.comp_def,hZero] using
      (tendsto_const_nhds : Tendsto (fun _:ℕ=>(0:ℂ)) atTop (𝓝 0)))
  have hend:∀h∈ball p₀ ρ,∀l:ℂ,‖l‖≤r→f (h+l•v)=0→‖l‖<r/2:=by
    intro h hh l hl hz
    have he:=line_increment hW hConv hf hDer
      (by simpa using hBW h hh 0 (by simpa using hr.le)) (hBW h hh l hl)
    rw[hz,zero_sub] at he
    have he':‖f h+a*l‖≤‖a‖/4*‖l‖:=by
      rw[show -f h-a*l=-(f h+a*l) by abel,norm_neg] at he
      exact he
    have ht:=norm_add_le (f h+a*l) (-f h)
    rw[show f h+a*l+ -f h=a*l by abel,norm_neg,norm_mul] at ht
    have hs:=hSmall h hh
    nlinarith[mul_pos hapos hr]
  exact graph hW huniq hloc hcl hr hBW hend hSeed

/-- Actual local vector identity propagates along the WHOLE scalar graph
in the common horizontal ball, by the Banach analytic identity theorem. -/
theorem actual_scalar_graph_vector_identity
    {p₀ b:E}{ρ r:ℝ}(hr:0<r){W:Set E}
    {f:E→ℂ}{R:E→F}{v:E}{Λ:E→ℂ}
    (hR:AnalyticOnNhd ℂ R W)
    (hΛ:AnalyticOnNhd ℂ Λ (ball p₀ ρ))
    (hGraph:∀h∈ball p₀ ρ,‖Λ h‖<r/2∧
      ∀l:ℂ,‖l‖≤r→(f (h+l•v)=0↔l=Λ h))
    (hBW:∀h∈ball p₀ ρ,∀l:ℂ,‖l‖≤r→h+l•v∈W)
    (hb:b∈ball p₀ ρ)(hb0:f b=0)
    (hLocal:∀ᶠ q in 𝓝 b,f q=0→R q=0):
    ∀q∈ball p₀ ρ,f q=0→R q=0:=by
  let G:E→E:=fun h=>h+Λ h•v
  have hΛr(h:E)(hh:h∈ball p₀ ρ):‖Λ h‖≤r:=by
    have h:‖Λ h‖<r/2:=(hGraph h hh).1
    linarith
  have hG:AnalyticOnNhd ℂ G (ball p₀ ρ):=
    fun h hh=>analyticAt_id.add ((hΛ h hh).smul analyticAt_const)
  have hImage(h:E)(hh:h∈ball p₀ ρ):G h∈W:=hBW h hh (Λ h) (hΛr h hh)
  have hEq:AnalyticOnNhd ℂ (R∘G) (ball p₀ ρ):=
    fun h hh=>(hR _ (hImage h hh)).comp (hG h hh)
  have hzero(h:E)(hh:h∈ball p₀ ρ):f (G h)=0:=
    ((hGraph h hh).2 _ (hΛr h hh)).2 rfl
  have hΛ0:Λ b=0:=(((hGraph b hb).2 0 (by simpa using hr.le)).1
    (by simpa using hb0)).symm
  have hGb:G b=b:=by simp[G,hΛ0]
  have hNear:Tendsto G (𝓝 b) (𝓝 b):=by
    simpa only [hGb] using (hG b hb).continuousAt.tendsto
  have hLoc:∀ᶠ h in 𝓝 b,(R∘G) h=(fun _=>0) h:=by
    filter_upwards[hNear.eventually hLocal,isOpen_ball.mem_nhds hb] with h h1 h2
    exact h1 (hzero h h2)
  have hall:=hEq.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball p₀ ρ).isPreconnected hb hLoc
  intro q hq hq0
  have hqΛ:Λ q=0:=(((hGraph q hq).2 0 (by simpa using hr.le)).1
    (by simpa using hq0)).symm
  simpa[G,Function.comp_def,hqΛ] using hall hq
end GeneralMultibrot.ActualPrimitiveScalarGraphVectorIdentity
