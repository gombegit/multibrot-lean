/- Actual analytic continuation of noncenter attracting orbit on
normalized Tan slice and genuine multiplier submersion from the
literal fixed-orbit polynomial direction. No class-equivalence
assumption is made here. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveNoncenterMultiplierDirection
public import GeneralMultibrot.ActualPrimitiveAnalyticGraph
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveBanachEvaluation
open GeneralMultibrot.ActualPrimitiveAnalyticGraph
open GeneralMultibrot.ActualPrimitiveNoncenterMultiplierDirection
namespace GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem actual_joint_iterate {d:ℕ}{U:Set ℂ}(hU:IsOpen U)
    {k:Tan d U}{z:ℂ}:∀n:ℕ,(∀i<n,(fn k)^[i] z∈U)→
      AnalyticAt ℂ (fun q:Tan d U × ℂ=>(fn q.1)^[n] q.2) (k,z):=by
  intro n
  induction n with
  |zero=>intro _;simpa using (analyticAt_snd:AnalyticAt ℂ (fun q:Tan d U × ℂ=>q.2) (k,z))
  |succ n ih=>
    intro h
    have he:(fun q:Tan d U × ℂ=>(fn q.1)^[n+1] q.2)=
      (fun q:Tan d U × ℂ=>fn q.1 q.2)∘(fun q:Tan d U × ℂ=>(q.1,(fn q.1)^[n] q.2)):=by
      funext q;exact iterate_succ_apply' _ _ _
    rw[he]
    exact (joint hU k (h n n.lt_succ_self)).comp_of_eq
      (analyticAt_fst.prod (ih (fun i hi=>h i (hi.trans n.lt_succ_self)))) rfl

theorem actual_iterate_derivative_product {d:ℕ}{U:Set ℂ}(hU:IsOpen U)
    {k:Tan d U}{z:ℂ}:∀n:ℕ,(∀i<n,(fn k)^[i] z∈U)→
      HasDerivAt ((fn k)^[n]) (∏i∈Finset.range n,deriv (fn k) ((fn k)^[i] z)) z:=by
  intro n
  induction n with
  |zero=>intro _;simpa using hasDerivAt_id z
  |succ n ih=>
    intro h
    have h1:=((fn_diff k).1.differentiableAt (hU.mem_nhds (h n n.lt_succ_self))).hasDerivAt
    have h2:=ih (fun i hi=>h i (hi.trans n.lt_succ_self))
    rw[Finset.prod_range_succ,mul_comm]
    simpa only[iterate_succ'] using h1.comp z h2

private theorem analyticAt_directional_derivative {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {F : E → ℂ} {x : E}
    (hF : AnalyticAt ℂ F x) (v : E) :
    AnalyticAt ℂ (fun q => fderiv ℂ F q v) x :=
  ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp hF.fderiv

/-- Spatial derivative of actual slice evaluation is jointly analytic,
including varying base parameter and spatial point. -/
theorem actual_joint_spatial_derivative {d:ℕ}{U:Set ℂ}(hU:IsOpen U)
    (k:Tan d U){z:ℂ}(hz:z∈U):
    AnalyticAt ℂ (fun q:Tan d U × ℂ=>deriv (fn q.1) q.2) (k,z):=by
  let F(q:Tan d U × ℂ):ℂ:=fn q.1 q.2
  let D(q:Tan d U × ℂ):ℂ:=fderiv ℂ F q (0,1)
  have hF:AnalyticAt ℂ F (k,z):=joint hU k hz
  have hD : AnalyticAt ℂ D (k,z) := analyticAt_directional_derivative hF (0,1)
  have he:∀ᶠ q:↥(Tan d U) × ℂ in 𝓝 (k,z),D q=deriv (fn q.1) q.2:=by
    have hN:∀ᶠ q:↥(Tan d U) × ℂ in 𝓝 (k,z),q.2∈U:=
      continuous_snd.continuousAt.tendsto.eventually_mem (hU.mem_nhds hz)
    filter_upwards[hN] with q hq
    have h:=((joint hU q.1 hq).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv
    exact h.symm
  exact hD.congr he

/-- At a noncenter attracting cycle, local periodic-point and multiplier
functions are analytic on the full normalized Banach slice; the
multiplier differential is not zero. -/
theorem actual_noncenter_multiplier_submersion {d p:ℕ}{U:Set ℂ}
    (hd:0<d)(hU:IsOpen U)(h0:(0:ℂ)∈U)(hb:Bornology.IsBounded U)
    (hp:0<p)(k:Tan d U)(z:ℂ)
    (hOrb:∀i<p,(fn k)^[i] z∈U)(hPer:(fn k)^[p] z=z)
    (hz:z≠0)(hDistinct:∀i,0 < i → i < p → (fn k)^[i] z≠z)
    (hReg:∀i<p,deriv (fn k) ((fn k)^[i] z)≠0)
    (hAttr:‖∏i∈Finset.range p,deriv (fn k) ((fn k)^[i] z)‖<1):
    ∃ξ:Tan d U→ℂ,∃«λ»:Tan d U→ℂ,∃v:Tan d U,
      AnalyticAt ℂ ξ k∧ξ k=z∧
      (∀ᶠ q in 𝓝 k,(fn q)^[p] (ξ q)=ξ q)∧
      (∀q,«λ» q=∏i∈Finset.range p,deriv (fn q) ((fn q)^[i] (ξ q)))∧
      AnalyticAt ℂ «λ» k∧fderiv ℂ «λ» k v≠0:=by
  let : CompleteSpace (Tan d U):=complete hd hU h0
  let G(q:Tan d U × ℂ):ℂ:=(fn q.1)^[p] q.2-q.2
  have hG:AnalyticAt ℂ G (k,z):=(actual_joint_iterate hU p hOrb).sub analyticAt_snd
  let M:ℂ:=∏i∈Finset.range p,deriv (fn k) ((fn k)^[i] z)
  have hM:M≠1:=fun he=>by rw[show (∏i∈Finset.range p,deriv (fn k) ((fn k)^[i] z))=1 from he,norm_one] at hAttr;exact lt_irrefl _ hAttr
  have hLine:HasDerivAt (fun w:ℂ=>(k,w)) (0,1) z:=
    (hasDerivAt_const z k).prodMk (hasDerivAt_id z)
  have hD1:HasDerivAt (fun w:ℂ=>(fn k)^[p] w-w) (fderiv ℂ G (k,z) (0,1)) z:=
    hG.differentiableAt.hasFDerivAt.comp_hasDerivAt z hLine
  have hD2:HasDerivAt (fun w:ℂ=>(fn k)^[p] w-w) (M-1) z:=
    (actual_iterate_derivative_product hU p hOrb).sub (hasDerivAt_id z)
  have hGd:fderiv ℂ G (k,z) (0,1)≠0:=by rw[hD1.unique hD2];exact sub_ne_zero.2 hM
  obtain ⟨ξ,hξ,hξz,hGraph⟩:=impl hG (by simp[G,hPer]) hGd
  have hξC:Tendsto (fun q=>(q,ξ q)) (𝓝 k) (𝓝 (k,z)):=by
    rw[←hξz];exact (continuousAt_id.prodMk hξ.continuousAt).tendsto
  have hCycle:∀ᶠ q in 𝓝 k,(fn q)^[p] (ξ q)=ξ q:=by
    filter_upwards[hξC.eventually hGraph] with q hq
    exact sub_eq_zero.1 (hq.2 rfl)
  let «λ»(q:Tan d U):ℂ:=∏i∈Finset.range p,deriv (fn q) ((fn q)^[i] (ξ q))
  have hMultiplier:AnalyticAt ℂ «λ» k:=by
    apply Finset.analyticAt_fun_prod
    intro i hi
    have hilt:=Finset.mem_range.1 hi
    have hJi:AnalyticAt ℂ (fun q:Tan d U=>(q,ξ q)) k:=analyticAt_id.prod hξ
    have hIt:AnalyticAt ℂ (fun q:Tan d U=>(fn q)^[i] (ξ q)) k:=by
      have he:AnalyticAt ℂ (fun q:Tan d U × ℂ=>(fn q.1)^[i] q.2) (k,ξ k):=by
        rw[hξz];exact actual_joint_iterate hU i (fun j hj=>hOrb j (hj.trans hilt))
      exact he.comp_of_eq hJi rfl
    have hPair:AnalyticAt ℂ (fun q:Tan d U=>(q,(fn q)^[i] (ξ q))) k:=analyticAt_id.prod hIt
    have hJD:AnalyticAt ℂ (fun q:Tan d U × ℂ=>deriv (fn q.1) q.2) (k,(fn k)^[i] (ξ k)):=by
      rw[hξz];exact actual_joint_spatial_derivative hU k (hOrb i hilt)
    exact hJD.comp_of_eq hPair rfl
  obtain ⟨v,c,hc,hFix,hMul⟩:=actual_noncenter_multiplier_direction hU hb hp k
    (fun i=>(fn k)^[i] z) hOrb hz hDistinct hReg
  have hFixedOrbit:∀t:ℂ,∀i≤p,(fn (k+t•v))^[i] z=(fn k)^[i] z:=by
    intro t i
    induction i with
    |zero=>intro _;rfl
    |succ i ih=>
      intro hi;rw[iterate_succ_apply',ih (by omega),hFix t i (by omega),iterate_succ_apply' (fn k) i z]
  have hLineC:Tendsto (fun t:ℂ=>(k+t•v,z)) (𝓝 0) (𝓝 (k,z)):=by
    have h : Continuous (fun t:ℂ => (k+t•v,z)) := by fun_prop
    simpa using h.tendsto 0
  have hξline:∀ᶠ t:ℂ in 𝓝 0,ξ (k+t•v)=z:=by
    filter_upwards[hLineC.eventually hGraph] with t ht
    exact ht.1 (by simp[G,hFixedOrbit t p le_rfl,hPer])
  have hMultiplierLine:(fun t:ℂ=>«λ» (k+t•v))=ᶠ[𝓝 0](fun t=>M+t*c):=by
    filter_upwards[hξline] with t ht
    dsimp[«λ»];rw[ht]
    calc
      _ = ∏i∈Finset.range p,deriv (fn (k+t•v)) ((fn k)^[i] z):=by
        apply Finset.prod_congr rfl
        intro i hi;rw[hFixedOrbit t i (le_of_lt (Finset.mem_range.1 hi))]
      _ = M+t*c:=hMul t
  have ht1:HasDerivAt (fun t:ℂ=>k+t•v) v 0:=by
    simpa using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add k
  have hMultiplierDer:HasDerivAt (fun t:ℂ=>«λ» (k+t•v)) (fderiv ℂ «λ» k v) 0:=by
    exact HasFDerivAt.comp_hasDerivAt (0:ℂ) (by simpa using hMultiplier.differentiableAt.hasFDerivAt) ht1
  have hcDer:HasDerivAt (fun t:ℂ=>«λ» (k+t•v)) c 0:=by
    simpa only [one_mul] using (((hasDerivAt_id (0:ℂ)).mul_const c).const_add M).congr_of_eventuallyEq hMultiplierLine
  exact ⟨ξ,«λ»,v,hξ,hξz,hCycle,fun q=>rfl,hMultiplier,by rwa[hMultiplierDer.unique hcDer]⟩

end GeneralMultibrot.ActualPrimitiveNoncenterMultiplierGraph
