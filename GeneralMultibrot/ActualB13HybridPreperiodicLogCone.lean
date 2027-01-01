/- Actual all-degree preperiodic ray cone. The physical ray is
followed through all true finite local return iterates, and the
actual selected continuous root of the periodic cone identifies
the genuine model landed ray, including its full conical tail. -/
module
public import GeneralMultibrot.ActualB13HybridPeriodicLogCone
public import GeneralMultibrot.ActualB13PreperiodicLogCone
public import GeneralMultibrot.ActualB13ConeProjectionLimit
public import GeneralMultibrot.ActualCanonicalExteriorPair
public import GeneralMultibrot.ActualLandingPhasePeriod
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualLittleReturnStraightening
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RayPullbackLanding GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualCanonicalExteriorPair
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2600000

theorem actual_hybrid_preperiodic_log_cone {d n m q:ℕ}(hd:2≤d)(hn:0<n)(hq:0<q)
    {c a:ℂ}(hc:c∈multibrotSet d)(ha:a∈multibrotSet d)(L:LittleReturn d c n)
    (J:ℂ≃ₜℂ){V0:Set ℂ}(hVo:IsOpen V0)(hKV:littleFill L⊆V0)(hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a)
    {b u:ℂ}(hb:b∈littleFill L)(hu:‖u‖=1)
    (huPer:u^(d^(n*(m+q)))=u^(d^(n*m)))
    (hRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 b)):
    ∃v:ℂ,∃W:ℝ→ℂ,∃s C:ℝ,‖v‖=1∧0<s∧0≤C∧
      ContinuousOn W (Ioo 0 s)∧Tendsto W (𝓝[>]0) (𝓝 0)∧
      Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a v) (𝓝[>]0) (𝓝 (J b))∧
      ∀t∈Ioo 0 s,J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t)=
        globalChi d hd a (exp (W t)*v)∧0<(W t).re∧‖W t‖≤C*(W t).re:=by
  let f:=criticalIter d c
  let F:=f^[n]
  let g:=criticalIter d a
  let y:=F^[m] b
  let w:=u^(d^(n*m))
  have hy:y∈littleFill L := by
    intro j
    change F^[j] (F^[m] b)∈L.U
    rw[←Function.iterate_add_apply]
    exact hb _
  have hw:‖w‖=1:=by simp[w,norm_pow,hu]
  have hwPer:w^(d^(n*q))=w:=by
    dsimp[w]
    rw[←pow_mul,←pow_add,←Nat.mul_add,huPer]
  let R:=rayPt (fun p=>globalChi d hd p.1 p.2) c u
  let S:=rayPt (fun p=>globalChi d hd p.1 p.2) c w
  have hwRay:Tendsto S (𝓝[>]0) (𝓝 y):=by
    have H:=image_ray_lands hd (globalChart d hd) hc hu (n*m) hRay
    have he:f^[n*m] b=y:=by dsimp[y,F];rw[Function.iterate_mul]
    change Tendsto S (𝓝[>]0) (𝓝 (f^[n*m] b)) at H
    rwa[he] at H
  obtain ⟨v,W,s,C,hv,hvP,hs,hC,hW,hWL,hvLand,hCone⟩:=
    actual_hybrid_periodic_log_cone hd hn hq hc ha L J.continuous.continuousOn J.injective.injOn
      hVo hKV hVU hConj hImg hy hw hwPer hwRay
  have hKs:littleFill L⊆filledJuliaSet d c:=by
    intro z hz
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨0,hn,z,hz,rfl⟩)
  have hBk:∀i:ℕ,F^[i] b∈littleFill L:=by
    intro i j
    rw[←Function.iterate_add_apply]
    exact hb _
  have hFC:Continuous F:=return_continuous d c n
  have hEv:∀ᶠ t in 𝓝[>] (0:ℝ),∀i∈Finset.range (m+1),F^[i] (R t)∈V0:=by
    apply (eventually_all_finset _).2
    intro i hi
    have H:=((hFC.iterate i).continuousAt.tendsto (x:=b)).comp hRay
    exact H.eventually (hVo.mem_nhds (hKV (hBk i)))
  obtain ⟨r,hr,hr'⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hEv
  let D:ℝ:=(d:ℝ)^(n*m)
  let M:ℕ:=d^m
  have hD:0<D:=by dsimp[D];positivity
  have hM:0<M:=by dsimp[M];positivity
  let ρ:=min r (s/D)
  have hρ:0<ρ:=lt_min hr (div_pos hs hD)
  have hρr:ρ≤r:=min_le_left _ _
  have hDt(t:ℝ)(ht:t∈Ioo 0 ρ):D*t∈Ioo 0 s:=by
    refine ⟨mul_pos hD ht.1,?_⟩
    rw[mul_comm]
    exact (lt_div_iff₀ hD).1 (ht.2.trans_le (min_le_right _ _))
  have hConjI(t:ℝ)(ht:t∈Ioo 0 ρ):∀i≤m,g^[i] (J (R t))=J (F^[i] (R t)):=by
    intro i
    induction i with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hi
      rw[Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
      exact (hConj _ (hr' ⟨ht.1,ht.2.trans_le hρr⟩ i (Finset.mem_range.mpr (by omega)))).symm
  have hMap(t:ℝ)(ht:t∈Ioo 0 ρ):g^[m] (J (R t))=J (S (D*t)):=by
    rw[hConjI t ht m le_rfl]
    congr 1
    dsimp[F,f]
    rw[←Function.iterate_mul]
    exact map_iterate_ray hd (globalChart d hd) hc hu ht.1 (n*m)
  let Ea:=actual_global_exterior_pair hd ha
  have hOut(t:ℝ)(ht:0<t):J (R t)∈(filledJuliaSet d a)ᶜ:=by
    intro hk
    obtain ⟨z,hz,he⟩:=(hImg.symm ▸ hk:J (R t)∈J '' littleFill L)
    have H:R t∈filledJuliaSet d c:=J.injective he ▸ hKs hz
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu ht H
  have hDom(t:ℝ)(ht:0<t):(a,J (R t))∈dynamicalDomain d:=by
    change greenPotential d a 0<greenPotential d a (J (R t))
    rw[greenPotential_zero_of_mem hd ha]
    exact greenPotential_pos_of_not_mem_filled hd (hOut t ht)
  let P:=fun t=>globalPhi d hd a (J (R t))
  have hPc:ContinuousOn P (Ioo 0 ρ):=Ea.theta_diff.continuousOn.comp
    (J.continuous.comp_continuousOn ((continuousOn_ray hd (globalChart d hd) hc hu).mono Ioo_subset_Ioi_self))
    (fun t ht=>hOut t ht.1)
  let W₀:ℝ→ℂ:=fun t=>W (D*t)
  have hMul:Tendsto (fun t:ℝ=>D*t) (𝓝[>]0) (𝓝[>]0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa only[mul_zero,id_eq] using (show Tendsto (id:ℝ→ℝ) (𝓝[>]0) (𝓝 0) from nhdsWithin_le_nhds).const_mul D
    · filter_upwards[self_mem_nhdsWithin] with t ht using mul_pos hD ht
  have hW₀c:ContinuousOn W₀ (Ioo 0 ρ):=hW.comp (continuous_const.mul continuous_id).continuousOn hDt
  have hW₀L:Tendsto W₀ (𝓝[>]0) (𝓝 0):=hWL.comp hMul
  have hPow(t:ℝ)(ht:t∈Ioo 0 ρ):P t^M=exp (W₀ t)*v:=by
    have h:=globalPhi_iterate d hd (hDom t ht.1) m
    change globalPhi d hd a (g^[m] (J (R t)))=P t^M at h
    rw[hMap t ht,(hCone _ (hDt t ht)).1] at h
    have he:exp (W₀ t)*v∈exterior:=by
      change 1<‖exp (W₀ t)*v‖
      rw[norm_mul,hv,mul_one,norm_exp,Real.one_lt_exp_iff]
      exact (hCone _ (hDt t ht)).2.1
    rw[Ea.left _ he] at h
    exact h.symm
  obtain ⟨p,σ,hσ,hσρ,hp,hpV,hPL,hQL,hQc,hQ⟩:=
    actual_preperiodic_root_log_cone hM hρ hC hv hPc hW₀c hW₀L hPow
      (fun t ht=>(hCone _ (hDt t ht)).2)
  let Q:ℝ→ℂ:=fun t=>W₀ t/(M:ℂ)
  have hS:∀t∈Ioo 0 σ,J (R t)=globalChi d hd a (exp (Q t)*p)∧
      0<(Q t).re∧‖Q t‖≤C*(Q t).re:=by
    intro t ht
    have HE:=Ea.right _ (hOut t ht.1)
    change globalChi d hd a (P t)=J (R t) at HE
    rw[(hQ t ht).1] at HE
    exact ⟨HE.symm,(hQ t ht).2⟩
  have hpRay:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (p^(d^m))) (𝓝[>]0) (𝓝 (J y)):=by
    change p^M=v at hpV
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (p^M)) (𝓝[>]0) (𝓝 (J y))
    rwa[hpV]
  obtain ⟨z',_,_,hzRay⟩:=ray_landing_pullback_iterate hd (globalChart d hd) ha hp m hpRay
  have hConeLim:Tendsto (fun t=>globalChi d hd a (exp (Q t)*p)) (𝓝[>]0) (𝓝 z'):=
    actual_cone_projection_tendsto hd ha hp hzRay hC hQL
      ((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 σ from Ioo_mem_nhdsGT hσ).mono fun t ht=>(hS t ht).2)
  have hJLim:Tendsto (J∘R) (𝓝[>]0) (𝓝 (J b)):=J.continuous.continuousAt.tendsto.comp hRay
  have hOther:Tendsto (J∘R) (𝓝[>]0) (𝓝 z'):=hConeLim.congr'
    ((show ∀ᶠ t in 𝓝[>] (0:ℝ),t∈Ioo 0 σ from Ioo_mem_nhdsGT hσ).mono fun t ht=>(hS t ht).1.symm)
  have hEq:z'=J b:=tendsto_nhds_unique hOther hJLim
  exact ⟨p,Q,σ,C,hp,hσ,hC,hQc,hQL,hEq ▸ hzRay,hS⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
