/- Actual local exclusion of the trimmed pulled graph at its repelling
fixed mark, uniformly over nearby parameters, even if these parameters
are escaping. Uses true base motion, exact periodic ray iteration, and
the actual moving finite-iterate inverse. -/
module
public import GeneralMultibrot.ActualParameterTrimmedGraph
public import GeneralMultibrot.ActualEscapingRayStep
public import GeneralMultibrot.MovingOrbitInverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.ActualEscapingRayStep
open GeneralMultibrot.ActualParameterInitialGraph GeneralMultibrot.ActualParameterTrimmedGraph
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.MovingOrbitInverse
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ParabolicPhasePeriod
open GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualParameterTrimmedLocalGap
set_option maxHeartbeats 2400000

theorem forward_periodic_phase_preimage {d q k:ℕ}(hq:0<q){A:Set ℂ}
    (hA:A⊆eventualPhaseSet d 0 q)
    (hF:MapsTo (fun z:ℂ=>z^d) A A){u:ℂ}(hu:u∈A):
    ∃v∈A,v^(d^k)=u:=by
  have hP:u^(d^q)=u:=by simpa using (hA hu).2
  have hP':u^(d^(0+q))=u^(d^0):=by simpa using hP
  have hQ:k≤q*k:=by
    calc _=1*k:=by simp
         _≤q*k:=Nat.mul_le_mul_right _ (by omega)
  let m:=q*k-k
  refine ⟨u^(d^m),phase_forward_powers_mem hF hu m,?_⟩
  change (u^(d^(q*k-k)))^(d^k)=u
  rw [←pow_mul,←pow_add,show q*k-k+k=q*k by omega]
  simpa using phase_period_multiple hP' (n:=0) le_rfl k

/-- Uniform small original rays from the actual base holomorphic motion. -/
theorem actual_low_rays_uniform {d q:ℕ}(hd:2≤d)
    {U:Set ℂ}(hU:IsOpen U){a x:ℂ}{A:Set ℂ}(hA:A.Finite)
    (hBase:∀u∈A,Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x))
    {Y:ℂ→ℂ}(D:DiskCoordinates U a)(M:Motion)
    (hMark:∀c∈U,M.H (D.ψ c) x=Y c)
    (hRay:∀u∈A,∀t:ℝ,0<t→∀c∈U,
      M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)
    {c₀:ℂ}(hc₀:c₀∈U){r:ℝ}(hr:0<r):
    ∃δ>0,∀ᶠ c in 𝓝 c₀,∀u∈A,∀s∈Ioo (0:ℝ) δ,
      actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q s∈ball (Y c₀) r:=by
  let F:ℂ × ℂ→ℂ:=fun p=>M.H (D.ψ p.1) p.2
  have hC:ContinuousAt F (c₀,x):=
    ContinuousAt.comp (g:=fun p:ℂ × ℂ=>M.H p.1 p.2) (f:=fun p:ℂ × ℂ=>(D.ψ p.1,p.2))
      (M.cont.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨D.ψb.mapsTo hc₀,mem_univ _⟩))
      (((D.ψd.continuousOn.continuousAt (hU.mem_nhds hc₀)).comp continuousAt_fst).prodMk continuousAt_snd)
  have hP:∀ᶠ p in 𝓝 (c₀,x),F p∈ball (Y c₀) r:=by
    have h:=hC.eventually_mem (ball_mem_nhds (F (c₀,x)) hr)
    simpa only [F,hMark c₀ hc₀] using h
  rw [nhds_prod_eq] at hP
  obtain ⟨P,hP,Q,hQ,hPQ⟩:=eventually_prod_iff.1 hP
  have hL:∀ᶠ s:ℝ in 𝓝[>]0,∀u∈A,Q (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u s):=by
    have he:= (Finset.eventually_all hA.toFinset).2 (fun u hu=>(hBase u (hA.mem_toFinset.1 hu)).eventually hQ)
    exact he.mono fun s hs u hu=>hs u (hA.mem_toFinset.2 hu)
  obtain ⟨δ,hδ,hδL⟩:=mem_nhdsGT_iff_exists_Ioo_subset.1 hL
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hP,hU.mem_nhds hc₀] with c hPc hc u hu s hs
  have h:=hPQ hPc (hδL hs u hu)
  change M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u s)∈ball (Y c₀) r at h
  rw [hRay u hu s hs.1 c hc] at h
  exact h

theorem actual_trimmed_graph_local_gap {d q:ℕ}(hd:2≤d)(hq:0<q)
    {U:Set ℂ}(hU:IsOpen U){a x:ℂ}{A:Set ℂ}
    (hA:A⊆eventualPhaseSet d 0 q)
    (hF:MapsTo (fun z:ℂ=>z^d) A A)
    (hBase:∀u∈A,Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 x))
    {R:ℝ}(hR:0<R){Y:ℂ→ℂ}(hY:ContinuousOn Y U)
    (hFix:∀c∈U,criticalIter d c (Y c)=Y c)
    (hAllowed:∀u∈A,∀c∈U,PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u)
    (D:DiskCoordinates U a)(M:Motion)
    (hMark:∀c∈U,M.H (D.ψ c) x=Y c)
    (hRay:∀u∈A,∀t:ℝ,0<t→∀c∈U,
      M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)
    {c₀:ℂ}(hc₀:c₀∈U)(hYne:Y c₀≠0)(hc₀M:c₀∈multibrotSet d)(k:ℕ):
    ∃ρ>0,∀ᶠ c in 𝓝 c₀,∀w∈ball (Y c) ρ,w∉trimmedGraph hd A q R Y c k:=by
  let b:=Y c₀
  let C:=globalChart d hd
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  have hIt(c:ℂ)(hc:c∈U)(i:ℕ):orbitPoint d c (Y c) i=Y c:=Function.iterate_fixed (hFix c hc) i
  have hMul:cycleMultiplier d c₀ b k≠0:=by
    intro h
    obtain ⟨i,hi,he⟩:=(cycleMultiplier_eq_zero_iff hd c₀ b k).1 h
    change orbitPoint d c₀ (Y c₀) i=0 at he
    rw [hIt c₀ hc₀ i] at he
    exact hYne he
  obtain ⟨η,hη,r,hr,hInject⟩:=moving_orbit_locally_injective hMul
  obtain ⟨δ,hδ,hLow⟩:=actual_low_rays_uniform hd hU ((eventualPhaseSet_finite hd hq).subset hA) hBase D M hMark hRay hc₀ hr
  have hB:b∈filledJuliaSet d c₀:=periodicPoint_bounded_orbit (show PeriodicPointOfPeriod d c₀ b 1 from ⟨one_pos,hFix c₀ hc₀⟩)
  have hG0:greenPotential d c₀ b=0:=greenPotential_zero_of_mem_filled hd hB
  let L:=min δ (R/(d:ℝ)^k)
  have hL:0<L:=by dsimp[L];positivity
  have hGE:∀ᶠ p:ℂ × ℂ in 𝓝 (c₀,b),greenPotential d p.1 p.2<L:=
    (continuous_greenPotential d hd).continuousAt.eventually_lt continuousAt_const (by rw [hG0];exact hL)
  obtain ⟨s,hs,hS⟩:=Metric.eventually_nhds_iff_ball.1 hGE
  let ρ:=min r s/4
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hρr:ρ≤r/4:=by dsimp[ρ];gcongr;exact min_le_left _ _
  have hρs:ρ≤s/4:=by dsimp[ρ];gcongr;exact min_le_right _ _
  have hYnear:∀ᶠ c in 𝓝 c₀,Y c∈ball b ρ:=(hY.continuousAt (hU.mem_nhds hc₀)).eventually_mem (ball_mem_nhds _ hρ)
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hU.mem_nhds hc₀,ball_mem_nhds c₀ hη,ball_mem_nhds c₀ hs,hYnear,hLow] with c hc hcη hcs hYb hLowC w hw
  have hwNorm:‖w-b‖<2*ρ:=(norm_sub_le_norm_sub_add_norm_sub w (Y c) b).trans_lt
    (by linarith [mem_ball_iff_norm.1 hw,mem_ball_iff_norm.1 hYb])
  have hwR:w∈closedBall b r:=mem_closedBall_iff_norm.2 (by linarith)
  have hYR:Y c∈closedBall b r:=mem_closedBall_iff_norm.2 (by linarith [mem_ball_iff_norm.1 hYb])
  have hPair:(c,w)∈ball (c₀,b) s:=by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨mem_ball.1 hcs,by rw [dist_eq_norm];linarith⟩
  have hGw:=hS (c,w) hPair
  change greenPotential d c w<L at hGw
  have hGwR:greenPotential d c w<R/(d:ℝ)^k:=hGw.trans_le (min_le_right _ _)
  have hGd:greenPotential d c w<δ:=hGw.trans_le (min_le_left _ _)
  have hPow:0<(d:ℝ)^k:=by positivity
  have hRetG:greenPotential d c (orbitPoint d c w k)<R:=by
    change greenPotential d c ((criticalIter d c)^[k] w)<R
    rw [greenPotential_iterate d hd]
    simpa only [mul_comm] using (lt_div_iff₀ hPow).1 hGwR
  intro hTrim
  have hp:w∈pulledGraph hd A q R Y c k:=hTrim.1
  have hn:w∉retainedLow hd A q R Y c k:=hTrim.2
  change orbitPoint d c w k∈initialGraph hd A q R Y c at hp
  rcases hp with hHigh|h
  · exact (not_le_of_gt hRetG) hHigh
  rcases h with hMark'|⟨u,hu,t,ht,he⟩
  · have hEq:orbitPoint d c w k=orbitPoint d c (Y c) k:=(mem_singleton_iff.1 hMark').trans (hIt c hc k).symm
    have hwY:=hInject c hcη hwR hYR hEq
    exact hn (Or.inl (mem_singleton_iff.2 hwY))
  · have huPer:u^(d^q)=u:=by simpa using (hA hu).2
    have hGt:=actualPeriodicRay_green hd C (hA hu).1 hq huPer (hAllowed u hu c hc) ht
    change actualPeriodicRay d χ c u q t=orbitPoint d c w k at he
    rw [he] at hGt
    change greenPotential d c ((criticalIter d c)^[k] w)=t at hGt
    rw [greenPotential_iterate d hd] at hGt
    have hScale:t/(d:ℝ)^k=greenPotential d c w:=by rw [←hGt];exact mul_div_cancel_left₀ _ hPow.ne'
    obtain ⟨v,hv,hvP⟩:=forward_periodic_phase_preimage (k:=k) hq hA hF hu
    let u₀:=actualPeriodicRay d χ c v q (t/(d:ℝ)^k)
    have hPos:0<t/(d:ℝ)^k:=div_pos ht hPow
    have hu₀:u₀∈closedBall b r:=ball_subset_closedBall (hLowC v hv (t/(d:ℝ)^k) ⟨hPos,hScale.symm ▸ hGd⟩)
    have hVPer:v^(d^q)=v:=by simpa using (hA hv).2
    have hMap:=actualPeriodicRay_step_iterate hd C (hA hv).1 hq hVPer (hAllowed v hv c hc) hPos k
    change orbitPoint d c u₀ k=actualPeriodicRay d χ c (v^(d^k)) q ((d:ℝ)^k*(t/(d:ℝ)^k)) at hMap
    rw [hvP,mul_div_cancel₀ _ hPow.ne',he] at hMap
    have hEq:u₀=w:=hInject c hcη hu₀ hwR hMap
    exact hn (Or.inr ⟨v,hv,_,hPos,hScale.symm ▸ hGwR,hEq⟩)

end GeneralMultibrot.ActualParameterTrimmedLocalGap
