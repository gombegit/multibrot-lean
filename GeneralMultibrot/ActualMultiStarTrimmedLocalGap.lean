/- Uniform physical gap from the trimmed graph at each moving marked
periodic point. Finite phase labels and simple moving inverses suffice;
the marks need not form a single orbit. -/
module
public import GeneralMultibrot.ActualMultiStarTrimmedGraph
public import GeneralMultibrot.ActualParameterTrimmedLocalGap
public import GeneralMultibrot.ActualShortestPortraitSector
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualEventualPhaseForbidden GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualParameterTrimmedLocalGap GeneralMultibrot.MovingOrbitInverse
open GeneralMultibrot.ActualMultiStarMarks GeneralMultibrot.ActualMultiStarGraph
open GeneralMultibrot.ActualMultiStarTrimmedGraph GeneralMultibrot.ActualEscapingRayStep
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.Slod GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualParameterPuzzlePhaseAvoidance
namespace GeneralMultibrot.ActualMultiStarTrimmedLocalGap
set_option maxHeartbeats 2400000

/-- A positive iterate is injective on the set of actual q-periodic
points, without using injectivity on their neighborhoods. -/
theorem periodic_iterate_injective {d q k:ℕ}{c x y:ℂ}
    (hx:PeriodicPointOfPeriod d c x q)(hy:PeriodicPointOfPeriod d c y q)
    (h:orbitPoint d c x k=orbitPoint d c y k):x=y:=by
  have hLE:k≤q*k:=by
    have h':=Nat.mul_le_mul_right k (show 1≤q by have :=hx.1;omega)
    simpa using h'
  have he:=congrArg (fun w=>orbitPoint d c w (q*k-k)) h
  rw [←orbitPoint_add,←orbitPoint_add,show q*k-k+k=q*k by omega] at he
  have hmod:(q*k)%q=0:=Nat.mod_eq_zero_of_dvd ⟨k,rfl⟩
  rwa [orbitPoint_mod_period hx (q*k),orbitPoint_mod_period hy (q*k),hmod,orbitPoint_zero,orbitPoint_zero] at he

theorem label_forward_iterate {d q:ℕ}(hd:2≤d){A U:Set ℂ}{a:ℂ}
    (Y:Labels (q:=q) hd A U a)(hF:MapsTo (fun u:ℂ=>u^d) A A)
    {u:ℂ}(hu:u∈A){c:ℂ}(hc:c∈U)(k:ℕ):
    orbitPoint d c (Y.Y u c) k=Y.Y (u^(d^k)) c:=by
  induction k with
  | zero=>simp [orbitPoint_zero]
  | succ k ih=>
    rw [orbitPoint_succ,ih]
    have h:=Y.forward _ (phase_forward_powers_mem hF hu k) c hc
    simpa only [criticalIter,pow_succ,pow_mul] using h

theorem label_return_nonzero {d q:ℕ}(hd:2≤d){A U:Set ℂ}{a:ℂ}
    (Y:Labels (q:=q) hd A U a){u:ℂ}(hu:u∈A){c:ℂ}(hc:c∈U)(k:ℕ):
    cycleMultiplier d c (Y.Y u c) k≠0:=by
  intro he
  obtain ⟨j,hj,hz⟩:=(cycleMultiplier_eq_zero_iff hd c (Y.Y u c) k).1 he
  have hP:=Y.periodic u hu c hc
  have h0:cycleMultiplier d c (Y.Y u c) q=0:=
    (cycleMultiplier_eq_zero_iff hd c (Y.Y u c) q).2 ⟨j%q,Nat.mod_lt _ hP.1,by rw [←orbitPoint_mod_period hP];exact hz⟩
  have hRep:=Y.repelling u hu c hc
  rw [h0,norm_zero] at hRep
  linarith

theorem actual_single_label_low_ray_uniform {d q:ℕ}(hd:2≤d)
    {U:Set ℂ}(hU:IsOpen U){a:ℂ}(ha:a∈multibrotSet d)(haU:a∈U){A:Set ℂ}
    (Y:Labels (q:=q) hd A U a)(D:DiskCoordinates U a)(M:Motion)
    (hMark:∀u∈A,∀c∈U,M.H (D.ψ c) (Y.Y u a)=Y.Y u c)
    (hRay:∀u∈A,∀t:ℝ,0<t→∀c∈U,
      M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)
    {u:ℂ}(hu:u∈A){c₀:ℂ}(hc₀:c₀∈U){r:ℝ}(hr:0<r):
    ∃δ>0,∀ᶠ c in 𝓝 c₀,∀s∈Ioo (0:ℝ) δ,
      actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q s∈ball (Y.Y u c₀) r:=by
  have hL:∀v∈({u}:Set ℂ),Tendsto (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a v)
      (𝓝[>]0) (𝓝 (Y.Y u a)):=by
    intro v hv
    have hv':v=u:=mem_singleton_iff.1 hv
    subst v
    have he:actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) a u q=DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u:=funext (base_periodic_ray_eq hd ha u)
    simpa only [he] using Y.land u hu a haU
  obtain ⟨δ,hδ,hEv⟩:=actual_low_rays_uniform hd hU (finite_singleton u) hL D M (hMark u hu)
    (fun v hv t ht c hc=>by have he:v=u:=mem_singleton_iff.1 hv;subst v;exact hRay _ hu t ht c hc) hc₀ hr
  exact ⟨δ,hδ,hEv.mono fun c hc s hs=>hc u (mem_singleton _) s hs⟩

theorem actual_multistar_trimmed_graph_local_gap {d q:ℕ}(hd:2≤d)(hq:0<q)
    {U:Set ℂ}(hU:IsOpen U){a:ℂ}(ha:a∈multibrotSet d)(haU:a∈U)
    {A:Set ℂ}(hA:A⊆eventualPhaseSet d 0 q)
    (hF:MapsTo (fun u:ℂ=>u^d) A A){R:ℝ}(hR:0<R)
    (Y:Labels (q:=q) hd A U a)
    (hAllowed:∀u∈A,∀c∈U,PhaseAllowed d (fun p=>globalPhi d hd p.1 p.2) c u)
    (D:DiskCoordinates U a)(M:Motion)
    (hMark:∀u∈A,∀c∈U,M.H (D.ψ c) (Y.Y u a)=Y.Y u c)
    (hRay:∀u∈A,∀t:ℝ,0<t→∀c∈U,
      M.H (D.ψ c) (DynamicalRays.rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
        actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u q t)
    {u₀:ℂ}(hu₀:u₀∈A){c₀:ℂ}(hc₀:c₀∈U)(k:ℕ):
    ∃ρ>0,∀ᶠ c in 𝓝 c₀,∀w∈ball (Y.Y u₀ c) ρ,w∉multiTrimmedGraph hd A q R Y.Y c k:=by
  let b:=Y.Y u₀ c₀
  let z:=orbitPoint d c₀ b k
  let C:=globalChart d hd
  let χ:=fun p:ℂ × ℂ=>globalChi d hd p.1 p.2
  obtain ⟨η,hη,r,hr,hInject⟩:=moving_orbit_locally_injective (label_return_nonzero hd Y hu₀ hc₀ k)
  have hG0:greenPotential d c₀ b=0:=greenPotential_zero_of_mem_filled hd (periodicPoint_bounded_orbit (Y.periodic u₀ hu₀ c₀ hc₀))
  let g:ℂ × ℂ→ℝ:=fun p=>greenPotential d p.1 p.2
  let F:ℂ × ℂ→ℂ:=fun p=>orbitPoint d p.1 p.2 k
  have hGc:Continuous g:=continuous_greenPotential d hd
  have hFc:Continuous F:=continuous_orbitPoint_joint d k
  have hSmall:∀ᶠ p in 𝓝 (c₀,b),g p<R/(d:ℝ)^k:=hGc.continuousAt.eventually_lt continuousAt_const
    (by dsimp [g];rw [hG0];positivity)
  have hPairU:∀ᶠ p:ℂ × ℂ in 𝓝 (c₀,b),p.1∈U:=continuous_fst.continuousAt.eventually_mem (hU.mem_nhds hc₀)
  have hPairη:∀ᶠ p:ℂ × ℂ in 𝓝 (c₀,b),p.1∈ball c₀ η:=continuous_fst.continuousAt.eventually_mem (ball_mem_nhds _ hη)
  have hPairr:∀ᶠ p:ℂ × ℂ in 𝓝 (c₀,b),p.2∈closedBall b r:=continuous_snd.continuousAt.eventually_mem
    (mem_of_superset (ball_mem_nhds _ hr) ball_subset_closedBall)
  have hPow:0<(d:ℝ)^k:=by positivity
  have hFamily(u:ℂ)(hu:u∈A):∀ᶠ p:ℂ × ℂ in 𝓝 (c₀,b),
      (F p=Y.Y u p.1→p.2∈multiRetainedLow hd A q R Y.Y p.1 k)∧
      (∀t:ℝ,0<t→actualPeriodicRay d χ p.1 u q t=F p→p.2∈multiRetainedLow hd A q R Y.Y p.1 k):=by
    obtain ⟨v,hv,hvP⟩:=forward_periodic_phase_preimage (k:=k) hq hA hF hu
    have hvMap(c:ℂ)(hc:c∈U):orbitPoint d c (Y.Y v c) k=Y.Y u c:=by
      rw [label_forward_iterate hd Y hF hv hc k,hvP]
    have huNorm:‖u‖=1:=(hA hu).1
    have hvNorm:‖v‖=1:=(hA hv).1
    have huPer:u^(d^q)=u:=by simpa using (hA hu).2
    have hvPer:v^(d^q)=v:=by simpa using (hA hv).2
    by_cases hSame:Y.Y v c₀=b
    · have hVnear:∀ᶠ c in 𝓝 c₀,Y.Y v c∈closedBall b r:=by
        have h:=((Y.holo v hv).continuousOn.continuousAt (hU.mem_nhds hc₀)).eventually_mem
          (mem_of_superset (ball_mem_nhds (Y.Y v c₀) hr) ball_subset_closedBall)
        simpa only [hSame] using h
      obtain ⟨δ,hδ,hLow⟩:=actual_single_label_low_ray_uniform hd hU ha haU Y D M hMark hRay hv hc₀ hr
      have hGsmall:∀ᶠ p in 𝓝 (c₀,b),g p<δ:=hGc.continuousAt.eventually_lt continuousAt_const
        (by dsimp[g];rwa [hG0])
      filter_upwards [hPairU,hPairη,hPairr,hSmall,hGsmall,
        continuous_fst.continuousAt.preimage_mem_nhds hVnear,
        continuous_fst.continuousAt.preimage_mem_nhds hLow] with p hpU hpη hpR hpSm hpG hpV hpL
      constructor
      · intro he
        have hpV':orbitPoint d p.1 (Y.Y v p.1) k=orbitPoint d p.1 p.2 k:=(hvMap p.1 hpU).trans he.symm
        have he':Y.Y v p.1=p.2:=hInject p.1 hpη hpV hpR hpV'
        exact Or.inl ⟨v,hv,he'⟩
      · intro t ht he
        have hGt:=actualPeriodicRay_green hd C huNorm hq huPer (hAllowed u hu p.1 hpU) ht
        rw [he] at hGt
        change greenPotential d p.1 ((criticalIter d p.1)^[k] p.2)=t at hGt
        rw [greenPotential_iterate d hd] at hGt
        have hScale:t/(d:ℝ)^k=g p:=by rw [←hGt];exact mul_div_cancel_left₀ _ hPow.ne'
        have hPos:0<t/(d:ℝ)^k:=div_pos ht hPow
        let w:=actualPeriodicRay d χ p.1 v q (t/(d:ℝ)^k)
        have hwR:w∈closedBall b r:=ball_subset_closedBall (by rw [←hSame];exact hpL _ ⟨hPos,hScale.symm ▸ hpG⟩)
        have hMap:=actualPeriodicRay_step_iterate hd C hvNorm hq hvPer (hAllowed v hv p.1 hpU) hPos k
        change orbitPoint d p.1 w k=actualPeriodicRay d χ p.1 (v^(d^k)) q ((d:ℝ)^k*(t/(d:ℝ)^k)) at hMap
        rw [hvP,mul_div_cancel₀ _ hPow.ne',he] at hMap
        have hwEq:w=p.2:=hInject p.1 hpη hwR hpR hMap
        exact Or.inr ⟨v,hv,_,hPos,hScale.symm ▸ hpSm,hwEq⟩
    · have hDiff:z≠Y.Y u c₀:=by
        intro he
        apply hSame
        exact periodic_iterate_injective (Y.periodic v hv c₀ hc₀) (Y.periodic u₀ hu₀ c₀ hc₀) ((hvMap c₀ hc₀).trans he.symm)
      let s:=dist z (Y.Y u c₀)/3
      have hs:0<s:=div_pos (dist_pos.2 hDiff) (by norm_num)
      obtain ⟨δ,hδ,hLow⟩:=actual_single_label_low_ray_uniform hd hU ha haU Y D M hMark hRay hu hc₀ hs
      have hSc:∀ᶠ p in 𝓝 (c₀,b),F p∈ball z s:=hFc.continuousAt.eventually_mem (ball_mem_nhds _ hs)
      have hYc:∀ᶠ c in 𝓝 c₀,Y.Y u c∈ball (Y.Y u c₀) s:=
        (Y.holo u hu).continuousOn.continuousAt (hU.mem_nhds hc₀) |>.eventually_mem (ball_mem_nhds _ hs)
      have hGsmall:∀ᶠ p in 𝓝 (c₀,b),g p<δ/(d:ℝ)^k:=hGc.continuousAt.eventually_lt continuousAt_const
        (by dsimp[g];rw [hG0];positivity)
      have hDis(w:ℂ)(hw:w∈ball z s)(hw':w∈ball (Y.Y u c₀) s):False:=by
        have hh:=dist_triangle z w (Y.Y u c₀)
        rw [dist_comm z w] at hh
        have h1:=mem_ball.1 hw
        have h2:=mem_ball.1 hw'
        dsimp [s] at h1 h2
        linarith [dist_pos.2 hDiff]
      filter_upwards [hPairU,hSc,hGsmall,continuous_fst.continuousAt.preimage_mem_nhds hYc,
        continuous_fst.continuousAt.preimage_mem_nhds hLow] with p hpU hpS hpG hpY hpL
      constructor
      · intro he;exact (hDis _ hpS (he.symm ▸ hpY)).elim
      · intro t ht he
        have hGt:=actualPeriodicRay_green hd C huNorm hq huPer (hAllowed u hu p.1 hpU) ht
        rw [he] at hGt
        change greenPotential d p.1 ((criticalIter d p.1)^[k] p.2)=t at hGt
        rw [greenPotential_iterate d hd] at hGt
        have htd:t<δ:=by rw [←hGt,mul_comm];exact (lt_div_iff₀ hPow).1 hpG
        exact (hDis _ hpS (he ▸ hpL t ⟨ht,htd⟩)).elim
  have hAF: A.Finite:=(eventualPhaseSet_finite hd hq).subset hA
  have hAll:∀ᶠ p:ℂ × ℂ in 𝓝 (c₀,b),∀u∈A,
      (F p=Y.Y u p.1→p.2∈multiRetainedLow hd A q R Y.Y p.1 k)∧
      (∀t:ℝ,0<t→actualPeriodicRay d χ p.1 u q t=F p→p.2∈multiRetainedLow hd A q R Y.Y p.1 k):=by
    have h:=(Finset.eventually_all hAF.toFinset).2 (fun u hu=>hFamily u (hAF.mem_toFinset.1 hu))
    exact h.mono fun p hp u hu=>hp u (hAF.mem_toFinset.2 hu)
  have hGap:∀ᶠ p:ℂ × ℂ in 𝓝 (c₀,b),p.2∉multiTrimmedGraph hd A q R Y.Y p.1 k:=by
    filter_upwards [hSmall,hAll] with p hpG hpAll hTrim
    have hP:p.2∈multiPulledGraph hd A q R Y.Y p.1 k:=hTrim.1
    change F p∈multiInitialGraph hd A q R Y.Y p.1 at hP
    rcases hP with hHigh|⟨u,hu,he⟩|⟨u,hu,t,ht,he⟩
    · change R≤greenPotential d p.1 ((criticalIter d p.1)^[k] p.2) at hHigh
      rw [greenPotential_iterate d hd,mul_comm] at hHigh
      exact not_le_of_gt ((lt_div_iff₀ hPow).1 hpG) hHigh
    · exact hTrim.2 ((hpAll u hu).1 he.symm)
    · exact hTrim.2 ((hpAll u hu).2 t ht he)
  obtain ⟨s,hs,hS⟩:=Metric.eventually_nhds_iff_ball.1 hGap
  let ρ:=s/3
  have hρ:0<ρ:=by dsimp[ρ];positivity
  have hYnear:∀ᶠ c in 𝓝 c₀,Y.Y u₀ c∈ball b ρ:=
    ((Y.holo u₀ hu₀).continuousOn.continuousAt (hU.mem_nhds hc₀)).eventually_mem (ball_mem_nhds _ hρ)
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [ball_mem_nhds c₀ hs,hYnear] with c hc hY w hw
  apply hS (c,w)
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨mem_ball.1 hc,?_⟩
  have hh:=dist_triangle w (Y.Y u₀ c) b
  linarith [mem_ball.1 hw,mem_ball.1 hY,show ρ=s/3 from rfl]

end GeneralMultibrot.ActualMultiStarTrimmedLocalGap
