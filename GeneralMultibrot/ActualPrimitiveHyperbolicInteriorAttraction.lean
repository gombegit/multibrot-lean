/- Actual hyperbolic filled-interior classification without a general
Fatou-component classification theorem. The compact countable postcritical
closure is obtained from the true attracting critical orbit. SOURCE ONLY. -/
module
public import GeneralMultibrot.FinitePostcriticalDynamics
public import GeneralMultibrot.ParameterFatou
public import Mathlib.Analysis.Normed.Module.Connected
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.LittleCycleNoLimit GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot GeneralMultibrot.RepellingAccessibility
open GeneralMultibrot.RepellingRayStability
namespace GeneralMultibrot.ActualPrimitiveHyperbolicInteriorAttraction
set_option maxHeartbeats 5000000

theorem actual_near_compact_postcritical {d:ℕ}(hd:2≤d){c z:ℂ}
    {B:Set ℂ}(hBc:IsCompact B)(hBconn:IsPreconnected Bᶜ)
    (hpost:∀i,1 ≤ i → criticalOrbit d c i∈B)
    {r:ℝ}(hr:0<r)(hf:ball z r⊆filledJuliaSet d c)
    {U:Set ℂ}(hU:IsOpen U)(hBU:B⊆U):
    ∀ᶠ k:ℕ in atTop,(criticalIter d c)^[k] z∈U:=by
  by_contra h
  have hh:∃ᶠ k:ℕ in atTop,(criticalIter d c)^[k] z∉U:=by
    simpa only[not_eventually] using h
  let R:=1+‖c‖
  have hR:=iterate_filled_norm_bound d hd (hf (mem_ball_self hr))
  have hK:IsCompact (closedBall (0:ℂ) R∩Uᶜ):=
    (isCompact_closedBall 0 R).inter_right hU.isClosed_compl
  obtain ⟨x,hx,hcl⟩:=hK.exists_mapClusterPt_of_frequently (l:=atTop)
    (f:=fun k:ℕ=>(criticalIter d c)^[k] z)
    (hh.mono fun k hk=>⟨mem_closedBall_zero_iff.2 (hR k),hk⟩)
  exact no_limit_outside_postcritical hd hBc hBconn hpost hr hf
    (fun hxB=>hx.2 (hBU hxB)) hcl

/-- Every filled-interior point of the actual unicritical polynomial
with an attracting cycle eventually enters that very attracting
cycle, in a fixed residue modulo its positive period. -/
theorem actual_attracting_all_filled_interior {d p:ℕ}(hd:2≤d){c a:ℂ}
    (hp:PeriodicPointOfPeriod d c a p)(hm:‖cycleMultiplier d c a p‖<1)
    {z:ℂ}(hz:z∈interior (filledJuliaSet d c)):
    ∃N:ℕ,Tendsto (fun n:ℕ=>((criticalIter d c)^[p])^[n]
      ((criticalIter d c)^[N] z)) atTop (𝓝 a):=by
  let F:=criticalIter d c
  have hFc:Continuous F:=by simpa using (differentiable_iterate d c 1).continuous
  obtain ⟨j,hj⟩:=attracting_cycle_attracts_critical hd hp hm
  obtain ⟨r,κ,hr,hκ0,hκ1,hret⟩:=attracting_return_disk hp hm
  let B₀:Set ℂ:=(fun k:Fin j=>criticalOrbit d c k.val) '' univ
  let A:Fin p→Set ℂ:=fun i=>insert (F^[i.val] a)
    (range fun n:ℕ=>criticalOrbit d c (p*n+j+i.val))
  let B:=B₀∪⋃i:Fin p,A i
  have hRes(i:Fin p):Tendsto (fun n:ℕ=>criticalOrbit d c (p*n+j+i.val))
      atTop (𝓝 (F^[i.val] a)):=by
    have hh: Tendsto (fun n:ℕ=>F^[i.val] (criticalOrbit d c (p*n+j)))
      atTop (𝓝 (F^[i.val] a)):=
      (hFc.iterate i.val).continuousAt.tendsto.comp hj
    apply hh.congr
    intro n
    change F^[i.val] (F^[p*n+j] 0)=F^[p*n+j+i.val] 0
    rw[←iterate_add_apply,add_comm i.val]
  have hB₀:B₀.Finite:=finite_univ.image _
  have hBc:IsCompact B:=hB₀.isCompact.union
    (isCompact_iUnion fun i=>(hRes i).isCompact_insert_range)
  have hBcount:B.Countable:=hB₀.countable.union
    (countable_iUnion fun i=>(countable_range _).insert _)
  have hBconn:IsPreconnected Bᶜ:=
    (Set.Countable.isPathConnected_compl_of_one_lt_rank
      (by simp[Complex.rank_real_complex]) hBcount).isConnected.isPreconnected
  have hpost:∀k:ℕ,criticalOrbit d c k∈B:=by
    intro k
    by_cases hk:k<j
    · exact Or.inl ⟨⟨k,hk⟩,mem_univ _,rfl⟩
    · let i:Fin p:=⟨(k-j)%p,Nat.mod_lt _ hp.1⟩
      have he:p*((k-j)/p)+j+i.val=k:=by
        dsimp[i]
        have hmod:=Nat.mod_add_div (k-j) p
        omega
      exact Or.inr (mem_iUnion.2 ⟨i,Or.inr ⟨(k-j)/p,congrArg (criticalOrbit d c) he⟩⟩)
  let U:Set ℂ:=⋃n:ℕ,F^[n] ⁻¹' ball a r
  have hU:IsOpen U:=isOpen_iUnion fun n=>isOpen_ball.preimage (hFc.iterate n)
  have hOrbitU(k:ℕ):criticalOrbit d c k∈U:=by
    obtain ⟨N,hN⟩:=eventually_atTop.1 (hj.eventually_mem (ball_mem_nhds _ hr))
    let n:=max N k
    have hn:k≤p*n+j:=((le_max_right N k).trans (Nat.le_mul_of_pos_left n hp.1)).trans (Nat.le_add_right _ _)
    have hclose:=hN n (le_max_left N k)
    apply mem_iUnion.2
    refine ⟨p*n+j-k,?_⟩
    change F^[p*n+j-k] (F^[k] 0)∈ball a r
    rw[←iterate_add_apply,Nat.sub_add_cancel hn]
    exact hclose
  have hCycleU(i:Fin p):F^[i.val] a∈U:=by
    apply mem_iUnion.2
    refine ⟨p-i.val,?_⟩
    change F^[p-i.val] (F^[i.val] a)∈ball a r
    rw[←iterate_add_apply,Nat.sub_add_cancel i.isLt.le]
    change orbitPoint d c a p∈ball a r
    rw[hp.2]
    exact mem_ball_self hr
  have hBU:B⊆U:=by
    intro w hw
    rcases hw with hw|hw
    · obtain ⟨i,_,rfl⟩:=hw
      exact hOrbitU i.val
    · obtain ⟨i,hi⟩:=mem_iUnion.1 hw
      rcases hi with hi|hi
      · rw[hi];exact hCycleU i
      · obtain ⟨n,rfl⟩:=hi
        exact hOrbitU _
  obtain ⟨s,hs,hsF⟩:=Metric.isOpen_iff.1 isOpen_interior z hz
  obtain ⟨N,hN⟩:=(actual_near_compact_postcritical hd hBc hBconn
    (fun k _=>hpost k) hs (hsF.trans interior_subset) hU hBU).exists
  obtain ⟨m,hm⟩:=mem_iUnion.1 hN
  have hEntry:F^[m+N] z∈ball a r:=by
    rw[iterate_add_apply]
    exact hm
  refine ⟨m+N,?_⟩
  rw[tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _=>norm_nonneg _) (hret _ hEntry)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1).mul_const ‖F^[m+N] z-a‖)

end GeneralMultibrot.ActualPrimitiveHyperbolicInteriorAttraction
