/- A genuine nonrepelling cycle forces a positive critical return
in every finite fixed-portrait puzzle. General degree, no assumed LC
or complete finite-star portrait at the tested parameter. -/
module
public import GeneralMultibrot.ActualNonrepellingPuzzleReturn
public import GeneralMultibrot.HyperbolicComponents
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualFinitePuzzleSampleCompleteness GeneralMultibrot.ActualRationalFibers
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.ActualNonrepellingSchwarzOnto
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualLittleFillProperties GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualNonrepellingPuzzleReturn
namespace GeneralMultibrot.ActualMultiNonrepellingPuzzleReturn
set_option maxHeartbeats 2300000

/-- At every actual puzzle depth, a nonrepelling cycle of period p
forces f_c^p(0) to be in the physical central piece. -/
theorem actual_multi_nonrepelling_cycle_critical_return {d p q:ℕ}(hd:2 ≤ d){c z:ℂ}
    (hc:c∈multibrotSet d){Y:ℂ→ℂ}
    {A:Set ℂ}(hA:A.Finite)(hUnit:∀u∈A,‖u‖=1)(hFwd:MapsTo (fun u:ℂ=>u^d) A A)
    (hLand:∀u∈A,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 (Y u)))
    (hPer:∀u∈A,PeriodicPointOfPeriod d c (Y u) q)(hRep:∀u∈A,1<‖cycleMultiplier d c (Y u) q‖)
    {R:ℝ}(hR:0 < R)(hz:PeriodicPointOfPeriod d c z p)(hNon:‖cycleMultiplier d c z p‖ ≤ 1)(N:ℕ):
    criticalOrbit d c p∈piece hd c A R N 0:=by
  let F:=criticalIter d c
  let C:=globalChart d hd
  let P:=piece hd c A R
  have hp:0 < p:=hz.1
  have hzFix:orbitPoint d c z p=z:=hz.2
  have hNe(i:ℕ)(u:ℂ)(hu:u∈A):orbitPoint d c z i≠Y u:=by
    intro he
    have hP:PeriodicPointOfPeriod d c (Y u) p:=he ▸ hz.iterate i
    have hμP:‖cycleMultiplier d c (Y u) p‖ ≤ 1:=by
      rw [←he,cycleMultiplier_periodic_shift hz i];exact hNon
    have hEq:cycleMultiplier d c (Y u) (p*q)=cycleMultiplier d c (Y u) (q*p):=by rw [Nat.mul_comm]
    rw [cycleMultiplier_multiple hP,cycleMultiplier_multiple (hPer u hu)] at hEq
    have hNorm:=congrArg norm hEq
    rw [norm_pow,norm_pow] at hNorm
    have hOne:‖cycleMultiplier d c (Y u) p‖^q ≤ 1:=pow_le_one₀ (norm_nonneg _) hμP
    exact not_le_of_gt (one_lt_pow₀ (hRep u hu) hp.ne') (hNorm ▸ hOne)
  have hZK:z∈filledJuliaSet d c:=periodicPoint_bounded_orbit hz
  have hOrbK(i:ℕ):orbitPoint d c z i∈filledJuliaSet d c:=by
    apply periodicPoint_bounded_orbit (n:=p)
    refine ⟨hp,?_⟩
    rw [←orbitPoint_add,show p+i=i+p by omega,orbitPoint_add,hzFix]
  have hL(u:ℂ)(hu:u∈A):∃v:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 v):=⟨Y u,hLand u hu⟩
  have hLP(n:ℕ)(u:ℂ)(hu:u∈pulledPhases d n A):∃v:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 v):=by
    obtain ⟨v,_,_,hv⟩:=ray_landing_pullback_iterate hd C hc hu.1 n (hLand _ hu.2)
    exact ⟨v,hv⟩
  have hOff(i n:ℕ):orbitPoint d c z i∈puzzleRegion hd c (pulledPhases d n A) (R/(d:ℝ)^n):=by
    refine ⟨?_,?_⟩
    · change greenPotential d c (orbitPoint d c z i) < R/(d:ℝ)^n
      rw [greenPotential_zero_of_mem_filled hd (hOrbK i)]
      positivity
    · rintro ⟨u,hu,⟨t,ht,he⟩|hEnd⟩
      · exact ray_not_mem_filledJulia hd C hc hu.1 ht (he.symm ▸ hOrbK i)
      · have hh:=image_ray_lands hd C hc hu.1 n hEnd
        change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (u^(d^n))) (𝓝[>]0) (𝓝 (orbitPoint d c (orbitPoint d c z i) n)) at hh
        rw [←orbitPoint_add] at hh
        exact hNe (n+i) _ hu.2 (tendsto_nhds_unique hh (hLand _ hu.2))
  have hMono:∀i,Antitone (fun n=>P n (orbitPoint d c z i)):=fun i=>antitone_nat_of_succ_le fun n=>
    connectedComponentIn_mono _ (actual_depth_puzzle_region_nested hd c hFwd hR n)
  have hShift(i:ℕ):orbitPoint d c z (i+p)=orbitPoint d c z i:=by rw [orbitPoint_add,hzFix]
  have hTransport(n k j:ℕ):F^[k] '' P (n+k) (orbitPoint d c z j)=P n (orbitPoint d c z (j+k)):=
    (actual_phase_piece_iterate hd hc hA hL hR hOff n k j).1
  by_contra hNo
  have hAvoid(i n:ℕ)(hn:N+p ≤ n):0∉P n (orbitPoint d c z i):=by
    intro h0
    have h01:=hMono i hn h0
    have h0N:=hMono i (show N ≤ N+p by omega) h01
    have hIm:F^[p] 0∈P N (orbitPoint d c z (i+p)):=hTransport N p i ▸ mem_image_of_mem _ h01
    rw [hShift] at hIm
    have hEq:P N (orbitPoint d c z i)=P N 0:=connectedComponentIn_eq h0N
    rw [hEq] at hIm
    exact hNo hIm
  let U:=P (N+p+p) z
  let V:=P (N+p) z
  have hzU:z∈U:=by simpa [U,P,piece] using mem_connectedComponentIn (hOff 0 (N+p+p))
  have hzV:z∈V:=by simpa [V,P,piece] using mem_connectedComponentIn (hOff 0 (N+p))
  have hUV:U⊆V:=by simpa [U,V,P] using hMono 0 (show N+p ≤ N+p+p by omega)
  have hUo:IsOpen U:=(actual_puzzle_region_open_bounded hd hc (pulledPhases_finite hd hA) (fun u hu=>hu.1) (hLP (N+p+p)) _).1.connectedComponentIn
  obtain ⟨hVopen,hVbound⟩:=actual_puzzle_region_open_bounded hd hc (pulledPhases_finite hd hA) (fun u hu=>hu.1) (hLP (N+p)) (R/(d:ℝ)^(N+p))
  have hVo:IsOpen V:=hVopen.connectedComponentIn
  have hVb:Bornology.IsBounded V:=hVbound.subset (connectedComponentIn_subset _ _)
  have hVfull:IsPreconnected Vᶜ:=actual_puzzle_component_full hd hc (pulledPhases_finite hd hA) (fun u hu=>hu.1) (hLP (N+p)) (by positivity) z
  have hVsc:=actual_full_target_simplyConnected hVo isPreconnected_connectedComponentIn hVb hVfull ⟨z,hzV⟩
  have hBij:BijOn F^[p] U V:=by
    have hB:∀ i < p,0∉P (N+p+p-i) (orbitPoint d c z (0+i)):=fun i hi=>hAvoid (0+i) _ (by omega)
    have h:= (actual_phase_piece_iterate hd hc hA hL hR hOff (N+p) p 0).2 hB
    simpa [P,U,V,hzFix] using h
  have hEq:U=V:=actual_schwarz_onto hUo hVo hVsc hVb (iterate_holo d c p) hBij hUV hzU hzFix
    (by rwa [deriv_iterate_eq_cycleMultiplier])
  have hIm:F^[p] '' U=U:=by rw [hBij.image_eq,←hEq]
  obtain ⟨w,hw,hG⟩:=actual_piece_positive_green hd hc (pulledPhases_finite hd hA) (fun u hu=>hu.1) (hLP (N+p+p)) (by positivity:0 < R/(d:ℝ)^(N+p+p)) (by simpa using hOff 0 (N+p+p))
  have hwU:w∈U:=hw
  have hIt(m:ℕ):(F^[p])^[m] w∈U:=by
    induction m with
    | zero=>exact hwU
    | succ m ih=>rw [iterate_succ_apply',←hIm];exact mem_image_of_mem _ ih
  obtain ⟨m,hm⟩:=pow_unbounded_of_one_lt (R/greenPotential d c w) (by exact_mod_cast (show 1 < d by omega):1<(d:ℝ))
  have hBound:greenPotential d c ((F^[p])^[m] w) < R/(d:ℝ)^(N+p+p):=(connectedComponentIn_subset _ _ (hIt m)).1
  rw [←iterate_mul,greenPotential_iterate d hd] at hBound
  have hdR:1≤(d:ℝ):=by exact_mod_cast (show 1 ≤ d by omega)
  have hPow:(d:ℝ)^m≤(d:ℝ)^(p*m):=pow_le_pow_right₀ hdR (Nat.le_mul_of_pos_left m hp)
  have hRle:R/(d:ℝ)^(N+p+p) ≤ R:=div_le_self hR.le (one_le_pow₀ hdR)
  exact (not_lt_of_ge (((div_lt_iff₀ hG).1 hm).le.trans (mul_le_mul_of_nonneg_right hPow hG.le))) (hBound.trans_le hRle)

end GeneralMultibrot.ActualMultiNonrepellingPuzzleReturn
