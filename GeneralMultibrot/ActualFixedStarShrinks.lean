/- Real repelling fixed stars shrink in every degree once the
critical value misses one star. General d preimages are excluded
individually by the genuine inverse branch, not a quadratic sign trick. -/
module
public import GeneralMultibrot.ActualFixedStarInverse
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualPuzzleDomainMapping GeneralMultibrot.ActualCommonYoccozItinerary
open GeneralMultibrot.ActualRelativeFirstKingdom GeneralMultibrot.ActualRepellingFixedStar
open GeneralMultibrot.ActualFixedStarInverse GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.ActualFixedStarShrinks
set_option maxHeartbeats 2000000

lemma disk_schwarz_strict {g:ℂ→ℂ}(hg:DifferentiableOn ℂ g (ball 0 1))
    (hm:MapsTo g (ball 0 1) (ball 0 1))(h0:g 0=0)(hd:‖deriv g 0‖<1)
    {z:ℂ}(hz:z∈ball (0:ℂ) 1)(hz0:z≠0):‖g z‖<‖z‖:=by
  have hm':MapsTo g (ball 0 1) (closedBall (g 0) 1):=fun w hw=>by rw [h0];exact ball_subset_closedBall (hm hw)
  have h1:‖dslope g 0 z‖≤1/1:=Complex.norm_dslope_le_div_of_mapsTo_ball hg hm' hz
  rw [div_one] at h1
  have h2:‖dslope g 0 z‖≠1:=fun h=>by
    obtain ⟨C,hC,h3⟩:=Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hg hm' ⟨z,hz,by rw [h,div_one]⟩
    have h4:deriv g 0=C:=by
      have h5:g=ᶠ[𝓝 0] fun w=>g 0+(w-0) • C:=by filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with w hw using h3 hw
      rw [h5.deriv_eq];simp
    rw [h4,hC,div_one] at hd;exact lt_irrefl _ hd
  have h3:=lt_of_le_of_ne h1 h2
  rw [dslope_of_ne _ hz0,slope_def_field,h0,sub_zero,sub_zero,norm_div,div_lt_one (norm_pos_iff.2 hz0)] at h3
  exact h3

lemma closedStar_inverse_id {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(n:ℕ){G:ℂ→ℂ}
    (hGh:DifferentiableOn ℂ G (fixedStar hd c b R n))
    (hId:∀w∈fixedStar hd c b R (n+1),G (criticalIter d c w)=w)
    {z:ℂ}(hz:z∈closure (fixedStar hd c b R (n+1)))
    (hzF:criticalIter d c z∈fixedStar hd c b R n):G (criticalIter d c z)=z:=by
  have hVo:=(fixedStar_props hd hc hb hR n).2.1
  have hF:Continuous (criticalIter d c):=by
    simpa only [iterate_one] using (show Differentiable ℂ ((criticalIter d c)^[1]) from iterate_holo d c 1).continuous
  have hC:ContinuousAt (G∘criticalIter d c) z:=
    (hGh.continuousOn.continuousAt (hVo.mem_nhds hzF)).comp hF.continuousAt
  letI : NeBot (𝓝[fixedStar hd c b R (n+1)] z):=mem_closure_iff_nhdsWithin_neBot.1 hz
  have hE:(G∘criticalIter d c)=ᶠ[𝓝[fixedStar hd c b R (n+1)] z] id:=
    Eventually.mono self_mem_nhdsWithin (fun w hw=>hId w hw)
  exact tendsto_nhds_unique (hC.tendsto.mono_left nhdsWithin_le_nhds)
    ((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).congr' hE.symm)

/-- The intersection of all genuine closed stars is just the repelling
fixed mark as soon as one misses the critical value. -/
theorem actual_fixedStar_intersection_singleton {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(n:ℕ)
    (hEscape:c∉fixedStar hd c b R n):
    (⋂m:ℕ,closure (fixedStar hd c b R m))={b}:=by
  let Θ:=actualLandedPhases d hd c b
  let F:=criticalIter d c
  let V:=fixedStar hd c b R n
  let E:=⋂m:ℕ,closure (fixedStar hd c b R m)
  obtain ⟨G,hGh,hGI,hGb,hGmap,hId⟩:=actual_fixedStar_inverse hd hc hb hR n hEscape
  have hF:Continuous F:=by
    simpa only [F,iterate_one] using (show Differentiable ℂ ((criticalIter d c)^[1]) from iterate_holo d c 1).continuous
  have hbE:b∈E:=mem_iInter.2 (fun m=>subset_closure (fixedStar_props hd hc hb hR m).1)
  have hFE:MapsTo F E E:=fun z hz=>mem_iInter.2 (fun m=>map_mem_closure hF (mem_iInter.1 hz (m+1)) (fixedStar_map hd hc hb hR m))
  have hEK:E⊆filledJuliaSet d c:=by
    intro z hz
    have hBound(m:ℕ):greenPotential d c z≤R/(d:ℝ)^m:=by
      apply closure_minimal (s:=fixedStar hd c b R m) (t:={w:ℂ|greenPotential d c w≤R/(d:ℝ)^m})
        ?_ (isClosed_le ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)) continuous_const)
        (mem_iInter.1 hz m)
      intro w hw
      have hh:greenPotential d c w<R/(d:ℝ)^m:=(connectedComponentIn_subset (starRegion hd c b R m) b hw).1
      exact hh.le
    have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
    have hT:Tendsto (fun m:ℕ=>R/(d:ℝ)^m) atTop (𝓝 0):=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hdR)
    exact (mem_filledJuliaSet_iff_green hd).2 (le_antisymm (ge_of_tendsto' hT hBound) (greenPotential_nonneg d hd c z))
  have hUniquePre(y:ℂ)(hy:y∈E)(hfy:F y=b):y=b:=by
    have hyF:F y∈V:=hfy.symm ▸ (fixedStar_props hd hc hb hR n).1
    have h:=closedStar_inverse_id hd hc hb hR n hGh hId (mem_iInter.1 hy (n+1)) hyF
    change G (F y)=y at h
    rw [hfy,hGb] at h;exact h.symm
  have hPreAll(k:ℕ):∀y∈E,F^[k] y=b→y=b:=by
    induction k with
    | zero=>intro y hy he;exact he
    | succ k ih=>
      intro y hy he
      rw [iterate_succ_apply'] at he
      exact ih y hy (hUniquePre (F^[k] y) (hFE.iterate k hy) he)
  have hES:E⊆V:=by
    intro z hz
    have hzV: z∈closure V:=mem_iInter.1 hz n
    have hzK:=hEK hz
    have hzHeight:greenPotential d c z<R/(d:ℝ)^n:=by rw [greenPotential_zero_of_mem_filled hd hzK];positivity
    have hFin:(starRemoved hd c b n).Finite:=(pulledPhases_finite hd (actual_fixed_full_portrait_finite hd hc hb)).subset sdiff_subset
    have hL:∀u∈starRemoved hd c b n,∃x:ℂ,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>]0) (𝓝 x):=
      fun u hu=>pulled_initial_portrait_lands hd hc.1 hu.1
    have hRopen:IsOpen (starRegion hd c b R n):=(actual_puzzle_region_open_bounded hd hc.1 hFin (fun _ hu=>hu.1.1) hL (R/(d:ℝ)^n)).1
    have hNotCut:z∉completeRaySet hd c (starRemoved hd c b n):=by
      rintro ⟨u,hu,⟨t,ht,he⟩|hLand⟩
      · exact ray_not_mem_filledJulia hd (globalChart d hd) hc.1 hu.1.1 ht (he.symm ▸ hzK)
      · have he:F^[n] z=b:=tendsto_nhds_unique (image_ray_lands hd (globalChart d hd) hc.1 hu.1.1 n hLand) hu.1.2.2
        have hzb:=hPreAll n z hz he
        exact hu.2 ⟨hu.1.1,hzb ▸ hLand⟩
    have hzR:z∈starRegion hd c b R n:=⟨hzHeight,hNotCut⟩
    obtain ⟨w,hwz,hwV⟩:=mem_closure_iff.1 hzV _ hRopen.connectedComponentIn (mem_connectedComponentIn hzR)
    rw [show V=connectedComponentIn (starRegion hd c b R n) w from connectedComponentIn_eq hwV,←connectedComponentIn_eq hwz]
    exact mem_connectedComponentIn hzR
  obtain ⟨hbV,hVo,hVc,hVb,hVf⟩:=fixedStar_props hd hc hb hR n
  have hVsc:=actual_full_target_simplyConnected hVo hVc hVb hVf ⟨b,hbV⟩
  obtain ⟨A⟩:=actual_disk_coordinates hVo hVsc hVb hbV
  let g:ℂ→ℂ:=A.ψ∘G∘A.φ
  have hg:DifferentiableOn ℂ g (ball 0 1):=A.ψd.comp (hGh.comp A.φd A.φb.mapsTo) (hGmap.comp A.φb.mapsTo)
  have hgMap:MapsTo g (ball 0 1) (ball 0 1):=A.ψb.mapsTo.comp (hGmap.comp A.φb.mapsTo)
  have hg0:g 0=0:=by dsimp [g];rw [A.φ0,hGb,A.ψ0]
  have hFd:HasDerivAt F (cycleMultiplier d c b 1) b:=by
    simpa only [F,orbitPoint,iterate_one] using hasDerivAt_orbitPoint d c b 1
  have hGd:HasDerivAt G (deriv G b) b:=(hGh.differentiableAt (hVo.mem_nhds hbV)).hasDerivAt
  have hD1:cycleMultiplier d c b 1*deriv G b=1:=by
    have hF':HasDerivAt F (cycleMultiplier d c b 1) (G b):=by rw [hGb];exact hFd
    exact (hF'.comp b hGd).unique ((hasDerivAt_id b).congr_of_eventuallyEq
      ((hVo.eventually_mem hbV).mono fun w hw=>hGI w hw))
  have hGD:‖deriv G b‖<1:=by
    have h:=congrArg norm hD1
    rw [norm_mul,norm_one] at h
    have hRep:=hc.2.1 b 1 hb.periodic
    by_contra! hn
    have hle:=le_mul_of_one_le_right (norm_nonneg (cycleMultiplier d c b 1)) hn
    rw [h] at hle
    exact not_lt_of_ge hle hRep
  have hAφ:HasDerivAt A.φ (deriv A.φ 0) 0:=(A.φd.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hAψ:HasDerivAt A.ψ (deriv A.ψ b) b:=(A.ψd.differentiableAt (hVo.mem_nhds hbV)).hasDerivAt
  have hD2:deriv A.ψ b*deriv A.φ 0=1:=by
    have hAψ':HasDerivAt A.ψ (deriv A.ψ b) (A.φ 0):=by rw [A.φ0];exact hAψ
    exact (hAψ'.comp 0 hAφ).unique ((hasDerivAt_id 0).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem (mem_ball_self one_pos)).mono fun w hw=>A.right w hw))
  have hDg:deriv g 0=deriv G b:=by
    have hGd':HasDerivAt G (deriv G b) (A.φ 0):=by rw [A.φ0];exact hGd
    have hAψ':HasDerivAt A.ψ (deriv A.ψ b) (G (A.φ 0)):=by rw [A.φ0,hGb];exact hAψ
    have hD:=hAψ'.comp 0 (hGd'.comp 0 hAφ)
    change deriv g 0=deriv G b
    rw [hD.deriv]
    calc
      _=(deriv A.ψ b*deriv A.φ 0)*deriv G b:=by ring
      _=deriv G b:=by rw [hD2,one_mul]
  have hgD:‖deriv g 0‖<1:=hDg.symm ▸ hGD
  have hEc:IsCompact E:=((fixedStar_props hd hc hb hR 0).2.2.2.1.isCompact_closure).of_isClosed_subset
    (isClosed_iInter fun _=>isClosed_closure) (iInter_subset _ 0)
  obtain ⟨x,hx,hMax⟩:=hEc.exists_isMaxOn ⟨b,hbE⟩ (f:=fun y=>‖A.ψ y‖) (A.ψd.continuousOn.mono hES).norm
  have hFx:=hFE hx
  have hInv:G (F x)=x:=closedStar_inverse_id hd hc hb hR n hGh hId (mem_iInter.1 hx (n+1)) (hES hFx)
  have hFixFx:F x=b:=by
    by_contra hne
    have hψ:A.ψ (F x)≠0:=fun he=>hne (by rw [←A.left (F x) (hES hFx),he,A.φ0])
    have hStrict:=disk_schwarz_strict hg hgMap hg0 hgD (A.ψb.mapsTo (hES hFx)) hψ
    change ‖A.ψ (G (A.φ (A.ψ (F x))))‖<‖A.ψ (F x)‖ at hStrict
    rw [A.left (F x) (hES hFx),hInv] at hStrict
    exact not_lt_of_ge (hMax hFx) hStrict
  have hxEq:x=b:=hUniquePre x hx hFixFx
  change E={b}
  apply subset_antisymm ?_ (singleton_subset_iff.2 hbE)
  intro w hw
  have hh:‖A.ψ w‖≤‖A.ψ x‖:=hMax hw
  rw [hxEq,A.ψ0,norm_zero,norm_le_zero_iff] at hh
  exact mem_singleton_iff.2 (by rw [←A.left w (hES hw),hh,A.φ0])

/-- Eventual uniform shrinking of all genuine closed stars. -/
theorem actual_fixedStar_shrinks {d:ℕ}(hd:2≤d){c b:ℂ}(hc:c∈RepellingInfinite d)
    (hb:ExactPeriodicPoint d c b 1){R:ℝ}(hR:0 < R)(n:ℕ)
    (hEscape:c∉fixedStar hd c b R n){O:Set ℂ}(hO:O∈𝓝 b):
    ∃N:ℕ,∀m≥N,closure (fixedStar hd c b R m)⊆O:=by
  obtain ⟨U,hU,hUo,hbU⟩:=_root_.mem_nhds_iff.1 hO
  have hAnti:Antitone (fun m:ℕ=>closure (fixedStar hd c b R m)):=
    fun _ _ h=>closure_mono (fixedStar_antitone hd hc hb hR h)
  have hComp:∀m:ℕ,IsCompact (closure (fixedStar hd c b R m)):=
    fun m=>(fixedStar_props hd hc hb hR m).2.2.2.1.isCompact_closure
  have hI:(⋂m:ℕ,closure (fixedStar hd c b R m))={b}:=actual_fixedStar_intersection_singleton hd hc hb hR n hEscape
  obtain ⟨N,hN⟩:=exists_subset_nhds_of_isCompact' (V:=fun m=>closure (fixedStar hd c b R m))
    (Antitone.directed_ge hAnti) hComp (fun _=>isClosed_closure)
    (hUo.mem_nhdsSet.2 (by rw [hI];exact singleton_subset_iff.2 hbU))
  exact ⟨N,fun m hm=>(hAnti hm).trans (hN.trans hU)⟩

end GeneralMultibrot.ActualFixedStarShrinks
