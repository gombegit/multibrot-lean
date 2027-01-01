/- Original-plane rigidity from a full compact true cycle seed.
Unlike a punctured invariant-set argument, this allows noncontact
preimages of the contact itself. Pointwise equality propagates on
the full phases; the local postcritical germs propagate separately.
At the critical phase, compact-continuum boundary bumping to tiny
nonzero circles fixes the one common local root choice. -/
module
public import GeneralMultibrot.ActualAKLSPuncturedRaySeed
public import GeneralMultibrot.WholeCopy

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualAKLSNormalizedPolynomialLift GeneralMultibrot.ActualRelativePostcriticalIsotopy
open GeneralMultibrot.ActualAKLSNoPeriodicFatou GeneralMultibrot.RigidityExteriorNormalization
open GeneralMultibrot.RigidityCompactness GeneralMultibrot.ActualAKLSLocalQCGlobal
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualAKLSPeriodicRaySeedPullback
namespace GeneralMultibrot.ActualAKLSMarkedCyclePullbackRigidity
set_option maxHeartbeats 6000000

theorem actual_bump_tiny_nonzero {K:Set ℂ}(hK:IsCompact K)(hConn:IsPreconnected K)
    (h0:(0:ℂ)∈K){z:ℂ}(hz:z∈K)(hz0:z≠0){r:ℝ}(hr:0<r):
    ∃S⊆K,IsPreconnected S∧z∈S∧(0:ℂ)∉S∧∃w∈S,w∈ball (0:ℂ) r:=by
  let ε:=min r ‖z‖/2
  have hε:0<ε:=half_pos (lt_min hr (norm_pos_iff.2 hz0))
  have hεr:ε<r:=by dsimp [ε];linarith [min_le_left r ‖z‖]
  have hεz:ε≤‖z‖:=by dsimp [ε];linarith [min_le_right r ‖z‖,norm_nonneg z]
  obtain ⟨S,hS,_,hSc,hSz,hLe,w,hw,hW⟩:=WholeCopy.bump hK hConn (u:=fun v:ℂ=>-‖v‖)
    (continuous_norm.neg.continuousOn) hz h0 (ρ:=-ε) (neg_le_neg hεz) (by simp;linarith)
  have hS0:(0:ℂ)∉S:=by intro he;have hh:=hLe 0 he;simp at hh;linarith
  have hN:‖w‖=ε:=neg_injective hW
  exact ⟨S,hS,hSc,hSz,hS0,w,hw,mem_ball_zero_iff.2 (hN ▸ hεr)⟩

theorem actual_cycle_seed_lift_equality {d:ℕ}(hd:2≤d){a b:ℂ}
    {ι:Type*}(K:ι→Set ℂ)(x:ι→ℂ)
    (hK:∀i,IsCompact (K i))(hConn:∀i,IsPreconnected (K i))
    (hx:∀i,x i∈K i)(hx0:∀i,x i≠0)
    {H₀ H J:ℂ→ℂ}
    (h₀:Continuous H₀)(hH:Injective H)(hHC:Continuous H)(hJ:Continuous J)
    (h₀0:H₀ 0=0)(hJ0:J 0=0)(hV:H a=b)
    (hU0:(0:ℂ)∈⋃i,K i)
    (hMap:MapsTo (criticalIter d a) (⋃i,K i) (⋃i,K i))
    (hConj:∀z∈⋃i,K i,criticalIter d b (H₀ z)=H₀ (criticalIter d a z))
    (hEq:EqOn H H₀ (⋃i,K i))
    (hLift:∀z:ℂ,criticalIter d b (J z)=H (criticalIter d a z))
    (hX:∀i,J (x i)=H₀ (x i))
    (hRootNear:∀ᶠ z in 𝓝 (0:ℂ),criticalIter d b (H₀ z)=H (criticalIter d a z)):
    EqOn J H₀ (⋃i,K i)∧J=ᶠ[𝓝 (0:ℂ)]H₀:=by
  let U:=⋃i,K i
  have hOff(z:ℂ)(hz:z≠0):H (criticalIter d a z)≠b:=by
    intro he
    have hE:=hH (he.trans hV.symm)
    have hPow:z^d=0:=by simpa [criticalIter] using hE
    exact hz ((pow_eq_zero_iff (by omega:d≠0)).1 hPow)
  have hRoot(z:ℂ)(hz:z∈U):criticalIter d b (H₀ z)=H (criticalIter d a z):=
    (hConj z hz).trans (hEq (hMap hz)).symm
  have hCompare(S:Set ℂ)(hS:IsPreconnected S)(hS0: (0:ℂ)∉S)
      (hRootS:∀z∈S,criticalIter d b (H₀ z)=H (criticalIter d a z))
      {w:ℂ}(hw:w∈S)(he:J w=H₀ w):
      EqOn J H₀ S:=by
    exact moving_parameter_roots_eqOn (show 0<d by omega) hS
      (c:=fun _=>b) (g:=fun z=>H (criticalIter d a z)) hJ.continuousOn h₀.continuousOn
      (fun z _=>hLift z) hRootS (fun z hz=>hOff z (fun h=>hS0 (h ▸ hz))) hw he
  obtain ⟨r,hr,hrC⟩:=Metric.mem_nhds_iff.1 hRootNear
  let B:=ball (0:ℂ) r\({0}:Set ℂ)
  have hB:IsPreconnected B:=TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
    (E:=ℂ) (by rw [Complex.rank_real_complex];norm_num) isOpen_ball isPreconnected_ball
      isClosed_singleton Set.subsingleton_singleton.isDiscrete
  have hB0:(0:ℂ)∉B:=fun hz=>hz.2 rfl
  obtain ⟨i,hi⟩:=mem_iUnion.1 hU0
  obtain ⟨S,hS,hSc,hSx,hS0,w,hw,hwB⟩:=actual_bump_tiny_nonzero (hK i) (hConn i) hi (hx i) (hx0 i) hr
  have hEqS:=hCompare S hSc hS0 (fun z hz=>hRoot z (mem_iUnion.2 ⟨i,hS hz⟩)) hSx (hX i)
  have hw0:w≠0:=fun he=>hS0 (he ▸ hw)
  have hEqB:=hCompare B hB hB0 (fun z hz=>hrC hz.1) ⟨hwB,hw0⟩ (hEqS hw)
  have hNear:J=ᶠ[𝓝 (0:ℂ)]H₀:=Filter.eventually_of_mem (ball_mem_nhds _ hr) (by
    intro z hz
    by_cases he:z=0
    · rw [he,hJ0,h₀0]
    · exact hEqB ⟨hz,he⟩)
  refine ⟨?_,hNear⟩
  intro z hz
  obtain ⟨j,hj⟩:=mem_iUnion.1 hz
  by_cases hz0:z=0
  · rw [hz0,hJ0,h₀0]
  by_cases h0j:(0:ℂ)∈K j
  · obtain ⟨S,hS,hSc,hSz,hS0,w,hw,hwB⟩:=actual_bump_tiny_nonzero (hK j) (hConn j) h0j hj hz0 hr
    exact hCompare S hSc hS0 (fun p hp=>hRoot p (mem_iUnion.2 ⟨j,hS hp⟩)) hw
      (hEqB ⟨hwB,fun he=>hS0 (he ▸ hw)⟩) hSz
  · exact hCompare (K j) (hConn j) h0j (fun p hp=>hRoot p (mem_iUnion.2 ⟨j,hp⟩)) (hx j) (hX j) hj

theorem actual_lift_germ_at_nonzero {d:ℕ}(hd:2≤d){a b z:ℂ}
    (hz:z≠0){H₀ H J:ℂ→ℂ}(h₀:Continuous H₀)(hH:Injective H)(hJ:Continuous J)(hV:H a=b)
    (hLift:∀w:ℂ,criticalIter d b (J w)=H (criticalIter d a w))
    (hRoot:∀ᶠ w in 𝓝 z,criticalIter d b (H₀ w)=H (criticalIter d a w))
    (he:J z=H₀ z):J=ᶠ[𝓝 z]H₀:=by
  obtain ⟨r,hr,hrEq⟩:=Metric.mem_nhds_iff.1 hRoot
  let s:=min r ‖z‖/2
  have hs:0<s:=half_pos (lt_min hr (norm_pos_iff.2 hz))
  have hsR:s≤r:=by dsimp [s];linarith [min_le_left r ‖z‖]
  have hsN:s<‖z‖:=by dsimp [s];linarith [min_le_right r ‖z‖,norm_pos_iff.2 hz]
  have hOff(w:ℂ)(hw:w∈ball z s):H (criticalIter d a w)≠b:=by
    intro hh
    have h:=hH (hh.trans hV.symm)
    have hPow:w^d=0:=by simpa [criticalIter] using h
    have hw0:w=0:=(pow_eq_zero_iff (by omega:d≠0)).1 hPow
    subst w
    rw [mem_ball,dist_zero_left] at hw
    exact hsN.not_ge hw.le
  have h:=moving_parameter_roots_eqOn (show 0<d by omega) (isPreconnected_ball (x:=z) (r:=s))
    (c:=fun _=>b) (g:=fun w=>H (criticalIter d a w)) hJ.continuousOn h₀.continuousOn
    (fun w _=>hLift w) (fun w hw=>hrEq (ball_subset_ball hsR hw)) hOff (mem_ball_self hs) he
  exact Filter.eventually_of_mem (ball_mem_nhds _ hs) h

theorem actual_original_boundary_rigidity_of_full_marked_cycle {d:ℕ}(hd:2≤d){a b:ℂ}
    (ha:a∈RepellingInfinite d)(hb:b∈multibrotSet d)
    (haB:a∈frontier (multibrotSet d))
    {ι:Type*}(K:ι→Set ℂ)(x:ι→ℂ)(u:ι→ℂ)
    (hK:∀i,IsCompact (K i))(hConn:∀i,IsPreconnected (K i))
    (hx:∀i,x i∈K i)(hx0:∀i,x i≠0)
    (hOrbit:∀j,criticalOrbit d a j∈⋃i,K i)
    (hMap:MapsTo (criticalIter d a) (⋃i,K i) (⋃i,K i))
    {Θ:Set ℂ}(hΘ:∀v∈Θ,‖v‖=1)(hPow:∀v∈Θ,v^d∈Θ)(hu:∀i,u i∈Θ)
    {H₀:ℂ→ℂ}{β₀:NoWanderingDomains.BeltramiCoeff}
    (h₀:NoWanderingDomains.IsQCAnalytic H₀ β₀)(h₀0:H₀ 0=0)(hVal:H₀ a=b)
    (hLand:∀i,Tendsto (actualRay d hd a (u i)) (𝓝[>]0) (𝓝 (x i)))
    (hLand':∀i,Tendsto (actualRay d hd b (u i)) (𝓝[>]0) (𝓝 (H₀ (x i))))
    (hMarks:RayMarks d hd a b Θ H₀)
    (hConj:∀z∈⋃i,K i,criticalIter d b (H₀ z)=H₀ (criticalIter d a z))
    (hPost:∀j:ℕ,(fun z=>criticalIter d b (H₀ z))=ᶠ[𝓝 (criticalOrbit d a j)]
      (fun z=>H₀ (criticalIter d a z)))
    {s:ℝ}(hs:0<s)(hExt:ExteriorMark d hd a b s H₀):a=b:=by
  let τ(i:ℕ):ℝ:=s/(d:ℝ)^i
  have hdR:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hτpos(i:ℕ):0<τ i:=div_pos hs (pow_pos hdR _)
  have hτS(i:ℕ):τ (i+1)=τ i/(d:ℝ):=by simp [τ,pow_succ,div_div]
  have haK:a∈⋃i,K i:=by simpa [criticalOrbit_one_of_pos (by omega:0<d)] using hOrbit 1
  have h0K:(0:ℂ)∈⋃i,K i:=by simpa [criticalOrbit] using hOrbit 0
  have hAll(i:ℕ):∃H:ℂ→ℂ,∃B:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H B∧B.K≤β₀.K∧
      RayMarks d hd a b Θ H∧ExteriorMark d hd a b (τ i) H∧
      EqOn H H₀ (⋃j,K j)∧∀j:ℕ,H=ᶠ[𝓝 (criticalOrbit d a j)]H₀:=by
    induction i with
    | zero=>
      refine ⟨H₀,β₀,h₀,le_rfl,hMarks,?_,fun _ _=>rfl,fun _=>Filter.EventuallyEq.rfl⟩
      simpa [τ] using hExt
    | succ i ih=>
      obtain ⟨H,B,hH,hBK,hM,hE,hEq,hGerm⟩:=ih
      have hHV:H a=b:=(hEq haK).trans hVal
      obtain ⟨J,D,hJ,hDK,hJ0,hLift,hJE⟩:=actual_normalized_polynomial_QC_lift hd ha.1 hb (hτpos i) hH hHV hE
      have hJM:RayMarks d hd a b Θ J:=actual_ray_marks_of_normalized_lift hd ha.1 hb hΘ hPow
        hJ.1.1.continuous (div_pos (hτpos i) hdR) hJE hLift hM
      have hX(j:ι):J (x j)=H₀ (x j):=actual_ray_mark_landing hd hJ.1.1.continuous (hJM _ (hu j)) (hLand j) (hLand' j)
      have hRoot(j:ℕ):∀ᶠ z in 𝓝 (criticalOrbit d a j),
          criticalIter d b (H₀ z)=H (criticalIter d a z):=by
        have hT:Tendsto (criticalIter d a) (𝓝 (criticalOrbit d a j)) (𝓝 (criticalOrbit d a (j+1))):=by
          rw [show criticalOrbit d a (j+1)=criticalIter d a (criticalOrbit d a j) from criticalOrbit_succ d a j]
          exact (show Continuous (criticalIter d a) by fun_prop [criticalIter]).continuousAt.tendsto
        exact (hPost j).trans ((hGerm (j+1)).comp_tendsto hT).symm
      have hRoot0:∀ᶠ z in 𝓝 (0:ℂ),criticalIter d b (H₀ z)=H (criticalIter d a z):=by
        simpa [criticalOrbit] using hRoot 0
      obtain ⟨hJfull,hJnear0⟩:=actual_cycle_seed_lift_equality hd K x hK hConn hx hx0
        h₀.1.1.continuous hH.1.1.injective hH.1.1.continuous hJ.1.1.continuous h₀0 hJ0 hHV h0K hMap hConj hEq hLift hX hRoot0
      have hJG(j:ℕ):J=ᶠ[𝓝 (criticalOrbit d a j)]H₀:=by
        by_cases he:criticalOrbit d a j=0
        · rw [he];exact hJnear0
        · exact actual_lift_germ_at_nonzero hd he h₀.1.1.continuous hH.1.1.injective hJ.1.1.continuous hHV hLift (hRoot j) (hJfull (hOrbit j))
      exact ⟨J,D,hJ,hDK.trans hBK,hJM,(hτS i).symm ▸ hJE,hJfull,hJG⟩
  choose H B hH hBK hHM hHE hHF hHG using hAll
  have hQC(i:ℕ):NoWanderingDomains.IsQCGeometric (H i) β₀.K:=
    NoWanderingDomains.isQCGeometric_of_isQCAnalytic β₀.one_le_K (normInf_bound_of_K_le β₀.one_le_K (hBK i)) (hH i)
  have hd1:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hτlim:Tendsto τ atTop (𝓝 0):=by
    have hP:=tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hdR.le) ((inv_lt_one₀ hdR).2 hd1)
    have hM:=hP.const_mul s
    rw [mul_zero] at hM
    refine hM.congr ?_
    intro i
    dsimp [τ]
    rw [inv_pow,div_eq_mul_inv]
  obtain ⟨hBi,hBh,hBn,hBc⟩:=actual_exterior_conjugacy d hd ha.1 hb
  exact boundary_rigidity_from_finite_comparisons d hd haB
    (actual_repellingInfinite_boundary_no_interior hd ha haB) hQC hBi hBh hBn hBc
    (fun i z hz=>exterior_mark_actual_eq hd ha.1 hb (hτpos i).le (hHE i) hz) hτlim

end GeneralMultibrot.ActualAKLSMarkedCyclePullbackRigidity
