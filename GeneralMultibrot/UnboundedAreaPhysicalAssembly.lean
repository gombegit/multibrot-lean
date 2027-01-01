/- The actual all-degree AreaMap of a satellite component, using the
literal closed critical-value disk, its uniquely selected old mark,
and actual Koenigs charts. Joint parameter continuity and disjoint
phase dynamics come from the physical polynomial. -/
module
public import GeneralMultibrot.UnboundedAreaBoundarySelection
public import GeneralMultibrot.UnboundedAreaModelRational
public import GeneralMultibrot.UnboundedAreaActualAssembly
public import GeneralMultibrot.UnboundedAreaBetaDefect
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnboundedAreaPhysicalClosedFamily GeneralMultibrot.UnboundedAreaBoundarySelection
open GeneralMultibrot.UnboundedAreaActualBlaschkeBound GeneralMultibrot.UnboundedAreaModelRational
open GeneralMultibrot.UnboundedAreaBoundaryModel GeneralMultibrot.UnboundedAreaActualTrap
open GeneralMultibrot.UnboundedAreaActualAssembly GeneralMultibrot.UnboundedAreaLog GeneralMultibrot.UnboundedAreaBetaDefect
open GeneralMultibrot.CriticalValueBlaschkeMotion GeneralMultibrot.MultiplierDiskBasinFamily
open GeneralMultibrot.ActualMotionQuasisymmetry GeneralMultibrot.AttractingBasinImmediate
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.CenterBasinChart GeneralMultibrot.ActualBasinBlaschke
open GeneralMultibrot.ActualLogRayDepth GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.UnboundedSiblingBlaschkePolynomials GeneralMultibrot.LittleCycleDynamics
namespace GeneralMultibrot.UnboundedAreaPhysicalAssembly
set_option maxHeartbeats 3000000

theorem actual_areaMap_from_physical_component {d p k:ℕ}(hd:2≤d)(hp:0<p)(hk:2≤k){c:ℂ}
    (hc:c∈attractingPeriodLocus d (p*k))(A:HyperbolicMultiplierChart d (p*k) c)
    {W:ℂ→ℂ}(hW:AnalyticOnNhd ℂ W (ball 0 1))
    (hPer:∀μ∈ball (0:ℂ) 1,ExactPeriodicPoint d (A.ψ μ) (W μ) p)
    (hRep:∀μ∈ball (0:ℂ) 1,1<‖cycleMultiplier d (A.ψ μ) (W μ) p‖)
    (hFront:W 0∈frontier (fatouComponent d A.center A.center))
    {u:ℂ}(hu:‖u‖=1)
    (hRay0:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) A.center u) (𝓝[>] (0:ℝ)) (𝓝 (W 0)))
    (hRay:∀μ∈ball (0:ℂ) 1,Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) (A.ψ μ) u) (𝓝[>] (0:ℝ)) (𝓝 (W μ))):
    1≤betaBound d∧∃ β:ℂ→ℝ,∃ E:ℂ→ℂ→ℂ,
      AreaMap k (fun μ=>cycleMultiplier d (A.ψ μ) (W μ) p) β E∧
      ∀μ∈ball (0:ℂ) 1,β μ≤betaBound d/(1-‖μ‖):=by
  classical
  let n:=p*k
  have hn:0<n:=Nat.mul_pos hp (by omega)
  have hn2:1<n:=by
    have hpk : k≤p*k := calc
      k = 1*k := by simp
      _ ≤ p*k := Nat.mul_le_mul_right k (by omega)
    dsimp [n]; omega
  obtain ⟨F⟩:=exists_parameter_family hd hc
  obtain ⟨B,hB,hJoint,M,hRayM,hDom,hMoved⟩:=actual_critical_value_closed_family hd hn2 A F
  have hWc:Continuous (fun μ:D=>W μ):=hW.continuousOn.domRestrict
  have hBoundary:∀μ:D,W μ∈frontier (fatouComponent d (parameter A μ) (parameter A μ)):=
    actual_ray_motion_boundary hd A M hRayM hDom hFront hu hRay0 (fun μ=>hRay μ μ.2)
  obtain ⟨ω,hω,hωL⟩:=actual_moving_boundary_selection A F B hB hJoint hWc hBoundary
  let O:ℂ→ℂ:=fun μ=>if h:μ∈D then ω ⟨μ,h⟩ else 0
  have hO(μ:ℂ)(hμ:μ∈D):O μ=ω ⟨μ,hμ⟩:=by
    dsimp only [O]
    exact dif_pos hμ
  have hOC:ContinuousOn O D:=by
    rw [continuousOn_iff_continuous_restrict]
    exact hω.congr (fun μ=> (hO μ μ.2).symm)
  let U:=pullScalar A F.u
  let V:=pullScalar A F.v
  let X:=pullScalar A F.χ
  let Bl:=Rot d U V X O
  let β:=fun μ=>(ExpDer d U V X O μ).re
  -- The actual open return agrees with the rational formula; its
  -- closed equality follows by radial density. In particular O is
  -- a genuine fixed boundary phase of the old point.
  have hData(μ:ℂ)(hμ:μ∈D):
      ‖U μ‖<1∧‖V μ‖<1∧‖X μ‖=1∧-V μ=X μ*(-U μ)^d∧‖O μ‖=1∧
      actualB d (U μ) (V μ) (X μ) (O μ)=O μ:=by
    let s:D:=⟨μ,hμ⟩
    let t:=parameter A s
    obtain ⟨hu,hv,hχ,hvEq,hCrit,hV,hRet⟩:=F.data t
    have hNormO:‖O μ‖=1:=by rw [hO μ hμ];exact (hωL s).1
    have hEqO:(B s).Ψ (O μ)=W μ:=by rw [hO μ hμ];exact (hωL s).2
    have hU:U μ=F.u t:=pullScalar_of_mem A F.u hμ
    have hV':V μ=F.v t:=pullScalar_of_mem A F.v hμ
    have hX:X μ=F.χ t:=pullScalar_of_mem A F.χ hμ
    refine ⟨hU.symm ▸ hu,hV'.symm ▸ hv,hX.symm ▸ hχ,?_,hNormO,?_⟩
    · rw [hU,hV',hX];exact hV
    let b:=actualB d (U μ) (V μ) (X μ)
    have hBmaps:MapsTo b (ball (0:ℂ) 1) (ball 0 1):=by
      dsimp[b];rw [hU,hV',hX];exact actualB_maps hu hv hχ (by omega)
    have hBcircle(z:ℂ)(hz:‖z‖=1):‖b z‖=1:=by
      dsimp [b,actualB];rw [hU,hV',hX]
      exact moebius_circle_norm (by simpa using hv) (by rw [norm_mul,hχ,one_mul,norm_pow,moebius_circle_norm hu hz,one_pow])
    have hBclosed:MapsTo b (closedBall (0:ℂ) 1) (closedBall 0 1):=by
      intro z hz
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hz) with h|h
      · exact ball_subset_closedBall (hBmaps (mem_ball_zero_iff.2 h))
      · exact mem_closedBall_zero_iff.2 (hBcircle z h).le
    have hBcont:ContinuousOn b (closedBall (0:ℂ) 1):=fun z hz=>
      (actualB_analytic_closed (hU.symm ▸ hu) (hV'.symm ▸ hv) (hX.symm ▸ hχ) (mem_closedBall_zero_iff.1 hz)).continuousAt.continuousWithinAt
    have hFM:MapsTo (criticalIter d t)^[n] (fatouComponent d t t) (fatouComponent d t t):=by
      obtain ⟨_,_,_,_,_,hImg,_⟩:=actual_attracting_criticalValue_period hd (F.a_spec t).2.1 (F.a_spec t).2.2
      exact fun w hw=> hImg ▸ mem_image_of_mem _ hw
    have hConj(z:ℂ)(hz:z∈ball (0:ℂ) 1):(criticalIter d t)^[n] ((B s).Ψ z)=(B s).Ψ (b z):=by
      rw [(B s).eqOpen hz,(B s).eqOpen (hBmaps hz)]
      change (criticalIter d t)^[n] ((B s).toBasinDisc.ψ z)=(B s).toBasinDisc.ψ (b z)
      rw [hB s]
      have he:(F.G t).φ ((criticalIter d t)^[n] ((F.G t).ψ z))=b z:=by
        dsimp[b,actualB];rw [hU,hV',hX];exact hRet z hz
      rw [←he,(F.G t).inv.2 (hFM ((F.G t).ψbij.mapsTo hz))]
    have hCl:EqOn (fun z=>(criticalIter d t)^[n] ((B s).Ψ z)) (fun z=>(B s).Ψ (b z)) (closedBall (0:ℂ) 1):=
      (show EqOn _ _ (ball (0:ℂ) 1) from fun z hz=>hConj z hz).of_subset_closure
        ((iterate_holo d t n).continuous.comp_continuousOn (B s).cont)
        ((B s).cont.comp hBcont hBclosed) ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
    have hOcl:O μ∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 hNormO.le
    have hOld:(criticalIter d t)^[n] (W μ)=W μ:=
      (show IsPeriodicPt (criticalIter d t) p (W μ) from (hPer μ hμ).periodic.2).mul_const k
    have hEq: (B s).Ψ (b (O μ))=(B s).Ψ (O μ):=by
      have hEqn := hCl hOcl
      change (criticalIter d t)^[n] ((B s).Ψ (O μ))=(B s).Ψ (b (O μ)) at hEqn
      rw [hEqO,hOld] at hEqn
      rw [hEqO]
      exact hEqn.symm
    exact (B s).bij.injOn (hBclosed hOcl) hOcl hEq
  obtain ⟨hModel,hβ⟩:=actual_normalized_rational_model hd
    (pullScalar_continuousOn A (F.u_continuous hd)) (pullScalar_continuousOn A (F.v_continuous hd))
    (pullScalar_continuousOn A (F.χ_continuous hd)) hOC hData
  let Φ:ℂ→ℂ→ℂ:=fun μ z=>if h:μ∈D then (B ⟨μ,h⟩).Ψ (O μ*z) else 0
  have hΦeq(μ:ℂ)(hμ:μ∈D)(z:ℂ):Φ μ z=(B ⟨μ,hμ⟩).Ψ (O μ*z):=by
    dsimp only [Φ]
    exact dif_pos hμ
  have hIn(μ:ℂ)(hμ:μ∈D):MapsTo (fun z:ℂ=>O μ*z) (ball 0 1) (ball 0 1):=by
    intro z hz;rw [mem_ball_zero_iff,norm_mul,(hData μ hμ).2.2.2.2.1,one_mul];exact mem_ball_zero_iff.1 hz
  have hInCl(μ:ℂ)(hμ:μ∈D):MapsTo (fun z:ℂ=>O μ*z) (closedBall 0 1) (closedBall 0 1):=by
    intro z hz;rw [mem_closedBall_zero_iff,norm_mul,(hData μ hμ).2.2.2.2.1,one_mul];exact mem_closedBall_zero_iff.1 hz
  have hΦc(μ:ℂ)(hμ:μ∈D):ContinuousOn (Φ μ) (closedBall 0 1):=
    (((B ⟨μ,hμ⟩).cont.comp (by fun_prop) (hInCl μ hμ))).congr (fun z _=>hΦeq μ hμ z)
  have hΦ1(μ:ℂ)(hμ:μ∈D):Φ μ 1=W μ:=by rw [hΦeq μ hμ,mul_one,hO μ hμ];exact (hωL ⟨μ,hμ⟩).2
  have hΦJ:ContinuousOn (fun p:ℂ × ℂ=>Φ p.1 p.2) (ball 0 1×ˢball 0 1):=by
    rw [continuousOn_iff_continuous_restrict]
    let T:ball (0:ℂ) 1×ˢball (0:ℂ) 1→D×closedBall (0:ℂ) 1:=fun x=>
      (⟨x.1.1,x.2.1⟩,⟨O x.1.1*x.1.2,hInCl _ x.2.1 (ball_subset_closedBall x.2.2)⟩)
    have hT:Continuous T:=by
      apply Continuous.prodMk
      · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
      · have hC:Continuous (fun x:ball (0:ℂ) 1×ˢball (0:ℂ) 1=>O x.1.1):=
          hω.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)|>.congr (fun x=>(hO _ x.2.1).symm)
        exact (hC.mul (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    exact (hJoint.comp hT).congr (fun x=>(hΦeq _ x.2.1 _).symm)
  have hBas(μ:ℂ)(hμ:μ∈D):BasinData d n (A.ψ μ) (Bl μ) (Φ μ):=by
    let s:D:=⟨μ,hμ⟩
    let t:=parameter A s
    have hO0:O μ≠0:=norm_ne_zero_iff.1 (by rw [(hData μ hμ).2.2.2.2.1];norm_num)
    have hOpen(z:ℂ)(hz:z∈ball (0:ℂ) 1):Φ μ z=(F.G t).ψ (O μ*z):=by
      rw [hΦeq μ hμ,(B s).eqOpen (hIn μ hμ hz)]
      change (B s).toBasinDisc.ψ _=_
      rw [hB s]
    have hMulIn(z:ℂ)(hz:z∈ball (0:ℂ) 1):O μ*z∈ball (0:ℂ) 1:=hIn μ hμ hz
    obtain ⟨_,_,_,_,hTI,hImg,hMin⟩:=actual_attracting_criticalValue_period hd (F.a_spec t).2.1 (F.a_spec t).2.2
    have hFM:MapsTo (criticalIter d t)^[n] (fatouComponent d t t) (fatouComponent d t t):=
      fun z hz=>hImg ▸ mem_image_of_mem _ hz
    have hU:U μ=F.u t:=pullScalar_of_mem A F.u hμ
    have hV:V μ=F.v t:=pullScalar_of_mem A F.v hμ
    have hX:X μ=F.χ t:=pullScalar_of_mem A F.χ hμ
    refine ⟨((F.G t).ψholo.comp (by fun_prop) (hIn μ hμ)).congr (fun z hz=>hOpen z hz),?_,?_,?_⟩
    · intro u hu v hv he
      rw [hOpen u hu,hOpen v hv] at he
      exact mul_left_cancel₀ hO0 ((F.G t).ψbij.injOn (hMulIn _ hu) (hMulIn _ hv) he)
    · intro z hz
      rw [hOpen z hz,hOpen (Bl μ z) (hModel.maps μ hμ z hz)]
      have hEq:O μ*Bl μ z=actualB d (U μ) (V μ) (X μ) (O μ*z):=by dsimp[Bl,Rot];rw [←mul_assoc,mul_inv_cancel₀ hO0,one_mul]
      rw [hEq]
      have hRel:(F.G t).φ ((criticalIter d t)^[n] ((F.G t).ψ (O μ*z)))=actualB d (U μ) (V μ) (X μ) (O μ*z):=by
        rw [hU,hV,hX];exact (F.data t).2.2.2.2.2.2 _ (hMulIn z hz)
      rw [←hRel,(F.G t).inv.2 (hFM ((F.G t).ψbij.mapsTo (hMulIn z hz)))]
      rfl
    · intro j hj hjn z hz
      rintro ⟨v,hv,he⟩
      have hZ:(Φ μ z)∈fatouComponent d t t:=by rw [hOpen z hz];exact (F.G t).ψbij.mapsTo (hMulIn z hz)
      have hV:(Φ μ v)∈fatouComponent d t t:=by rw [hOpen v hv];exact (F.G t).ψbij.mapsTo (hMulIn v hv)
      have hZ':(criticalIter d t)^[j] (Φ μ z)∈(criticalIter d t)^[j] '' fatouComponent d t t:=mem_image_of_mem _ hZ
      rw [iterate_image_fatouComponent hd hTI] at hZ'
      have hE:fatouComponent d t ((criticalIter d t)^[j] t)=fatouComponent d t t:=by
        exact (connectedComponentIn_eq hZ').trans (connectedComponentIn_eq (he ▸ hV)).symm
      exact hMin j hj hjn (by rw [iterate_image_fatouComponent hd hTI,hE])
  have hYf(μ:ℂ)(hμ:μ∈D):W μ∉Φ μ '' ball 0 1:=by
    rintro ⟨z,hz,he⟩
    rw [hΦeq μ hμ,(B ⟨μ,hμ⟩).eqOpen (hIn μ hμ hz)] at he
    have hMem:=((B ⟨μ,hμ⟩).ψbij.mapsTo (hIn μ hμ hz))
    rw [he] at hMem
    have hh:=hBoundary ⟨μ,hμ⟩
    rw [(fatouComponent_isOpen _ _ _).frontier_eq] at hh
    exact hh.2 hMem
  obtain ⟨Ea,hEa,_⟩:=exists_areaMap hModel hn (rfl:p*k=n)
    A.ψ_analytic.differentiableOn hBas hΦJ hW.differentiableOn (fun μ hμ=>(hPer μ hμ).periodic.2)
    (fun μ hμ=>land_closed (hΦc μ hμ) (hΦ1 μ hμ)) hYf hRep
  obtain ⟨hC,hBnd⟩:=actual_beta_defect_bound hd A F
  refine ⟨hC,β,Ea,hEa,?_⟩
  intro μ hμ
  have hB:β μ≤4*(d:ℝ)/(1-‖F.u (parameter A ⟨μ,hμ⟩)‖)^2:=by
    have hh:=hβ μ hμ
    change β μ≤4*(d:ℝ)/(1-‖U μ‖)^2 at hh
    rwa [show U μ=F.u (parameter A ⟨μ,hμ⟩) from pullScalar_of_mem A F.u hμ] at hh
  exact hBnd ⟨μ,hμ⟩ (β μ) (hModel.bet_gt μ hμ) hB
end GeneralMultibrot.UnboundedAreaPhysicalAssembly
