/- Two normalized actual repelling models with identical complete fixed
portrait have a common true capped parameter-puzzle component, at a
sufficiently large Green cap.  The connecting path stays in the
actual characteristic wake and avoids every other base cut. -/
module
public import GeneralMultibrot.ActualParameterBaseOnlyRoot
public import GeneralMultibrot.ActualUniqueDividingFixedPoint

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualParameterRaySectors
open GeneralMultibrot.ActualParameterSectorSeparation GeneralMultibrot.ActualParameterPuzzleGeometry
open GeneralMultibrot.ActualParameterPuzzleNest GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualEventualPhaseForbidden
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCharacteristicParameterWakeGeneral
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.PreperiodicParameterLanding GeneralMultibrot.ActualParameterShiftedModel GeneralMultibrot.ActualCharacteristicParameterWake
open GeneralMultibrot.ActualCharacteristicSector GeneralMultibrot.RepellingAccessibility
namespace GeneralMultibrot.ActualAKLSCommonBaseWake
set_option maxHeartbeats 3500000

theorem actual_shared_fixed_portrait_common_base_piece {d q:ℕ}(hd:2≤d)(hq:0<q)
    (E:ExteriorData d)(hE:∀c,E.chart c=parameterPhi d hd c)
    {a c x y:ℂ}(ha:a∈RepellingInfinite d)(hc:c∈RepellingInfinite d)
    (hx:ExactPeriodicPoint d a x 1)(hy:ExactPeriodicPoint d c y 1)
    (hAngles:landingAngles d hd a x=landingAngles d hd c y)
    (hQ:actualLandedPhases d hd a x⊆eventualPhaseSet d 0 q)
    (hDiv:∃u∈actualLandedPhases d hd a x,∃v∈actualLandedPhases d hd a x,u≠v):
    ∃R>0,c∈parameterPiece E (actualLandedPhases d hd a x) (R/(d:ℝ)) a 0:=by
  let A:=actualLandedPhases d hd a x
  have hxRep:=ha.2.1 x 1 hx.periodic
  obtain ⟨u,hu,v,hv,hUV⟩:=hDiv
  obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
  obtain ⟨φ,hφ⟩:=exists_real_angle hv.1
  have hθL:θ∈landingAngles d hd a x:=by
    change Tendsto (DynamicalRays.rayPt _ a (phaseAngle θ)) _ _
    rw [hθ];exact hu.2
  have hφL:φ∈landingAngles d hd a x:=by
    change Tendsto (DynamicalRays.rayPt _ a (phaseAngle φ)) _ _
    rw [hφ];exact hv.2
  have huP:(phaseAngle θ)^(d^q)=phaseAngle θ:=by rw [hθ];simpa using (hQ hu).2
  have hNe:phaseAngle θ≠phaseAngle φ:=by rwa [hθ,hφ]
  obtain ⟨i,hi,α,β,hα0,hα1,hαβ,hβ,hα,hβL,hMin,hEx⟩:=
    exists_shortest_actual_orbit_gap hd ha.1 hx
      (norm_ne_zero_iff.1 ((zero_lt_one.trans hxRep).ne')) hq hθL hφL hNe huP
  have hi0:i=0:=by omega
  subst i
  have hxI(j:ℕ):orbitPoint d a x j=x:=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [orbitPoint_succ,ih];exact hx.periodic.2
  have hyI(j:ℕ):orbitPoint d c y j=y:=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [orbitPoint_succ,ih];exact hy.periodic.2
  change α∈landingAngles d hd a x at hα
  change β∈landingAngles d hd a x at hβL
  have hMinA:∀j:ℕ,∀v w,v∈landingAngles d hd a (orbitPoint d a x j)→
      w∈landingAngles d hd a (orbitPoint d a x j)→v<w→w<v+1→β-α≤w-v:=by
    simpa only [hxI] using hMin
  have hExA:∀j:ℕ,∀v∈landingAngles d hd a (orbitPoint d a x j),v∉Ioo α β:=by
    simpa only [hxI] using hEx
  have hEx:∀v∈landingAngles d hd a x,v∉Ioo α β:=by
    intro v hv
    exact hExA 0 v hv
  have hMinC:∀j:ℕ,∀v w,v∈landingAngles d hd c (orbitPoint d c y j)→
      w∈landingAngles d hd c (orbitPoint d c y j)→v<w→w<v+1→β-α≤w-v:=by
    intro j v w hv hw hvw hw1
    rw [hyI,←hAngles] at hv hw
    exact hMinA 0 v w hv hw hvw hw1
  have hExC:∀j:ℕ,∀v∈landingAngles d hd c (orbitPoint d c y j),v∉Ioo α β:=by
    intro j v hv
    rw [hyI,←hAngles] at hv
    exact hEx v hv
  have hαA:phaseAngle α∈A:=⟨norm_phaseAngle _,hα⟩
  have hβA:phaseAngle β∈A:=⟨norm_phaseAngle _,hβL⟩
  have hαPow:(phaseAngle α)^(d^q)=phaseAngle α:=by simpa using (hQ hαA).2
  have hβPow:(phaseAngle β)^(d^q)=phaseAngle β:=by simpa using (hQ hβA).2
  have hFixA:PeriodicPointOfPeriod d a x q:=⟨hq,hxI q⟩
  have hFixC:PeriodicPointOfPeriod d c y q:=⟨hq,hyI q⟩
  obtain ⟨r,hr,hrP,hrA,hrB,haW,_⟩:=actual_shortest_portrait_parameter_wake_general
    hd E hE ha.1 hαβ hβ hq hα hβL hαPow hβPow (hxI q) (ha.2.1 x q hFixA) hMinA hExA
  obtain ⟨r',hr',hrP',hrA',hrB',hcW,_⟩:=actual_shortest_portrait_parameter_wake_general
    hd E hE hc.1 hαβ hβ hq (hAngles ▸ hα) (hAngles ▸ hβL)
    hαPow hβPow (hyI q) (hc.2.1 y q hFixC) hMinC hExC
  have hRoots:r'=r:=tendsto_nhds_unique hrA' hrA
  subst r'
  let G:=actualClosedParameterRay E α r∪actualClosedParameterRay E β r
  let W:=connectedComponentIn Gᶜ (parameterStrip E (1,(α+β)/2))
  let W':=connectedComponentIn Gᶜ (parameterStrip E (1,(β+α+1)/2))
  have hLA:Tendsto (fun t=>parameterStrip E (t,α)) (𝓝[>]0) (𝓝 r):=
    parameterStrip_lands hd E (by simpa only [strip_zero_phaseAngle] using hrA)
  have hLB:Tendsto (fun t=>parameterStrip E (t,β)) (𝓝[>]0) (𝓝 r):=
    parameterStrip_lands hd E (by simpa only [strip_zero_phaseAngle] using hrB)
  obtain ⟨hWo,hW'o,hDis,hCover,_,hAng⟩:=parameter_ray_pair_two_components hd E hαβ hβ hLA hLB
  have hOff(c:ℂ)(hc:c∈W):c∉paramCuts E A:=by
    intro hcut
    obtain ⟨u,hu,hcu⟩:=mem_iUnion₂.1 hcut
    by_cases hEqA:u=phaseAngle α
    · subst u
      exact (connectedComponentIn_subset _ _ hc)
        (Or.inl (by rw [closedParameterRay_eq_phase hd E]; simpa only [paramLanding_eq hrA] using hcu))
    by_cases hEqB:u=phaseAngle β
    · subst u
      exact (connectedComponentIn_subset _ _ hc)
        (Or.inr (by rw [closedParameterRay_eq_phase hd E]; simpa only [paramLanding_eq hrB] using hcu))
    obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
    have hθL:θ∈landingAngles d hd a x:=by
      change Tendsto (DynamicalRays.rayPt _ a (phaseAngle θ)) _ _
      rw [hθ];exact hu.2
    obtain ⟨j,hj,hj'⟩:=normalize_angle_interval α θ
    let v:=θ+(j:ℝ)
    have hvP:phaseAngle v=u:=by rw [show v=θ+(j:ℝ) from rfl,phaseAngle_add_int,hθ]
    have hvL:v∈landingAngles d hd a x:=landingAngles_add_int hθL j
    have hvα:α<v:=lt_of_le_of_ne hj (fun he=>hEqA (hvP.symm.trans (congrArg phaseAngle he.symm)))
    have hvβ:β<v:=lt_of_le_of_ne (le_of_not_gt (fun he=>hEx v hvL ⟨hvα,he⟩))
      (fun he=>hEqB (hvP.symm.trans (congrArg phaseAngle he.symm)))
    obtain ⟨s,_,_,hs⟩:=eventual_parameter_ray_lands hd E hE (hQ hu).1 hq (hQ hu).2
    have hPL:=paramLanding_spec hs
    have hStrip:Tendsto (fun t=>parameterStrip E (t,v)) (𝓝[>]0) (𝓝 (paramLanding E u)):=
      parameterStrip_lands hd E (by rw [strip_zero_phaseAngle,hvP];exact hPL)
    have hRayW':∀t:ℝ,0<t→parameterStrip E (t,v)∈W':=fun t ht=>hAng
      ⟨(t,v),⟨ht,hvβ,hj'⟩,rfl⟩
    have hW'cl:closure W'⊆Wᶜ:=closure_minimal
      (fun z hz hzW=>disjoint_left.1 hDis hzW hz) hWo.isClosed_compl
    have hLand: paramLanding E u∈closure W':=
      mem_closure_of_tendsto hStrip ((show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),0<t from self_mem_nhdsWithin).mono fun t ht=>hRayW' t ht)
    rcases hcu with hcu|⟨t,ht,he⟩
    · exact (hW'cl hLand) ((mem_singleton_iff.1 hcu) ▸ hc)
    · have hdR:0<(d:ℝ):=by positivity
      have hPoint:parameterStrip E ((d:ℝ)*t,v)=c:=by
        rw [parameterStrip_as_ray hd E,strip_zero_phaseAngle,hvP,mul_div_cancel_left₀ _ hdR.ne']
        exact he
      exact disjoint_left.1 hDis hc (hPoint ▸ hRayW' _ (mul_pos hdR ht))
  have hWC:IsConnected W:=⟨⟨a,haW⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨γ,hγ⟩:=(hWo.isConnected_iff_isPathConnected.1 hWC).joinedIn a haW c hcW
  have hΓc:IsCompact (range γ):=isCompact_range γ.continuous
  have hP:Continuous (fun z:ℂ=>greenPotential d z 0):=continuous_parameterPotential d hd
  obtain ⟨C,hC⟩:=(hΓc.image hP).bddAbove
  let R:ℝ:=(d:ℝ)*(max C 0+1)
  have hdR:0<(d:ℝ):=by positivity
  have hR:0<R:=by dsimp [R];positivity
  let U:=parameterPuzzleRegion E A (R/(d:ℝ))
  have hΓU:range γ⊆U:=by
    rintro _ ⟨t,rfl⟩
    refine ⟨?_,hOff _ (hγ t)⟩
    change greenPotential d (γ t) 0<R/(d:ℝ)
    dsimp [R]
    rw [mul_div_cancel_left₀ _ hdR.ne']
    exact (hC (mem_image_of_mem _ (mem_range_self _))).trans_lt
      ((le_max_left _ _).trans_lt (by linarith))
  have haΓ:a∈range γ:=⟨0,γ.source⟩
  have hcΓ:c∈range γ:=⟨1,γ.target⟩
  have he:c∈connectedComponentIn U a:=
    (isPreconnected_range γ.continuous).subset_connectedComponentIn haΓ hΓU hcΓ
  have hPull:pulledPhases d 0 A=A:=by
    ext u
    simp only [pulledPhases,mem_setOf_eq,pow_zero,pow_one]
    exact ⟨And.right,fun hu=>⟨hu.1,hu⟩⟩
  refine ⟨R,hR,?_⟩
  change c∈parameterPiece E A (R/(d:ℝ)) a 0
  rw [parameterPiece,hPull,pow_zero,div_one]
  exact he

end GeneralMultibrot.ActualAKLSCommonBaseWake
