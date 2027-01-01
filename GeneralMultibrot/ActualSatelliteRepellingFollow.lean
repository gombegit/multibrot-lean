module
public import GeneralMultibrot.SelectedRepellingRayJoint
public import GeneralMultibrot.ParabolicParameterPhaseExact
public import GeneralMultibrot.ActualSatelliteContactMarkMatching

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.UnramifiedRaySwitch
open GeneralMultibrot.ActualPeriodicParameterLanding GeneralMultibrot.ParabolicParameterPhaseExact
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.SelectedRepellingRayJoint
open GeneralMultibrot.ActualWakeHyperbolicSupport
open GeneralMultibrot.PeriodicParameterExclusion
namespace GeneralMultibrot.ActualSatelliteRepellingFollow
set_option maxHeartbeats 2000000

/-- Any periodic unit phase not fixed by the true immediate basin return
lands repelling at the actual satellite root. -/
theorem actual_satellite_nonreturn_ray_repelling {d p k m:ℕ} (hd:2≤d) (hk:2≤k)
    (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c)
    {r b u:ℂ} (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k)
    (hu:‖u‖=1) (hm:0<m) (huP:u^(d^m)=u)
    (huN:u^(d^(p*k))≠u) :
    ∃ x,PeriodicPointOfPeriod d r x m ∧ 1<‖cycleMultiplier d r x m‖ ∧
      Tendsto (DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) r u) (𝓝[>] 0) (𝓝 x):=by
  have hbn:‖cycleMultiplier d r b p‖=1:=
    Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (by omega)
  have hr:r∈multibrotSet d:=neutral_mem_multibrotSet hd ⟨p,b,hb.periodic,hbn⟩
  obtain ⟨x,hx,_,hxL⟩:=periodic_ray_lands hd (globalChart d hd) hr hu hm huP
  refine ⟨x,⟨hm,hx⟩,?_,hxL⟩
  have hs:=PeriodicRaySnail.periodic_ray_snail hd (globalChart d hd) hr hu hm huP hxL
  rw [deriv_iterate_eq_cycleMultiplier] at hs
  apply hs.resolve_left
  intro hxμ
  obtain ⟨a,_,_,ha,_,haP,_,_,_,haL,_⟩:=
    satellite_parabolic_has_two_exact_parameter_rays hd hk E hE hb hPrim
  have hN:0<p*k:=Nat.mul_pos hb.1 (by omega)
  have hcl:r∈closure (phaseParameters d (fun v=>globalPhi d hd v.1 v.2) a):=by
    apply mem_closure_of_tendsto haL
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_parameter_ray_in_phase hd E hE ha ht
  obtain ⟨z,hz,hzμ,hzL⟩:=periodic_phase_cluster_has_indifferent_landing hd hr ha hN haP hcl
  have hxNorm:‖cycleMultiplier d r x m‖=1:=by rw [hxμ,norm_one]
  obtain ⟨j,hj⟩:=nonrepelling_periodic_iterates_same_orbit hd hz ⟨hm,hx⟩ hzμ.le hxNorm.le
  let a':=a^(d^j)
  have ha'N:‖a'‖=1:=by simp [a',ha]
  have ha'P:a'^(d^(p*k))=a':=by
    dsimp [a']
    rw [←pow_mul,mul_comm (d^j) (d^(p*k)),pow_mul,haP]
  have ha'L:=image_ray_lands hd (globalChart d hd) hr ha j hzL
  rw [hj] at ha'L
  have ha'Lf:Tendsto (DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) r a') (𝓝[>] 0) (𝓝 x):=ha'L
  obtain ⟨i,hi⟩:=nonrepelling_periodic_iterates_same_orbit hd hb.periodic ⟨hm,hx⟩ hbn.le hxNorm.le
  have hxExact:ExactPeriodicPoint d r x p:=hi ▸ exact_periodic_shift hb i
  have hxNonzero:cycleMultiplier d r x p≠0:=by
    rw [←hi,cycleMultiplier_periodic_shift hb.periodic]
    exact hPrim.ne_zero (by omega)
  exact huN (periodic_phase_transfer hd hr hxExact hxNonzero ha'N hu ha'Lf hxL hm ha'P huP)

/-- At every actual attracting parameter, every genuine periodic
dynamic ray has a repelling landing. -/
theorem actual_attracting_ray_repelling {d m:ℕ} (hd:2≤d) {c u:ℂ}
    (hH:HasAttractingCycle d c) (hu:‖u‖=1) (hm:0<m) (huP:u^(d^m)=u) :
    ∃ x,PeriodicPointOfPeriod d c x m ∧ 1<‖cycleMultiplier d c x m‖ ∧
      Tendsto (DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) c u) (𝓝[>] 0) (𝓝 x):=by
  have hc:c∈multibrotSet d:=attracting_mem_multibrotSet hd hH
  obtain ⟨x,hx,_,hL⟩:=periodic_ray_lands hd (globalChart d hd) hc hu hm huP
  refine ⟨x,⟨hm,hx⟩,?_,hL⟩
  have hs:=PeriodicRaySnail.periodic_ray_snail hd (globalChart d hd) hc hu hm huP hL
  rw [deriv_iterate_eq_cycleMultiplier] at hs
  exact hs.resolve_left (fun h=>attracting_excludes_neutral hd hH
    ⟨m,x,⟨hm,hx⟩,by rw [h,norm_one]⟩)

end GeneralMultibrot.ActualSatelliteRepellingFollow

namespace GeneralMultibrot.ActualSatelliteRepellingFollow

/-- Actual two-sided satellite follow theorem: joint physical ray
and landing continuity through the actual satellite contact. -/
theorem actual_satellite_follow {d p k m:ℕ} (hd:2≤d) (hk:2≤k)
    (E:ExteriorData d) (hE:∀c,E.chart c=parameterPhi d hd c)
    {r b u:ℂ} (hb:ExactPeriodicPoint d r b p)
    (hPrim:IsPrimitiveRoot (cycleMultiplier d r b p) k)
    (hu:‖u‖=1) (hm:0<m) (huP:u^(d^m)=u)
    (huN:u^(d^(p*k))≠u)
    {S:Type*} [TopologicalSpace S] [ConnectedSpace S]
    {A:S→ℂ} (hA:Continuous A)
    (hPath:∀s,A s=r ∨ HasAttractingCycle d (A s))
    (s₁:S)
    (hLast:∀x,Tendsto (DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) (A s₁) u) (𝓝[>] 0) (𝓝 x) →
      orbitPoint d (A s₁) x (p*k)≠x) :
    ∃ Y:S→ℂ,∃ R:S×ℝ→ℂ,Continuous Y ∧ Continuous R ∧
      (∀s,PeriodicPointOfPeriod d (A s) (Y s) m ∧ 1<‖cycleMultiplier d (A s) (Y s) m‖ ∧
        orbitPoint d (A s) (Y s) (p*k)≠Y s ∧
        Tendsto (DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) (A s) u) (𝓝[>] 0) (𝓝 (Y s))) ∧
      (∀s,R (s,0)=Y s) ∧
      ∀s t,0<t→R (s,t)=DynamicalRays.rayPt (fun v=>globalChi d hd v.1 v.2) (A s) u t:=by
  let U:=range A
  let φ:=fun v : (ℂ × ℂ) =>globalPhi d hd v.1 v.2
  let χ:=fun v : (ℂ × ℂ) =>globalChi d hd v.1 v.2
  have hM:∀c∈U,c∈multibrotSet d:=by
    intro c hc
    obtain ⟨s,rfl⟩:=hc
    rcases hPath s with he|hH
    · rw [he]
      exact neutral_mem_multibrotSet hd ⟨p,b,hb.periodic,Complex.norm_eq_one_of_pow_eq_one hPrim.pow_eq_one (by omega)⟩
    · exact attracting_mem_multibrotSet hd hH
  have hAllowed:∀c∈U,PhaseAllowed d φ c u:=by
    intro c hc i hi
    exact hi.1 (hM c hc)
  have hLand:∀c∈U,∃x,PeriodicPointOfPeriod d c x m ∧ 1<‖cycleMultiplier d c x m‖ ∧
      Tendsto (actualPeriodicRay d χ c u m) (𝓝[>] 0) (𝓝 x):=by
    intro c hc
    obtain ⟨s,rfl⟩:=hc
    have hCs:A s∈multibrotSet d:=hM _ ⟨s,rfl⟩
    have H:∃x,PeriodicPointOfPeriod d (A s) x m ∧ 1<‖cycleMultiplier d (A s) x m‖ ∧
        Tendsto (DynamicalRays.rayPt χ (A s) u) (𝓝[>] 0) (𝓝 x):=by
      rcases hPath s with he|hH
      · rw [he]
        exact actual_satellite_nonreturn_ray_repelling hd hk E hE hb hPrim hu hm huP huN
      · exact actual_attracting_ray_repelling hd hH hu hm huP
    obtain ⟨x,hx,hμ,hL⟩:=H
    refine ⟨x,hx,hμ,?_⟩
    have he:actualPeriodicRay d χ (A s) u m=DynamicalRays.rayPt χ (A s) u:=by
      funext t
      rw [actualPeriodicRay,dite_eq_left hCs]
    rwa [he]
  obtain ⟨V,W,hW,hV,hW0,hWt⟩:=exists_actual_periodic_ray_joint_closed_on hd (globalChart d hd) hu hm huP hAllowed hLand
  let B:S→U:=fun s=>⟨A s,⟨s,rfl⟩⟩
  have hB:Continuous B:=hA.subtype_mk _
  let Y:S→ℂ:=fun s=>V (B s)
  let R:S×ℝ→ℂ:=fun t=>W (B t.1,t.2)
  have hRc:Continuous R:=hW.comp ((hB.comp continuous_fst).prodMk continuous_snd)
  have hYc:Continuous Y:=by
    have h:=hRc.comp (continuous_id.prodMk (continuous_const (y:=(0:ℝ))))
    exact h.congr (fun s=>hW0 (B s))
  have hY:∀s,PeriodicPointOfPeriod d (A s) (Y s) m ∧ 1<‖cycleMultiplier d (A s) (Y s) m‖ ∧
      Tendsto (DynamicalRays.rayPt χ (A s) u) (𝓝[>] 0) (𝓝 (Y s)):=by
    intro s
    have H:=hV (B s)
    have hCs:A s∈multibrotSet d:=hM _ ⟨s,rfl⟩
    refine ⟨H.1,H.2.1,?_⟩
    have hL:=H.2.2
    change Tendsto (actualPeriodicRay d χ (A s) u m) (𝓝[>] 0) (𝓝 (Y s)) at hL
    have he:actualPeriodicRay d χ (A s) u m=DynamicalRays.rayPt χ (A s) u:=by
      funext t
      rw [actualPeriodicRay,dite_eq_left hCs]
    rwa [he] at hL
  let Z:S→ℂ:=fun s=>orbitPoint d (A s) (Y s) (p*k)
  have hZc:Continuous Z:=(continuous_orbitPoint_joint d (p*k)).comp (hA.prodMk hYc)
  have hZ:∀s,orbitPoint d (A s) (Z s) m=Z s:=by
    intro s
    dsimp [Z]
    rw [←orbitPoint_add,add_comm m (p*k),orbitPoint_add,(hY s).1.2]
  have hNe:∀s,orbitPoint d (A s) (Y s) (p*k)≠Y s:=by
    intro s he
    have hEq:=continuous_mark_lifts_agree (d:=d) (n:=m) hA hYc hZc
      (fun j=>(hY j).1.2) hZ
      (fun j h=>by have hR:1<‖cycleMultiplier d (A j) (Y j) m‖:=(hY j).2.1;rw [h,norm_one] at hR;exact (lt_irrefl 1) hR)
      (t₀:=s) he.symm
    exact hLast _ (hY s₁).2.2 (hEq s₁).symm
  refine ⟨Y,R,hYc,hRc,fun s=>⟨(hY s).1,(hY s).2.1,hNe s,(hY s).2.2⟩,fun s=>hW0 (B s),?_⟩
  intro s t ht
  have hCs:A s∈multibrotSet d:=hM _ ⟨s,rfl⟩
  simpa only [R,B,actualPeriodicRay,dite_eq_left hCs] using hWt (B s) t ht

end GeneralMultibrot.ActualSatelliteRepellingFollow
