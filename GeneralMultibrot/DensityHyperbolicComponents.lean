/- Density adapter: every actual hyperbolic component is an entire
interior component of the Multibrot set. Its true normalized multiplier
boundary is approximated by roots of unity; each corresponding
multiplier-one parameter is the landing point of an actual external
ray, so it lies on the parameter frontier. No density hypothesis. -/
module
public import GeneralMultibrot.HyperbolicBoundaryJordan
public import GeneralMultibrot.ActualLocalBranchSwitch
public import GeneralMultibrot.ActualCoLandingPeriod

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.PreperiodicParameterLanding
open GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualLocalBranchSwitch
open GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.DensityHyperbolicComponents
set_option autoImplicit false
set_option maxHeartbeats 3500000

-- The existing elementary phase-root argument from
-- ActualPrimitiveClosedAngleGapCollapse.lean, kept private here
-- to avoid importing the large hybrid-gap proof dependency cone.
private lemma dense_phase_roots_in_interval {d:ℕ}(hd:2≤d){v:ℂ}(hv:‖v‖=1)
    {P Q:ℝ}(hPQ:P<Q):∃m:ℕ,∃s∈Ioo P Q,(phaseAngle s)^(d^m)=v:=by
  obtain ⟨θ,hθ⟩:=exists_real_angle hv
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  obtain ⟨m,hm⟩:=((tendsto_pow_atTop_atTop_of_one_lt hdR).eventually_gt_atTop (1/(Q-P))).exists
  let D:ℝ:=(d:ℝ)^m
  have hD:0<D:=by dsimp[D];positivity
  have hGap:1<D*(Q-P):=by
    rw[←div_lt_iff₀ (sub_pos.mpr hPQ)]
    simpa[D] using hm
  let k:ℤ:=⌊D*P-θ⌋+1
  let s:ℝ:=(θ+(k:ℝ))/D
  have hA:D*P-θ<(k:ℝ):=by dsimp[k];push_cast;exact Int.lt_floor_add_one _
  have hB:(k:ℝ)≤D*P-θ+1:=by
    dsimp[k];push_cast
    linarith[Int.floor_le (D*P-θ)]
  have hs:s∈Ioo P Q:=by
    constructor
    · change P<(θ+(k:ℝ))/D
      exact (lt_div_iff₀ hD).2 (by linarith)
    · change (θ+(k:ℝ))/D<Q
      exact (div_lt_iff₀ hD).2 (by nlinarith)
  refine ⟨m,s,hs,?_⟩
  rw[←hθ,←phaseAngle_pow]
  have he:(d:ℝ)^m*s=θ+(k:ℝ):=by
    change D*((θ+(k:ℝ))/D)=_
    field_simp [hD.ne']
  -- phaseAngle_pow is stated with a natural exponent; normalize its real cast.
  rw[show ((d^m:ℕ):ℝ)*s=θ+(k:ℝ) by push_cast;exact he,phaseAngle_add_int]


/-- A genuine multiplier-one positive return lands on the parameter
frontier, since its canonically constructed external ray lands there. -/
theorem parabolic_return_not_mem_interior {d : ℕ} (hd : 2 ≤ d)
    {c z : ℂ} {p : ℕ} (hp : PeriodicPointOfPeriod d c z p)
    (hm : cycleMultiplier d c z p = 1) :
    c ∉ interior (multibrotSet d) := by
  intro hc
  let E := canonicalExteriorData d hd
  obtain ⟨u,hu,_,hLand⟩ := parabolic_parameter_has_periodic_ray hd E
    (canonicalExteriorData_eq d hd) hp hm
  have hFalse : ∀ᶠ t in 𝓝[>] (0 : ℝ), False := by
    filter_upwards [self_mem_nhdsWithin, hLand.eventually
      (isOpen_interior.mem_nhds hc)] with t ht htM
    exact (rayPt_not_mem hd E hu ht) (interior_subset htM)
  exact hFalse.exists.elim (fun _ h => h)

/-- All actual hyperbolic-component frontier points lie on the full
parameter frontier. Roots of unity in the closed normalized multiplier
chart are multiplier-one parameters for positive repeated returns. -/
theorem hyperbolicComponent_frontier_subset_multibrot_frontier {d : ℕ}
    (hd : 2 ≤ d) {a : ℂ} (ha : a ∈ hyperbolicLocus d) :
    frontier (connectedComponentIn (hyperbolicLocus d) a) ⊆
      frontier (multibrotSet d) := by
  intro x hx
  refine ⟨subset_closure ((hyperbolicComponent_closure_subset_multibrot hd a)
    (frontier_subset_closure hx)), ?_⟩
  intro hxInt
  have ha' := ha
  rw [hyperbolicLocus_eq_iUnion] at ha'
  obtain ⟨p,hp⟩ := mem_iUnion.1 ha'
  obtain ⟨A⟩ := hyperbolicComponent_biholomorphic_multiplier_chart hd hp
  obtain ⟨F,hF,_,_,hfront,hrel⟩ :=
    A.continuous_closedDisk_extension hd hp
  have hxImg : x ∈ F '' sphere (0 : ℂ) 1 := by
    rw [hfront]
    exact hx
  obtain ⟨ζ,hζ,rfl⟩ := hxImg
  have hζN : ‖ζ‖ = 1 := by
    simpa only [mem_sphere,dist_zero_right] using hζ
  obtain ⟨θ,hθ⟩ := exists_real_angle hζN
  have hPhase : Continuous phaseAngle := by
    unfold phaseAngle
    fun_prop
  have hPhaseD : MapsTo phaseAngle (univ : Set ℝ) (closedBall (0 : ℂ) 1) :=
    fun t _ => mem_closedBall_zero_iff.2 (norm_phaseAngle t).le
  have hC : Continuous (fun t : ℝ => F (phaseAngle t)) :=
    continuousOn_univ.mp (hF.comp hPhase.continuousOn hPhaseD)
  have hθInt : F (phaseAngle θ) ∈ interior (multibrotSet d) := by
    rw [hθ]
    exact hxInt
  have hNear : {t : ℝ | F (phaseAngle t) ∈ interior (multibrotSet d)} ∈ 𝓝 θ :=
    (hC.continuousAt (x:=θ)).eventually (isOpen_interior.mem_nhds hθInt)
  obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.1 hNear
  obtain ⟨m,s,hs,hroot⟩ := dense_phase_roots_in_interval hd
    (v:=1) norm_one (show θ-δ < θ+δ by linarith)
  have hsB : s ∈ ball θ δ := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hs.1,hs.2]
  have hsInt : F (phaseAngle s) ∈ interior (multibrotSet d) := hBall hsB
  obtain ⟨z,hz,hm⟩ := hrel (phaseAngle s) (hPhaseD (mem_univ s))
  let k : ℕ := d^m
  have hk : 0 < k := pow_pos (by omega : 0 < d) _
  have hr : phaseAngle s ^ k = 1 := hroot
  have hPer : PeriodicPointOfPeriod d (F (phaseAngle s)) z (p*k) := by
    refine ⟨Nat.mul_pos hz.1 hk,?_⟩
    exact (show IsPeriodicPt (criticalIter d (F (phaseAngle s))) p z
      from hz.2).mul_const k
  have hMult : cycleMultiplier d (F (phaseAngle s)) z (p*k) = 1 := by
    rw [cycleMultiplier_period_mul hz,hm,←pow_mul,Nat.mul_comm (d-1) k,pow_mul,hr,one_pow]
  exact parabolic_return_not_mem_interior hd hPer hMult hsInt

/-- Each hyperbolic component is an entire actual connected component of
the interior, not an arbitrary open subset of a putative ghost component. -/
theorem hyperbolicComponent_eq_interiorComponent {d : ℕ} (hd : 2 ≤ d)
    {a : ℂ} (ha : a ∈ hyperbolicLocus d) :
    connectedComponentIn (hyperbolicLocus d) a =
      connectedComponentIn (interior (multibrotSet d)) a := by
  let H := connectedComponentIn (hyperbolicLocus d) a
  let U := connectedComponentIn (interior (multibrotSet d)) a
  have hSub : hyperbolicLocus d ⊆ interior (multibrotSet d) :=
    fun _ hb => attracting_mem_interior_multibrotSet hd hb
  have hHU : H ⊆ U := connectedComponentIn_mono a hSub
  refine hHU.antisymm ?_
  have hHo : IsOpen H := isOpen_hyperbolicComponent d a
  have haH : a ∈ H := mem_connectedComponentIn ha
  have hFr : frontier H ⊆ frontier (multibrotSet d) :=
    hyperbolicComponent_frontier_subset_multibrot_frontier hd ha
  refine (isPreconnected_connectedComponentIn : IsPreconnected U).subset_of_closure_inter_subset
    hHo ⟨a,hHU haH,haH⟩ ?_
  rintro x ⟨hxH,hxU⟩
  by_contra hNo
  have hxFr : x ∈ frontier H := by
    rw [hHo.frontier_eq]
    exact ⟨hxH,hNo⟩
  exact (hFr hxFr).2 (connectedComponentIn_subset _ _ hxU)

/-- Center indices can be drawn from a single countable set: union of
the genuine finite critical-return-zero polynomial loci. -/
theorem critical_return_centers_countable {d : ℕ} (hd : 2 ≤ d) :
    ({c : ℂ | ∃ n : ℕ, 0<n ∧ criticalOrbit d c n=0} : Set ℂ).Countable := by
  refine (countable_iUnion fun n : ℕ =>
    (finite_criticalOrbit_zero hd (Nat.succ_pos n)).countable).mono ?_
  rintro c ⟨n,hn,hret⟩
  refine mem_iUnion.2 ⟨n-1,?_⟩
  change criticalOrbit d c (n-1+1) = 0
  rw [show n-1+1=n by omega]
  exact hret

/-- Every genuine attracting component contains a critical-return center.
This ties its connected-component identity to the countable center index. -/
theorem hyperbolicComponent_contains_center {d : ℕ} (hd : 2 ≤ d)
    {a : ℂ} (ha : a ∈ hyperbolicLocus d) :
    ∃ b ∈ connectedComponentIn (hyperbolicLocus d) a,
      ∃ n : ℕ, 0<n ∧ criticalOrbit d b n=0 := by
  obtain ⟨n,b,hb,hCenter⟩ :=
    GeneralMultibrot.hyperbolicComponent_contains_center hd ha
  exact ⟨b,hb,n,hCenter.1,(ExactPeriodicPoint.periodic hCenter).2⟩

end GeneralMultibrot.DensityHyperbolicComponents
