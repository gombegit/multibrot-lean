/- Actual nonentry nullity for the recurrent principal puzzle.
Every nonpreperiodic orbit avoiding a prescribed central cell has
arbitrarily small genuine relatively large exterior holes. Empty
interior is an explicit premise, to be discharged by actual no Fatou. -/
module
public import GeneralMultibrot.ActualAKLSNonentryBranch
public import GeneralMultibrot.ActualAKLSKoebePorosity
public import GeneralMultibrot.ActualAKLSDensityHoles
public import GeneralMultibrot.ActualAKLSFiniteCutOrbit
public import GeneralMultibrot.ActualAKLSInverseDerivativeShrink

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualSatellitePortraitCard
open GeneralMultibrot.ActualPuzzlePullbackRecurrence GeneralMultibrot.ActualAKLSLandingModulus
open GeneralMultibrot.ActualAKLSNonentryBranch GeneralMultibrot.ActualAKLSKoebePorosity
open GeneralMultibrot.ActualAKLSDensityHoles GeneralMultibrot.ActualAKLSFiniteCutOrbit
open GeneralMultibrot.ActualAKLSInverseDerivativeShrink GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualGenericPuzzleJordan GeneralMultibrot.ActualPuzzleDomainMapping
open GeneralMultibrot.ActualCommonYoccozItinerary GeneralMultibrot.ActualRelativeFirstKingdom
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualCommonFirstKingdomItinerary
namespace GeneralMultibrot.ActualAKLSNonentryNull
set_option maxHeartbeats 5000000

/-- Nonentry point with a true open puzzle accumulation point has
a genuine uniform relative exterior hole sequence at its own center. -/
theorem actual_nonentry_relative_holes {d:ℕ}(hd:2≤d)
    {c b x:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    (hEmpty:interior (filledJuliaSet d c)=∅)
    {R:ℝ}(hR:0<R)(n:ℕ)(hx:x∈filledJuliaSet d c)
    (hAvoid:∀j:ℕ,(criticalIter d c)^[j] x∉centralPiece hd c b R n)
    {y:ℂ}(hy:y∈puzzleRegion hd c (pulledPhases d n (actualLandedPhases d hd c b)) (R/(d:ℝ)^n))
    (hCl:MapClusterPt y atTop (fun j:ℕ=>(criticalIter d c)^[j] x)):
    ∃κ:ℝ,0<κ∧∃S:ℕ→ℝ,∃w:ℕ→ℂ,(∀j,0<S j)∧Tendsto S atTop (𝓝 0)∧
      ∀j,ball (w j) (κ*S j)⊆(filledJuliaSet d c)ᶜ∩closedBall x (S j):=by
  classical
  let f:=criticalIter d c
  let K:=filledJuliaSet d c
  let A:=actualLandedPhases d hd c b
  let B(i:ℕ):=puzzleRegion hd c (pulledPhases d i A) (R/(d:ℝ)^i)
  have hA:∀u∈A,‖u‖=1:=fun _ hu=>hu.1
  have hFin:A.Finite:=actual_fixed_full_portrait_finite hd hc hb
  have hLand(i:ℕ)(u:ℂ)(hu:u∈pulledPhases d i A):
      ∃z:ℂ,Tendsto (DynamicalRays.rayPt (fun p=>ActualDynamicalBoettcher.globalChi d hd p.1 p.2) c u)
      (𝓝[>] 0) (𝓝 z):=pulled_initial_portrait_lands hd hc.1 hu
  have hBo(i:ℕ):IsOpen (B i):=(actual_puzzle_region_open_bounded hd hc.1 (pulledPhases_finite hd hFin)
    (fun _ hu=>hu.1) (hLand i) (R/(d:ℝ)^i)).1
  have hKc:IsClosed K:=isClosed_filledJuliaSet hd c
  have hKM:MapsTo f K K:=fun w hw=>by
    change w∈f⁻¹' K
    rwa [preimage_filledJuliaSet hd c]
  obtain ⟨r₀,hr₀,hR₀⟩:=Metric.isOpen_iff.1 (hBo n) y hy
  let r:=r₀/4
  have hr:0<r:=by dsimp [r];positivity
  have hBcap:ball y (2*r)⊆B n:=(ball_subset_ball (by dsimp [r];linarith)).trans hR₀
  obtain ⟨s,hs,hLim⟩:=hCl.tendsto_subseq
  have hY:y∈K:=hKc.mem_of_tendsto hLim (Eventually.of_forall fun j=>(hKM.iterate (s j)) hx)
  obtain ⟨j₀,hj₀⟩:=eventually_atTop.1 (hLim.eventually (ball_mem_nhds y (by positivity:0<r/4)))
  let N:ℕ→ℕ:=fun j=>s (j+j₀)
  have hN:Tendsto N atTop atTop:=hs.tendsto_atTop.comp (tendsto_add_atTop_nat j₀)
  let z:ℕ→ℂ:=fun j=>f^[N j] x
  have hz(j:ℕ):z j∈ball y (r/4):=hj₀ _ (by omega)
  have hzB(j:ℕ):z j∈B n:=hBcap (ball_subset_ball (by linarith[hr]) (hz j))
  have hwExists:∃w∈ball y (r/4),w∈Kᶜ:=by
    by_contra! h
    have hSub:ball y (r/4)⊆K:=fun w hw=>by simpa using h w hw
    have hI:=interior_maximal hSub isOpen_ball (mem_ball_self (by positivity:0<r/4))
    rw [show interior K=∅ from hEmpty] at hI
    exact hI
  obtain ⟨w,hw,hwK⟩:=hwExists
  obtain ⟨ε,hε,hεK⟩:=Metric.isOpen_iff.1 hKc.isOpen_compl w hwK
  let β:=min (ε/r) (1/4)
  have hβ:0<β:=lt_min (div_pos hε hr) (by norm_num)
  have hβ1:β≤1/4:=min_le_right _ _
  have hβR:β*r≤ε:=(le_div_iff₀ hr).1 (min_le_left _ _)
  let D(j:ℕ):Set ℂ:=fixedDepthCell hd c b R (n+N j) x
  let T(j:ℕ):Set ℂ:=fixedDepthCell hd c b R n (z j)
  have hBij(j:ℕ):BijOn (f^[N j]) (D j) (T j):=
    actual_nonentry_iterate_bijective hd hc hb hDiv hR n (N j) x (hzB j) (fun k _=>hAvoid k)
  have hDopen(j:ℕ):IsOpen (D j):=(hBo _).connectedComponentIn
  have hXD(j:ℕ):x∈D j:=by
    apply mem_connectedComponentIn
    change x∈puzzleRegion hd c (pulledPhases d (n+N j) A) (R/(d:ℝ)^(n+N j))
    have he:=actual_depth_region_iterate_preimage hd hc.1 hA R n (N j)
    rw [←he]
    exact hzB j
  have hCap(j:ℕ):ball y (2*r)⊆T j:=by
    exact (convex_ball y (2*r)).isPreconnected.subset_connectedComponentIn
      (ball_subset_ball (by linarith[hr]) (hz j)) hBcap
  let I(j:ℕ):ℂ→ℂ:=invFunOn (f^[N j]) (D j)
  have hId(j:ℕ):DifferentiableOn ℂ (I j) (T j):=by
    have h:=DifferentiableOn.invFunOn (LittleCycleDynamics.iterate_holo d c (N j)).differentiableOn
      (hDopen j) (hBij j).injOn
    rwa [(hBij j).image_eq] at h
  have hIb(j:ℕ):BijOn (I j) (T j) (D j):=(hBij j).symm (hBij j).invOn_invFunOn.symm
  let P(j:ℕ):ℂ→ℂ:=fun v=>z j+(r:ℂ)*v
  have hrC:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
  have hPm(j:ℕ):MapsTo (P j) (ball (0:ℂ) 1) (T j):=by
    intro v hv
    apply hCap j
    rw [mem_ball,dist_eq_norm]
    have he:‖P j v-y‖≤‖z j-y‖+r*‖v‖:=by
      change ‖z j+(r:ℂ)*v-y‖≤_
      rw [show z j+(r:ℂ)*v-y=(z j-y)+(r:ℂ)*v by ring]
      simpa only [norm_mul,norm_real,Real.norm_of_nonneg hr.le] using norm_add_le (z j-y) ((r:ℂ)*v)
    have h1:‖z j-y‖<r/4:=by simpa only [mem_ball,dist_eq_norm] using hz j
    have h2:=mem_ball_zero_iff.1 hv
    nlinarith
  let g(j:ℕ):ℂ→ℂ:=I j∘P j
  have hg(j:ℕ):DifferentiableOn ℂ (g j) (ball (0:ℂ) 1):=
    (hId j).comp ((differentiableOn_const _).add ((differentiableOn_const (r:ℂ)).mul differentiableOn_id)) (hPm j)
  have hgi(j:ℕ):InjOn (g j) (ball (0:ℂ) 1):=by
    intro v hv v' hv' he
    have h: P j v=P j v':=(hIb j).injOn (hPm j hv) (hPm j hv') he
    exact mul_left_cancel₀ hrC (add_left_cancel h)
  have hg0(j:ℕ):g j 0=x:=by
    change I j (z j+(r:ℂ)*0)=x
    rw [mul_zero,add_zero]
    exact (hBij j).injOn.leftInvOn_invFunOn (hXD j)
  have hgEq(j:ℕ)(v:ℂ)(hv:v∈ball (0:ℂ) 1):f^[N j] (g j v)=P j v:=
    (hBij j).surjOn.rightInvOn_invFunOn (hPm j hv)
  have hgR(j:ℕ)(v:ℂ)(hv:v∈ball (0:ℂ) 1):‖f^[N j] (g j v)‖≤‖y‖+2*r:=by
    rw [hgEq j v hv]
    have h:‖P j v-y‖≤2*r:=by
      have he:=norm_add_le (z j-y) ((r:ℂ)*v)
      have h1:‖z j-y‖<r/4:=by simpa only [mem_ball,dist_eq_norm] using hz j
      have h2:=mem_ball_zero_iff.1 hv
      rw [norm_mul,norm_real,Real.norm_of_nonneg hr.le] at he
      change ‖z j+(r:ℂ)*v-y‖≤2*r
      rw [show z j+(r:ℂ)*v-y=(z j-y)+(r:ℂ)*v by ring]
      nlinarith
    linarith [norm_sub_norm_le (P j v) y]
  have hShrink:=actual_inverse_disks_derivative_shrink hd hEmpty hN g hg hgi hg0 hgR
  let q(j:ℕ):ℂ:=(w-z j)/(r:ℂ)
  have hq(j:ℕ):‖q j‖≤1/2:=by
    change ‖(w-z j)/(r:ℂ)‖≤1/2
    rw [norm_div,norm_real,Real.norm_of_nonneg hr.le,div_le_iff₀ hr]
    have h1:‖w-y‖<r/4:=by simpa only [mem_ball,dist_eq_norm] using hw
    have h2:‖z j-y‖<r/4:=by simpa only [mem_ball,dist_eq_norm] using hz j
    have he:=dist_triangle w y (z j)
    rw [dist_comm y (z j),dist_eq_norm w (z j),dist_eq_norm w y,dist_eq_norm (z j) y] at he
    linarith
  have hGout(j:ℕ):g j '' ball (q j) β⊆Kᶜ:=by
    rintro _ ⟨v,hv,rfl⟩ hInK
    have hvD:v∈ball (0:ℂ) 1:=by
      apply mem_ball_zero_iff.2
      have he:=norm_add_le (v-q j) (q j)
      rw [sub_add_cancel] at he
      have hv' : ‖v-q j‖<β:=by simpa only [mem_ball,dist_eq_norm] using hv
      linarith [hq j]
    have hPK:P j v∈K:=hgEq j v hvD ▸ (hKM.iterate (N j)) hInK
    have hv' : ‖v-q j‖<β:=by simpa only [mem_ball,dist_eq_norm] using hv
    have hPε:P j v∈ball w ε:=by
      rw [mem_ball,dist_eq_norm]
      have he:P j v-w=(r:ℂ)*(v-q j):=by
        dsimp [P,q]
        field_simp [hrC] <;> ring
      rw [he,norm_mul,norm_real,Real.norm_of_nonneg hr.le]
      exact (mul_lt_mul_of_pos_left hv' hr).trans_le (by simpa [mul_comm] using hβR)
    exact hεK hPε hPK
  let S(j:ℕ):ℝ:=3*‖deriv (g j) 0‖
  let yHole(j:ℕ):ℂ:=g j (q j)
  have hHole(j:ℕ):=actual_univalent_relative_hole (hg j) (hgi j) (hq j) hβ hβ1 (hGout j)
  refine ⟨β/96,by positivity,S,yHole,fun j=>mul_pos (by norm_num) (hHole j).1,?_,?_⟩
  · simpa [S] using hShrink.const_mul 3
  · intro j
    change ball (g j (q j)) ((β/96)*(3*‖deriv (g j) 0‖))⊆Kᶜ∩closedBall x (3*‖deriv (g j) 0‖)
    rw [show (β/96)*(3*‖deriv (g j) 0‖)=β*‖deriv (g j) 0‖/32 by ring,←hg0 j]
    exact (hHole j).2

/-- Every actual filled point, outside a null set, eventually enters the
chosen true central puzzle cell. The only premise about interior is
explicitly discharged separately by no-wandering/no-periodic-Fatou. -/
theorem actual_ae_enters_central_puzzle {d:ℕ}(hd:2≤d)
    {c b:ℂ}(hc:c∈RepellingInfinite d)(hb:ExactPeriodicPoint d c b 1)
    (hDiv:∃u∈actualLandedPhases d hd c b,∃v∈actualLandedPhases d hd c b,u≠v)
    (hEmpty:interior (filledJuliaSet d c)=∅)
    {R:ℝ}(hR:0<R)(n:ℕ):
    ∀ᵐ x:ℂ,x∈filledJuliaSet d c→∃j:ℕ,(criticalIter d c)^[j] x∈centralPiece hd c b R n:=by
  classical
  let f:=criticalIter d c
  let K:=filledJuliaSet d c
  let E:=⋃j:ℕ,(f^[j])⁻¹' ({b}:Set ℂ)
  have hPre(j:ℕ):((f^[j])⁻¹' ({b}:Set ℂ)).Finite:=by
    induction j with
    | zero=>simpa using finite_singleton b
    | succ j ih=>
      rw [iterate_succ,preimage_comp]
      exact GeneralMultibrot.Levin.finite_preimage_finset (by omega:d>0) c ih
  have hE:E.Countable:=countable_iUnion fun j=>(hPre j).countable
  have hEN:volume E=0:=hE.measure_zero _
  have hAE:∀ᵐ x:ℂ,x∉E:=measure_eq_zero_iff_ae_notMem.1 hEN
  have hKM:MeasurableSet K:=(isClosed_filledJuliaSet hd c).measurableSet
  filter_upwards [hAE,actual_ae_no_exterior_relative_holes hKM] with x hx hPor hxK
  by_contra! hNo
  rcases actual_orbit_open_puzzle_cluster_or_mark hd hc hb hR n hxK with hMark|⟨y,hy,hCl⟩
  · obtain ⟨j,hj⟩:=hMark
    exact hx (mem_iUnion.2 ⟨j,mem_singleton_iff.2 hj⟩)
  · exact hPor hxK (actual_nonentry_relative_holes hd hc hb hDiv hEmpty hR n hxK hNo hy hCl)

end GeneralMultibrot.ActualAKLSNonentryNull
