/-
Actual attracting Fatou component kernel lower inclusion, without
a parameter local-connectivity or hyperbolic-component boundary
regularity assumption.
-/
module
public import GeneralMultibrot.AttractingBasinImmediate
public import GeneralMultibrot.ParabolicCriticalBasin

@[expose] public section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CenterBasinChart GeneralMultibrot.ParabolicCriticalBasin
open GeneralMultibrot.ActualPeriodicParameterLanding

namespace GeneralMultibrot.AttractingBasinKernelInterior

set_option maxHeartbeats 2000000

/-- A trapping return disk is interior to the actual filled set. -/
theorem trapped_ball_interior {d p : ℕ} (hd : 2≤d) (hp : 0<p) (c a : ℂ)
    {r : ℝ} (hr : 0<r)
    (htrap : MapsTo (fun z=>orbitPoint d c z p) (closedBall a r) (closedBall a r)) :
    ball a r⊆interior (filledJuliaSet d c) := by
  apply interior_maximal _ isOpen_ball
  intro z hz
  let F := criticalIter d c
  let R := max (2+‖c‖) (‖a‖+r)
  change IsBounded (range fun n : ℕ=>F^[n] z)
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨R,?_⟩
  rintro w ⟨n,rfl⟩
  have hiter : (F^[p])^[n] z∈closedBall a r :=
    (show MapsTo (F^[p]) (closedBall a r) (closedBall a r) from htrap).iterate n (ball_subset_closedBall hz)
  have hB : ‖(F^[p])^[n] z‖≤R := by
    have h := mem_closedBall_iff_norm.1 hiter
    have h1 := norm_le_norm_sub_add ((F^[p])^[n] z) a
    exact (show ‖(F^[p])^[n] z‖≤‖a‖+r by linarith).trans (le_max_right _ _)
  apply backward_bound hd (c:=c) (N:=p*n-n) (le_max_left _ _)
  have hn : n≤p*n := Nat.le_mul_of_pos_left n hp
  rw [←Function.iterate_add_apply,show p*n-n+n=p*n by omega,Function.iterate_mul]
  exact hB

/-- Strict inward return inclusion is persistent on the fixed compact
physical disk under small parameter variations. -/
theorem attracting_uniform_trap {d p : ℕ} (hd : 2≤d) {c a : ℂ}
    (hp : PeriodicPointOfPeriod d c a p) (hm : ‖cycleMultiplier d c a p‖<1) :
    ∃ r>0,∀ᶠ c' in 𝓝 c,ball a r⊆interior (filledJuliaSet d c') := by
  obtain ⟨r,κ,hr,hκ0,hκ1,hret⟩ := attracting_return_disk hp hm
  let s := r/2
  have hs : 0<s := half_pos hr
  have h0 (z : ℂ) (hz : z∈closedBall a s) : orbitPoint d c z p∈ball a s := by
    have hzr : z∈ball a r := by
      rw [mem_ball_iff_norm]
      exact (mem_closedBall_iff_norm.1 hz).trans_lt (by dsimp [s]; linarith)
    have he := hret z hzr 1
    simp only [Function.iterate_one,pow_one] at he
    rw [mem_ball_iff_norm]
    change ‖(criticalIter d c)^[p] z-a‖<s
    exact he.trans_lt (calc _≤κ*s:=mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) hκ0
                         _<s:=mul_lt_of_lt_one_left hs hκ1)
  have ht : ∀ᶠ c' in 𝓝 c,∀ z∈closedBall a s,orbitPoint d c' z p∈ball a s :=
    (isCompact_closedBall a s).eventually_forall_of_forall_eventually fun z hz=>
      (continuous_orbitPoint_joint d p).continuousAt.eventually (isOpen_ball.mem_nhds (h0 z hz))
  refine ⟨s,hs,?_⟩
  filter_upwards [ht] with c' hc'
  exact trapped_ball_interior hd hp.1 c' a hs (fun z hz=>ball_subset_closedBall (hc' z hz))

/-- Every point of the genuine immediate Fatou component converges to
the actual attracting center under its periodic return. -/
theorem attracting_component_converges {d p : ℕ} (hd : 2≤d) {c a : ℂ}
    (hp : PeriodicPointOfPeriod d c a p) (hm : ‖cycleMultiplier d c a p‖<1) :
    ∀ z∈fatouComponent d c a,Tendsto (fun n : ℕ=>orbitPoint d c z (p*n)) atTop (𝓝 a) := by
  obtain ⟨r,κ,hr,hκ0,hκ1,hret⟩ := attracting_return_disk hp hm
  have haI := attracting_point_interior_filled hd hp hm
  have hUo := fatouComponent_isOpen d c a
  obtain ⟨δ,hδ,hδU⟩ := Metric.isOpen_iff.mp hUo a (mem_connectedComponentIn haI)
  let s := min r δ
  have hs : 0<s := lt_min hr hδ
  have hsub : ball a s⊆fatouComponent d c a := (ball_subset_ball (min_le_right _ _)).trans hδU
  have hconv : ∀ z∈ball a s,Tendsto (fun j : ℕ=>((criticalIter d c)^[p])^[j] z) atTop (𝓝 a) := by
    intro z hz
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hκ0 hκ1
    have hlim : Tendsto (fun n : ℕ=>κ^n*‖z-a‖) atTop (𝓝 0) := by simpa using hpow.mul_const ‖z-a‖
    exact squeeze_zero (fun _=>norm_nonneg _) (hret z (ball_subset_ball (min_le_left _ _) hz)) hlim
  intro z hz
  have h := petal_convergence_on_component hd haI isOpen_ball (mem_ball_self hs) hsub hconv z hz
  simpa only [←Function.iterate_mul,orbitPoint] using h

/-- A compact subset of the original immediate basin eventually lies
inside the true filled-interior of all nearby parameters. -/
theorem compact_persistent_interior {d p : ℕ} (hd : 2≤d) {c a : ℂ}
    (hp : PeriodicPointOfPeriod d c a p) (hm : ‖cycleMultiplier d c a p‖<1)
    {K : Set ℂ} (hK : IsCompact K) (hsub : K⊆fatouComponent d c a) :
    ∀ᶠ c' in 𝓝 c, K⊆interior (filledJuliaSet d c') := by
  obtain ⟨r,hr,htrap⟩ := attracting_uniform_trap hd hp hm
  apply hK.eventually_forall_of_forall_eventually
  intro z hz
  obtain ⟨n,hn⟩ := ((attracting_component_converges hd hp hm z (hsub hz)).eventually (ball_mem_nhds _ hr)).exists
  have hN : ∀ᶠ q : ℂ × ℂ in 𝓝 (c,z),orbitPoint d q.1 q.2 (p*n)∈ball a r :=
    (continuous_orbitPoint_joint d (p*n)).continuousAt.eventually (isOpen_ball.mem_nhds hn)
  have hT : ∀ᶠ q : ℂ × ℂ in 𝓝 (c,z),ball a r⊆interior (filledJuliaSet d q.1) :=
    (continuous_fst.tendsto (c,z)).eventually htrap
  filter_upwards [hN,hT] with q hq hqT
  have h := hqT hq
  change q.2 ∈ (criticalIter d q.1)^[p*n] ⁻¹' interior (filledJuliaSet d q.1) at h
  rwa [iterate_preimage_interior hd q.1] at h

/-- Actual kernel lower inclusion, localized at every original
physical point. No hypothesis on upper kernel convergence is made. -/
theorem attracting_component_kernel_local {ι : Type*} {l : Filter ι}
    {d p : ℕ} (hd : 2≤d) {c₀ a₀ : ℂ}
    (hp : PeriodicPointOfPeriod d c₀ a₀ p) (hm : ‖cycleMultiplier d c₀ a₀ p‖<1)
    {c a : ι→ℂ} (hc : Tendsto c l (𝓝 c₀)) (ha : Tendsto a l (𝓝 a₀)) :
    ∀ z∈fatouComponent d c₀ a₀,∃ r>0,∀ᶠ i in l,ball z r⊆fatouComponent d (c i) (a i) := by
  let U := fatouComponent d c₀ a₀
  have haI := attracting_point_interior_filled hd hp hm
  have haU : a₀∈U := mem_connectedComponentIn haI
  have hUo : IsOpen U := fatouComponent_isOpen _ _ _
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.2 haI
  intro z hz
  obtain ⟨ra,hra,hraU⟩ := Metric.isOpen_iff.mp hUo a₀ haU
  obtain ⟨rz,hrz,hrzU⟩ := Metric.isOpen_iff.mp hUo z hz
  let r := rz/2
  let s := ra/2
  have hr : 0<r := half_pos hrz
  have hs : 0<s := half_pos hra
  have hKa : closedBall a₀ s⊆U := (closedBall_subset_ball (half_lt_self hra)).trans hraU
  have hKz : closedBall z r⊆U := (closedBall_subset_ball (half_lt_self hrz)).trans hrzU
  obtain ⟨γ,hγ⟩ := (hUo.isConnected_iff_isPathConnected.1 hUc).joinedIn a₀ haU z hz
  have hP : range γ⊆U := by rintro _ ⟨t,rfl⟩; exact hγ t
  have hPcompact : IsCompact (range γ) := isCompact_range γ.continuous
  have haa := hc.eventually (compact_persistent_interior hd hp hm (isCompact_closedBall _ _) hKa)
  have hzz := hc.eventually (compact_persistent_interior hd hp hm (isCompact_closedBall _ _) hKz)
  have hpp := hc.eventually (compact_persistent_interior hd hp hm hPcompact hP)
  refine ⟨r,hr,?_⟩
  filter_upwards [haa,hzz,hpp,ha.eventually (ball_mem_nhds _ hs)] with i hiA hiZ hiP hai
  have hA := (convex_closedBall a₀ s).isPreconnected.subset_connectedComponentIn
    (ball_subset_closedBall hai) hiA
  have h0 : a₀∈fatouComponent d (c i) (a i) := hA (mem_closedBall_self hs.le)
  have h0P : a₀∈range γ := ⟨0,γ.source⟩
  have hPconn : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  have hPc : range γ⊆connectedComponentIn (interior (filledJuliaSet d (c i))) a₀ :=
    hPconn.subset_connectedComponentIn h0P hiP
  have hzP : z∈range γ := ⟨1,γ.target⟩
  have hzC : z∈fatouComponent d (c i) (a i) := by
    have he := connectedComponentIn_eq h0
    change z∈connectedComponentIn (interior (filledJuliaSet d (c i))) (a i)
    rw [he]
    exact hPc hzP
  have hZ := (convex_closedBall z r).isPreconnected.subset_connectedComponentIn
    (mem_closedBall_self hr.le) hiZ
  intro w hw
  have hwc := hZ (ball_subset_closedBall hw)
  have he := connectedComponentIn_eq hzC
  change w∈connectedComponentIn (interior (filledJuliaSet d (c i))) (a i)
  rw [he]
  exact hwc

end GeneralMultibrot.AttractingBasinKernelInterior
