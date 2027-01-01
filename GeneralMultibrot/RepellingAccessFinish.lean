module

public import GeneralMultibrot.RepellingAccessPath

@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RationalRayLanding

namespace GeneralMultibrot.RepellingAccessibility

set_option maxHeartbeats 1000000

/-- A connected actual inverse-return connector yields a fixed periodic
phase whose genuine ray lands at the contracting inverse's fixed point. -/
theorem repelling_access_from_connector {d n p : ℕ} (hd : 2≤d) (hn : 0<n) (hp : 0<p)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c x : ℂ}
    (hc : c∈multibrotSet d) {g : ℂ→ℂ} {r L : ℝ} (hL : 1<L)
    (hg : ContinuousOn g (closedBall x r))
    (hinv : ∀ z∈closedBall x r,(criticalIter d c)^[n] (g z)=z)
    (hcon : ∀ z∈closedBall x r,‖g z-x‖≤‖z-x‖/L)
    {P : Set ℂ} (hP : IsPreconnected P)
    (hPext : ∀ z∈P,0<z.re) (hPB : ∀ z∈P,Elog χ c z∈closedBall x r)
    {ζ : ℂ} {κ : ℤ} (hζ : ζ∈P)
    (hTζ : affineTurn d (n*p) κ ζ∈P)
    (hEq : Elog χ c (affineTurn d (n*p) κ ζ)=g^[p] (Elog χ c ζ)) :
    ∃ u : ℂ,‖u‖=1 ∧ u^(d^(n*p))=u ∧ Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 x) := by
  let N := n*p
  let T := affineTurn d N κ
  have hN : 0<N := Nat.mul_pos hn hp
  let v := (κ:ℂ)*(2*Real.pi*I)/((d:ℂ)^N-1)
  let u := Complex.exp v
  have hv : v.re=0 := by
    dsimp [v]
    rw [← ofReal_natCast,← ofReal_pow,← ofReal_one,← ofReal_sub,
      div_eq_mul_inv,← ofReal_inv,mul_comm,re_ofReal_mul]
    simp
  have hu : ‖u‖=1 := by dsimp [u]; rw [norm_exp,hv,Real.exp_zero]
  have hD : 1<(d:ℝ)^N := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hN.ne'
  have hDn : (d:ℂ)^N-1≠0 := by
    rw [← ofReal_natCast,← ofReal_pow,← ofReal_one,← ofReal_sub]
    exact_mod_cast (sub_ne_zero.2 hD.ne')
  have hperiod : u^(d^N)=u := by
    dsimp [u]
    rw [← exp_nat_mul,Nat.cast_pow]
    apply Complex.exp_eq_exp_iff_exists_int.2
    refine ⟨κ,?_⟩
    dsimp [v]
    field_simp
    ring
  obtain ⟨y,_,_,hland⟩ := periodic_ray_lands hd C hc hu hN hperiod
  have hmatch := affine_iterate_matches_inverse hd C hc hL hg hinv hcon hP hPext hPB hζ hTζ hEq
  have hlim : Tendsto (fun k : ℕ=>Elog χ c (T^[k] ζ)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hLp : 1<L^p := one_lt_pow₀ hL hp.ne'
    have ht : Tendsto (fun k : ℕ=>‖Elog χ c ζ-x‖/(L^p)^k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hLp)
    refine squeeze_zero (fun _=>norm_nonneg _) (fun k=>?_) ht
    rw [show T=affineTurn d (n*p) κ from rfl,hmatch k ζ hζ,← pow_mul]
    exact (inverse_iterate_estimate hL hinv hcon (hPB ζ hζ) (p*k)).2.1
  have hv0 : 0<(ζ-v).re := by rw [sub_re,hv,sub_zero]; exact hPext ζ hζ
  have hAng := angular_landing hd C hc hu hv0 hland
  let a : ℕ→ℝ := fun k=>1/(d:ℝ)^(N*k)
  have ha : Tendsto a atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_ ,?_⟩
    · simpa [a,pow_mul] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).div_atTop
          (tendsto_pow_atTop_atTop_of_one_lt hD)
    · filter_upwards with k
      change 0 < 1/(d:ℝ)^(N*k)
      positivity
  have hlim' : Tendsto (fun k : ℕ=>Elog χ c (T^[k] ζ)) atTop (𝓝 y) := by
    apply (hAng.comp ha).congr
    intro k
    change χ (c,Complex.exp ((a k:ℂ)*(ζ-v))*u)=Elog χ c (T^[k] ζ)
    rw [show T^[k] ζ=v+(a k:ℂ)*(ζ-v) from affineTurn_closed_form hd hN κ ζ k]
    unfold Elog
    rw [Complex.exp_add,mul_comm]
  have hxy := tendsto_nhds_unique hlim hlim'
  exact ⟨u,hu,hperiod,hxy ▸ hland⟩

/-- Actual all-degree repelling periodic-point accessibility. Every
repelling point of positive return period has a periodic external ray
landing at it. All auxiliary disk, covering, Koebe, normal-family and
finite-angle landing ingredients are actual verified polynomial facts. -/
theorem repelling_periodic_ray_accessible {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c x : ℂ}
    (hc : c∈multibrotSet d) (hx : orbitPoint d c x n=x)
    (hrep : 1<‖cycleMultiplier d c x n‖) :
    ∃ u : ℂ,‖u‖=1 ∧ (∃ m : ℕ,0<m ∧ u^(d^m)=u) ∧
      Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 x) := by
  have hxJ := repelling_point_frontier hd hn hx hrep
  have hxK : x∈filledJuliaSet d c := by
    have h := frontier_subset_closure hxJ
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  obtain ⟨g,R,hR,L,hL,hg,hinv,hcon,_⟩ := exists_contracting_inverse_disk hd hn hx hrep
  let B := Real.log (Real.pi/2)-Real.pi/4
  have hG : Continuous (greenPotential d c) := by
    exact (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hev : ∀ᶠ z in 𝓝 x,greenPotential d c z<Real.exp B :=
    hG.continuousAt.eventually (gt_mem_nhds
      (show greenPotential d c x<Real.exp B by rw [greenPotential_zero_of_mem_filled hd hxK]; positivity))
  obtain ⟨δ,hδ,hδB⟩ := Metric.mem_nhds_iff.1 hev
  let r := min R δ/2
  have hr : 0<r := by dsimp [r]; positivity
  have hrR : closedBall x r⊆closedBall x R := by
    apply closedBall_subset_closedBall
    dsimp [r]
    linarith [min_le_left R δ]
  have hrδ : closedBall x r⊆ball x δ := by
    apply closedBall_subset_ball
    dsimp [r]
    linarith [min_le_right R δ]
  obtain ⟨w,hwB,hwK⟩ : ∃ w∈ball x r,w∉filledJuliaSet d c := by
    by_contra! h
    have hi := mem_interior.2 ⟨ball x r,h,isOpen_ball,mem_ball_self hr⟩
    exact hxJ.2 (by simpa using hi)
  have hwG := greenPotential_pos_of_not_mem_filled hd hwK
  obtain ⟨u,s,τ,A⟩ := actual_inverse_ray_passages hd hn C hc hr hL
    (hg.mono hrR) (fun z hz=>hinv z (hrR hz)) (fun z hz=>hcon z (hrR hz))
    (fun z hz=>hδB (hrδ hz)) hwB hwG
  obtain ⟨η,hη,hfat⟩ := A.fat hd hn C hc hr hL (show B≤Real.log (Real.pi/2)-Real.pi/4 from le_rfl)
    (fun z hz=>hcon z (hrR hz))
  obtain ⟨p,hp,P,ζ,κ,hP,hζ,hTζ,hPext,hPB,hEq⟩ := A.log_connector hd C hc hL
    (fun z hz=>hinv z (hrR hz)) (fun z hz=>hcon z (hrR hz)) hη hfat
  obtain ⟨phase,hphase,hper,hland⟩ := repelling_access_from_connector hd hn hp C hc hL
    (hg.mono hrR) (fun z hz=>hinv z (hrR hz)) (fun z hz=>hcon z (hrR hz)) hP hPext hPB hζ hTζ hEq
  exact ⟨phase,hphase,⟨n*p,Nat.mul_pos hn hp,hper⟩,hland⟩

end GeneralMultibrot.RepellingAccessibility
