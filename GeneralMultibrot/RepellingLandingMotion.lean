module

public import GeneralMultibrot.PreperiodicParameterLanding

@[expose] public section

/-! Actual rational dynamical landing points move continuously on the
parameters with only repelling periodic points and no critical-orbit
repetition. Their identities persist on connected sets by local
uniqueness of the true polynomial secant. -/

open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.RepellingLandingMotion
open DynamicalBoettcherGlobal DynamicalRays
open RationalRayLanding RayPullbackLanding RepellingRayContinuation
open PreperiodicParameterLanding RepellingRayStability

set_option maxHeartbeats 1000000

/-- Parameters with only repelling periodic points and no critical-orbit
repetition; this is the actual repelling infinite-orbit parameter class. -/
def RepellingInfinite (d : ℕ) : Set ℂ :=
  {c | c∈multibrotSet d ∧
    (∀ z : ℂ,∀ n : ℕ,PeriodicPointOfPeriod d c z n → 1<‖cycleMultiplier d c z n‖) ∧
    Function.Injective (criticalOrbit d c)}

theorem critical_orbit_cannot_meet_preperiodic {d : ℕ} {c z : ℂ}
    (hc : c∈RepellingInfinite d) {m n : ℕ} (hn : 0<n)
    (hper : orbitPoint d c (orbitPoint d c z m) n=orbitPoint d c z m) :
    ∀ i : ℕ,criticalOrbit d c i≠z := by
  intro i hi
  have hk : criticalOrbit d c (m+i)=orbitPoint d c z m := by
    change orbitPoint d c 0 (m+i)=_
    rw [orbitPoint_add,orbitPoint_at_critical,hi]
  have hrep := critical_orbit_repetition_from hk hper (j:=m+i) le_rfl
  have hnat := hc.2.2 hrep
  omega

theorem preperiodic_orbit_misses_critical {d : ℕ} {c z : ℂ}
    (hc : c∈RepellingInfinite d) {m n : ℕ} (hn : 0<n)
    (hper : orbitPoint d c (orbitPoint d c z m) n=orbitPoint d c z m) :
    ∀ i : ℕ,orbitPoint d c z i≠0 := by
  intro i he
  let L := max m i
  have hi : i≤L := le_max_right _ _
  have hm : m≤L := le_max_left _ _
  have hL : orbitPoint d c z L=orbitPoint d c 0 (L-i) := by
    calc
      orbitPoint d c z L = orbitPoint d c z ((L-i)+i) := congrArg (orbitPoint d c z) (Nat.sub_add_cancel hi).symm
      _ = _ := by rw [orbitPoint_add,he]
  have hperiod : orbitPoint d c (orbitPoint d c z L) n=orbitPoint d c z L := by
    have h := congrArg (fun w=>orbitPoint d c w (L-m)) hper
    rw [← orbitPoint_add,← orbitPoint_add] at h
    calc
      _ = orbitPoint d c z (n+L) := (orbitPoint_add _ _ _ _ _).symm
      _ = orbitPoint d c z ((L-m)+n+m) := by congr 1; omega
      _ = orbitPoint d c z ((L-m)+m) := by
        simpa [← orbitPoint_add] using h
      _ = _ := by rw [Nat.sub_add_cancel hm]
  rw [hL,orbitPoint_at_critical] at hperiod
  have h1 := critical_orbit_repetition_from (c:=c) (k:=L-i) (j:=L-i) rfl hperiod le_rfl
  have h2 := hc.2.2 h1
  omega

/-- The uniform ray-tail stability of a true rational landing throughout
the repelling infinite-orbit parameter class. -/
theorem persistent_tail_of_repelling_landing {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {c₀ z₀ u : ℂ} (hc₀ : c₀∈RepellingInfinite d)
    (hu : ‖u‖=1) {m n : ℕ} (hn : 0<n) (hphase : (u^(d^m))^(d^n)=u^(d^m))
    (hland : Tendsto (rayPt χ c₀ u) (𝓝[>] 0) (𝓝 z₀)) :
    ∀ ε>0,∃ T>0,∀ᶠ c in 𝓝 c₀,∀ t∈Ioc (greenPotential d c 0) T,‖rayPt χ c u t-z₀‖<ε := by
  have hv : ‖u^(d^m)‖=1 := by simp [norm_pow,hu]
  obtain ⟨w,hfix,hJ,hwland⟩ := periodic_ray_lands hd C hc₀.1 hv hn hphase
  obtain ⟨z,hz,hzJ,hzland⟩ := ray_landing_pullback_iterate hd C hc₀.1 hu m hwland
  have he : z=z₀ := tendsto_nhds_unique hzland hland
  have hw : orbitPoint d c₀ z₀ m=w := he ▸ hz
  have hper : orbitPoint d c₀ (orbitPoint d c₀ z₀ m) n=orbitPoint d c₀ z₀ m := by
    rw [hw]; exact hfix
  have hmiss := preperiodic_orbit_misses_critical hc₀ hn hper
  have hfix' : PeriodicPointOfPeriod d c₀ w n := ⟨hn,hfix⟩
  have hrep := hc₀.2.1 w n hfix'
  have hmu : cycleMultiplier d c₀ z₀ m≠0 := by
    intro h
    obtain ⟨i,hi,he⟩ := (cycleMultiplier_eq_zero_iff hd _ _ _).1 h
    exact hmiss i he
  have hTail := periodic_ray_persistent_tail hd C hc₀.1 hv hn hphase hfix hrep hwland
  exact noncritical_pullback_persistent_tail hd C hc₀.1 hu hw hmu hland hTail

/-- For a fixed eventually periodic phase the actual landing point moves
continuously in the entire repelling infinite-orbit class. -/
theorem exists_continuous_landing {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ}
    (C : GlobalChart d φ χ) {N : Set ℂ} (hN : N⊆RepellingInfinite d)
    {u : ℂ} (hu : ‖u‖=1) {m n : ℕ} (hn : 0<n)
    (hphase : (u^(d^m))^(d^n)=u^(d^m)) :
    ∃ Y : N→ℂ, Continuous Y ∧
      ∀ c : N, Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 (Y c)) ∧
        orbitPoint d c (orbitPoint d c (Y c) m) n=orbitPoint d c (Y c) m ∧
        (∀ i,orbitPoint d c (Y c) i≠0) ∧
        (∀ i,criticalOrbit d c i≠Y c) := by
  have hv : ‖u^(d^m)‖=1 := by simp [norm_pow,hu]
  have hex : ∀ c : N,∃ z : ℂ, Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z) ∧
      orbitPoint d c (orbitPoint d c z m) n=orbitPoint d c z m := by
    intro c
    obtain ⟨w,hfix,hJ,hland⟩ := periodic_ray_lands hd C (hN c.2).1 hv hn hphase
    obtain ⟨z,hz,hzJ,hzland⟩ := ray_landing_pullback_iterate hd C (hN c.2).1 hu m hland
    have he : orbitPoint d c z m=w := hz
    exact ⟨z,hzland,by rw [he]; exact hfix⟩
  choose Y hY using hex
  have hY0 : ∀ c : N,∀ i,orbitPoint d c (Y c) i≠0 :=
    fun c=>preperiodic_orbit_misses_critical (hN c.2) hn (hY c).2
  have hYcrit : ∀ c : N,∀ i,criticalOrbit d c i≠Y c :=
    fun c=>critical_orbit_cannot_meet_preperiodic (hN c.2) hn (hY c).2
  refine ⟨Y,?_,fun c=>⟨(hY c).1,(hY c).2,hY0 c,hYcrit c⟩⟩
  rw [continuous_iff_continuousAt]
  intro c₀
  let z₀ := Y c₀
  let w₀ := orbitPoint d c₀ z₀ m
  have hc₀ := hN c₀.2
  obtain ⟨w,hfix,hJ,hland⟩ := periodic_ray_lands hd C hc₀.1 hv hn hphase
  obtain ⟨z,hz,hzJ,hzland⟩ := ray_landing_pullback_iterate hd C hc₀.1 hu m hland
  have he : z₀=z := tendsto_nhds_unique (hY c₀).1 hzland
  have hw : w₀=w := by rw [show w₀=orbitPoint d c₀ z₀ m from rfl,he]; exact hz
  have hfix' : PeriodicPointOfPeriod d c₀ w n := ⟨hn,hfix⟩
  have hrep := hc₀.2.1 w n hfix'
  have hmu : cycleMultiplier d c₀ z₀ m≠0 := by
    intro h
    obtain ⟨i,hi,he⟩ := (cycleMultiplier_eq_zero_iff hd _ _ _).1 h
    exact hY0 c₀ i he
  have hper := periodic_ray_persistent_tail hd C hc₀.1 hv hn hphase hfix hrep hland
  have htail := noncritical_pullback_persistent_tail hd C hc₀.1 hu
    (show orbitPoint d c₀ z₀ m=w from hw) hmu (hY c₀).1 hper
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨T,hT,hnear⟩ := htail (ε/2) (half_pos hε)
  have hnear' := continuous_subtype_val.continuousAt.tendsto.eventually hnear
  filter_upwards [hnear'] with t ht
  have htM := (hN t.2).1
  have ht0 : greenPotential d t 0=0 := greenPotential_zero_of_mem hd htM
  have hev : ∀ᶠ s in 𝓝[>] (0:ℝ), rayPt χ t u s ∈ closedBall z₀ (ε/2) := by
    filter_upwards [mem_nhdsGT_iff_exists_Ioc_subset.2 ⟨T,hT,Subset.rfl⟩] with s hs
    exact mem_closedBall_iff_norm.2 (ht s (by rw [ht0]; exact hs)).le
  have hmem := isClosed_closedBall.mem_of_tendsto (hY t).1 hev
  exact (mem_closedBall.1 hmem).trans_lt (by linarith)


/-- A fixed return identity at one iterate persists at all later iterates
and for every positive multiple of the return period. -/
theorem preperiodic_return_common {d : ℕ} {c z : ℂ} {m n L k : ℕ}
    (hper : orbitPoint d c (orbitPoint d c z m) n=orbitPoint d c z m)
    (hm : m≤L) :
    orbitPoint d c (orbitPoint d c z L) (n*k)=orbitPoint d c z L := by
  let F := criticalIter d c
  have hfix : F^[n] (F^[m] z)=F^[m] z := hper
  have h1 : F^[n*k] (F^[m] z)=F^[m] z := by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hfix k
  change F^[n*k] (F^[L] z)=F^[L] z
  rw [← Function.iterate_add_apply,show n*k+L=(L-m)+(n*k+m) by omega,
    Function.iterate_add_apply,Function.iterate_add_apply,h1,
    ← Function.iterate_add_apply,Nat.sub_add_cancel hm]

/-- The cycle derivative product factors at each actual intermediate orbit. -/
theorem multiplier_add_factor {d : ℕ} {c z : ℂ} (L k : ℕ) :
    cycleMultiplier d c z (L+k)=
      cycleMultiplier d c (orbitPoint d c z L) k*cycleMultiplier d c z L := by
  have h := (hasDerivAt_orbitPoint d c (orbitPoint d c z L) k).comp z
    (hasDerivAt_orbitPoint d c z L)
  have he : (fun w=>orbitPoint d c (orbitPoint d c w L) k) =
      fun w=>orbitPoint d c w (L+k) := by
    funext w; rw [add_comm L k,orbitPoint_add]
  have h' := h
  change HasDerivAt (fun w=>orbitPoint d c (orbitPoint d c w L) k)
    (cycleMultiplier d c (orbitPoint d c z L) k*cycleMultiplier d c z L) z at h'
  rw [show (fun w=>orbitPoint d c (orbitPoint d c w L) k) = (fun w=>orbitPoint d c w (L+k)) from he] at h'
  exact ((hasDerivAt_orbitPoint d c z (L+k)).deriv).symm.trans h'.deriv

/-- A genuine preperiodic repelling landing point whose preorbit misses
the critical point is a locally unique zero of its common return equation.
The proof uses continuous exact finite polynomial secants. -/
theorem local_unique_preperiodic {d : ℕ} (hd : 2≤d) {c₀ z₀ : ℂ} {L k : ℕ}
    (hrep : 1<‖cycleMultiplier d c₀ (orbitPoint d c₀ z₀ L) k‖)
    (hmiss : ∀ i,orbitPoint d c₀ z₀ i≠0) :
    ∀ᶠ p : ℂ × ℂ × ℂ in 𝓝 (c₀,z₀,z₀),
      orbitPoint d p.1 p.2.1 (L+k)=orbitPoint d p.1 p.2.1 L →
      orbitPoint d p.1 p.2.2 (L+k)=orbitPoint d p.1 p.2.2 L →
      p.2.1=p.2.2 := by
  let Δ := fun p : ℂ × ℂ × ℂ=>secant d p.1 p.2.1 p.2.2 (L+k)-secant d p.1 p.2.1 p.2.2 L
  have hΔ : Continuous Δ := (continuous_secant_joint d (L+k)).sub (continuous_secant_joint d L)
  have hΔ0 : Δ (c₀,z₀,z₀)≠0 := by
    dsimp [Δ]
    rw [secant_diagonal,secant_diagonal,multiplier_add_factor,
      show cycleMultiplier d c₀ (orbitPoint d c₀ z₀ L) k*cycleMultiplier d c₀ z₀ L-cycleMultiplier d c₀ z₀ L =
        (cycleMultiplier d c₀ (orbitPoint d c₀ z₀ L) k-1)*cycleMultiplier d c₀ z₀ L by ring]
    refine mul_ne_zero (sub_ne_zero.mpr ?_) ?_
    · intro h
      rw [h,norm_one] at hrep
      exact lt_irrefl _ hrep
    · intro h
      obtain ⟨i,hi,he⟩ := (cycleMultiplier_eq_zero_iff hd _ _ _).1 h
      exact hmiss i he
  filter_upwards [hΔ.continuousAt.eventually_ne hΔ0] with p hp
  intro h1 h2
  have hA := secant_sub_identity d p.1 p.2.1 p.2.2 (L+k)
  have hB := secant_sub_identity d p.1 p.2.1 p.2.2 L
  rw [h1,h2] at hA
  have hz : (p.2.1-p.2.2)*Δ p=0 := by
    dsimp [Δ]
    linear_combination hB-hA
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp)

/-- Two genuine rational landing motions with potentially different
preperiod and period retain their equality throughout any connected
set of repelling infinite-orbit parameters. -/
theorem landing_coincidence_constant {d : ℕ} (hd : 2≤d) {N : Set ℂ}
    (hcon : IsPreconnected N) (hN : N⊆RepellingInfinite d)
    {Y Y' : N→ℂ} (hY : Continuous Y) (hY' : Continuous Y')
    {m n m' n' : ℕ} (hn : 0<n) (hn' : 0<n')
    (hper : ∀ c : N,orbitPoint d c (orbitPoint d c (Y c) m) n=orbitPoint d c (Y c) m)
    (hper' : ∀ c : N,orbitPoint d c (orbitPoint d c (Y' c) m') n'=orbitPoint d c (Y' c) m')
    (hmiss : ∀ c : N,∀ i,orbitPoint d c (Y c) i≠0)
    {a : N} (ha : Y a=Y' a) (c : N) : Y c=Y' c := by
  have : PreconnectedSpace N := Subtype.preconnectedSpace hcon
  let L := max m m'
  let k := n*n'
  have hk : 0<k := Nat.mul_pos hn hn'
  have hCper : ∀ c : N,orbitPoint d c (orbitPoint d c (Y c) L) k=orbitPoint d c (Y c) L :=
    fun c=>preperiodic_return_common (hper c) (le_max_left _ _)
  have hCper' : ∀ c : N,orbitPoint d c (orbitPoint d c (Y' c) L) k=orbitPoint d c (Y' c) L := by
    intro c
    dsimp [k]
    rw [mul_comm n n']
    exact preperiodic_return_common (hper' c) (le_max_right _ _)
  let A := {c : N | Y c=Y' c}
  have hAc : IsClosed A := isClosed_eq hY hY'
  have hAo : IsOpen A := by
    apply isOpen_iff_mem_nhds.2
    intro c₀ h0
    have h0' : Y c₀=Y' c₀ := h0
    have hp : PeriodicPointOfPeriod d (c₀:ℂ) (orbitPoint d c₀ (Y c₀) L) k := ⟨hk,hCper c₀⟩
    have hrep := (hN c₀.2).2.1 _ _ hp
    have hnear := local_unique_preperiodic hd hrep (hmiss c₀)
    have hmap : Continuous (fun c : N=>((c:ℂ),Y c,Y' c)) :=
      continuous_subtype_val.prodMk (hY.prodMk hY')
    have hT : Tendsto (fun c : N=>((c:ℂ),Y c,Y' c)) (𝓝 c₀)
        (𝓝 ((c₀:ℂ),Y c₀,Y c₀)) := by
      have h := hmap.tendsto c₀
      rw [← h0'] at h
      exact h
    filter_upwards [hT.eventually hnear] with c hc
    apply hc
    · rw [add_comm L k,orbitPoint_add]
      exact hCper c
    · rw [add_comm L k,orbitPoint_add]
      exact hCper' c
  have hAu := IsClopen.eq_univ ⟨hAc,hAo⟩ ⟨a,ha⟩
  have h : c∈A := hAu ▸ mem_univ c
  exact h

end GeneralMultibrot.RepellingLandingMotion
