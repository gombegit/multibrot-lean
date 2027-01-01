/-
Private GeneralMultibrot research development.
Actual finite physical old stars, full rays and inverse branch marking;
general degree version of AL-proof §3.1. No Julia local connectivity.
-/
module
public import GeneralMultibrot.ActualDynamicalRaySectors
public import GeneralMultibrot.ActualFiniteLandingPortrait
public import GeneralMultibrot.RepellingAccessFinish

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualMarkedRaySheet
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualOldStarMarks
set_option maxHeartbeats 1800000

abbrev chi (d : ℕ) (hd : 2≤d) : ℂ × ℂ → ℂ := fun p=>globalChi d hd p.1 p.2

/-- Unit phases of *every* actual external ray landing at x. -/
def phases (d : ℕ) (hd : 2≤d) (c x : ℂ) : Set ℂ :=
  {u | ‖u‖=1 ∧ Tendsto (rayPt (chi d hd) c u) (𝓝[>] 0) (𝓝 x)}

def star (d : ℕ) (hd : 2≤d) (c x : ℂ) : Set ℂ :=
  ⋃ u∈phases d hd c x,closedRay (chi d hd) c u x

def oldCuts (d : ℕ) (hd : 2≤d) (c : ℂ) (X : Set ℂ) : Set ℂ :=
  ⋃ x∈X,star d hd c x

theorem full_phases_finite_nonempty {d p : ℕ} (hd : 2≤d) {c x : ℂ}
    (hc : c∈multibrotSet d) (hp : ExactPeriodicPoint d c x p)
    (hμ : 1<‖cycleMultiplier d c x p‖) :
    (phases d hd c x).Finite ∧ (phases d hd c x).Nonempty := by
  obtain ⟨u,hu,⟨n,hn,hun⟩,hlu⟩ :=
    RepellingAccessibility.repelling_periodic_ray_accessible hd hp.1 (globalChart d hd) hc hp.periodic.2 hμ
  refine ⟨?_,⟨u,hu,hlu⟩⟩
  have hD : 1<d^n := one_lt_pow₀ (by omega : 1<d) hn.ne'
  refine (powerFiber_finite (d^n-1) (by omega) (1:ℂ) one_ne_zero).subset ?_
  intro v hv
  have hμ0 : cycleMultiplier d c x p≠0 := norm_ne_zero_iff.1 (zero_lt_one.trans hμ).ne'
  have h := periodic_anchor_forces_every_landing_phase hd hc hp hμ0 hn hu hv.1 hlu hv.2 hun
  have hv0 : v≠0 := norm_ne_zero_iff.1 (by rw [hv.1];norm_num)
  change v^(d^n-1)=1
  apply mul_right_cancel₀ hv0
  rw [← pow_succ,show d^n-1+1=d^n by omega,h,one_mul]

theorem star_isClosed {d : ℕ} (hd : 2≤d) {c x : ℂ}
    (hc : c∈multibrotSet d) (h : (phases d hd c x).Finite) :
    IsClosed (star d hd c x) :=
  h.isClosed_biUnion fun u hu=>isClosed_closedRay hd (globalChart d hd) hc hu.1 hu.2

theorem star_filled_inter {d : ℕ} (hd : 2≤d) {c x : ℂ}
    (hc : c∈multibrotSet d) (h : (phases d hd c x).Nonempty) :
    filledJuliaSet d c ∩ star d hd c x={x} := by
  ext z;constructor
  · rintro ⟨hz,hs⟩
    obtain ⟨u,hu,hzR⟩ := mem_iUnion₂.1 hs
    rw [← closedRay_inter_filled hd (globalChart d hd) hc hu.1 hu.2]
    exact ⟨hz,hzR⟩
  · obtain ⟨u,hu⟩ := h
    intro hz
    have he := closedRay_inter_filled hd (globalChart d hd) hc hu.1 hu.2
    rw [←he] at hz
    exact ⟨hz.1,mem_iUnion₂.2 ⟨u,hu,hz.2⟩⟩

theorem star_center_mem {d : ℕ} {hd : 2≤d} {c x : ℂ}
    (h : (phases d hd c x).Nonempty) : x∈star d hd c x := by
  obtain ⟨u,hu⟩ := h
  exact mem_iUnion₂.2 ⟨u,hu,Or.inl rfl⟩

/-- Distinct genuine full old stars do not intersect, including
all their exterior arms and landing points. -/
theorem star_disjoint {d : ℕ} (hd : 2≤d) {c x y : ℂ}
    (hc : c∈multibrotSet d) (hxy : x≠y) :
    Disjoint (star d hd c x) (star d hd c y) := by
  refine Set.disjoint_left.2 ?_
  intro z hx hy
  obtain ⟨u,hu,hxu⟩ := mem_iUnion₂.1 hx
  obtain ⟨v,hv,hyv⟩ := mem_iUnion₂.1 hy
  have hxK : x∈filledJuliaSet d c := (isClosed_filledJuliaSet hd c).frontier_subset
    (landing_mem_boundary hd (globalChart d hd) hc hu.1 hu.2)
  have hyK : y∈filledJuliaSet d c := (isClosed_filledJuliaSet hd c).frontier_subset
    (landing_mem_boundary hd (globalChart d hd) hc hv.1 hv.2)
  rcases hxu with hzx|⟨s,hs,rfl⟩
  · rcases hyv with hzy|⟨t,ht,he⟩
    · exact hxy (hzx.symm.trans hzy)
    · exact ray_not_mem_filledJulia hd (globalChart d hd) hc hv.1 ht (he.symm ▸ hzx.symm ▸ hxK)
  · rcases hyv with hzy|⟨t,ht,he⟩
    · exact ray_not_mem_filledJulia hd (globalChart d hd) hc hu.1 hs (hzy.symm ▸ hyK)
    · have hg := congrArg (greenPotential d c) he
      rw [ray_green hd (globalChart d hd) hc hu.1 hs,
        ray_green hd (globalChart d hd) hc hv.1 ht] at hg
      subst t
      have hp := congrArg (globalPhi d hd c) he
      rw [ray_phi hd (globalChart d hd) hc hu.1 hs,
        ray_phi hd (globalChart d hd) hc hv.1 hs] at hp
      have hvu := mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') hp
      subst v
      exact hxy (tendsto_nhds_unique hu.2 hv.2)

theorem oldCuts_isClosed {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ} (hX : X.Finite)
    (h : ∀ x∈X,∃ p,ExactPeriodicPoint d c x p ∧ 1<‖cycleMultiplier d c x p‖) :
    IsClosed (oldCuts d hd c X) :=
  hX.isClosed_biUnion fun x hx=>by
    obtain ⟨p,hp,hμ⟩ := h x hx
    exact star_isClosed hd hc (full_phases_finite_nonempty hd hc hp hμ).1

theorem oldCuts_filled_inter {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ}
    (h : ∀ x∈X,(phases d hd c x).Nonempty) :
    filledJuliaSet d c ∩ oldCuts d hd c X=X := by
  ext z;constructor
  · rintro ⟨hzK,hzC⟩
    obtain ⟨x,hx,hz⟩ := mem_iUnion₂.1 hzC
    have hz' : z∈filledJuliaSet d c∩star d hd c x := ⟨hzK,hz⟩
    rw [star_filled_inter hd hc (h x hx),mem_singleton_iff] at hz'
    exact hz' ▸ hx
  · intro hz
    have hz' : z∈filledJuliaSet d c∩star d hd c z := by
      rw [star_filled_inter hd hc (h z hz)];simp
    exact ⟨hz'.1,mem_iUnion₂.2 ⟨z,hz,hz'.2⟩⟩

/-- Exactly one of the d actual inverse rays of an old star is old:
requires only that the true polynomial permutes the vertices, and
that they avoid the critical value. Every inverse phase genuinely
lands and all d landing roots are distinct. -/
theorem unique_old_inverse_ray {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ}
    (hX : BijOn (criticalIter d c) X X) {y v : ℂ}
    (hy : y∈X) (hyc : y≠c) (hv : v∈phases d hd c y) :
    ∃ e : {u : ℂ // u^d=v} ≃ {z : ℂ // criticalIter d c z=y},
      (∀ u : {u : ℂ // u^d=v},(u:ℂ)∈phases d hd c (e u:ℂ)) ∧
      ∃! u : {u : ℂ // u^d=v},(e u:ℂ)∈X := by
  have hw : y∉criticalValueSet d c 1 := by
    apply not_mem_criticalValueSet_iff.2
    intro j hj hj1
    have : j=1 := by omega
    subst j
    simpa [criticalOrbit,criticalIter,show d≠0 by omega] using hyc
  obtain ⟨E,hE⟩ :=
    exact_iterate_landing_preimages hd (globalChart d hd) hc hv.1 1 hw hv.2
  let A : {u : ℂ // u^d=v} ≃ {u : ℂ // u^(d^1)=v} :=
    Equiv.subtypeEquivRight (fun _=>by rw [pow_one])
  let B : {z : ℂ // (criticalIter d c)^[1] z=y} ≃ {z : ℂ // criticalIter d c z=y} :=
    Equiv.subtypeEquivRight (fun _=>by rw [iterate_one])
  let e := A.trans (E.trans B)
  have he (u : {u : ℂ // u^d=v}) :
      Tendsto (rayPt (chi d hd) c (u:ℂ)) (𝓝[>] 0) (𝓝 (e u:ℂ)) := hE (A u)
  refine ⟨e,?_,?_⟩
  · intro u
    have hu : ‖(u:ℂ)‖=1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega : d≠0)).1
      rw [←norm_pow,u.2,hv.1,one_pow]
    exact ⟨hu,he u⟩
  · obtain ⟨x,hx,hxy⟩ := hX.surjOn hy
    let u := e.symm ⟨x,hxy⟩
    have hu : (e u:ℂ)=x := congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨u,by change (e u:ℂ)∈X;rw [hu];exact hx,?_⟩
    intro w hw
    apply e.injective
    apply Subtype.ext
    rw [hu]
    exact hX.injOn hw hx ((e w).2.trans hxy.symm)

/-- A bush contained in the true filled Julia set and disjoint from old
vertices misses all arms; this is stronger than avoiding chosen rays. -/
theorem bush_disjoint_oldCuts {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X B : Set ℂ}
    (h : ∀ x∈X,(phases d hd c x).Nonempty)
    (hB : B⊆filledJuliaSet d c) (hBX : Disjoint B X) :
    Disjoint B (oldCuts d hd c X) := by
  refine Set.disjoint_left.2 ?_
  intro z hzB hzX
  apply Set.disjoint_left.1 hBX hzB
  rw [← oldCuts_filled_inter hd hc h]
  exact ⟨hB hzB,hzX⟩

end GeneralMultibrot.ActualOldStarMarks
