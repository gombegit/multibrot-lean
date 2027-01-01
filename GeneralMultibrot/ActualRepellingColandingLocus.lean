/-
Open actual co-landing locus and relative closedness on the joint
allowed simple periodic-root parameter domain, in every degree.
The actual landing functions are the verified jointly continued rays.
-/
module
public import GeneralMultibrot.PeriodicLandingMonodromy
public import GeneralMultibrot.ActualCoLandingPeriod

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.UnbrokenPeriodicProfile GeneralMultibrot.PeriodicLandingMonodromy
open GeneralMultibrot.PeriodicParameterLanding GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.RepellingRayStability

namespace GeneralMultibrot.ActualRepellingColandingLocus
set_option maxHeartbeats 1500000

def parabolicReturnParameters (d n : ℕ) : Set ℂ :=
  {c | ∃ z,PeriodicPointOfPeriod d c z n ∧ cycleMultiplier d c z n=1}

theorem parabolicReturnParameters_finite {d n : ℕ} (hd : 2≤d) (hn : 0<n) :
    (parabolicReturnParameters d n).Finite :=
  finite_parameters_of_period_multiplier hd hn 1

theorem phase_closure_subset_phase_or_parabolic {d n : ℕ}
    (hd : 2≤d) (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {u : ℂ} (hu : ‖u‖=1) (hn : 0<n) (hp : u^(d^n)=u) :
    closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u)⊆
      phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u∪parabolicReturnParameters d n := by
  obtain ⟨r,hr,hrP,hrL⟩ := actual_periodic_parameter_ray_lands hd E hE hu hn hp
  rw [phaseParameters_eq_ray hd E hE hu,← closedRay_eq_closure hd E hu hrL]
  rintro c (hc|hc)
  · exact Or.inr ((mem_singleton_iff.1 hc).symm ▸ hrP)
  · exact Or.inl hc

theorem actual_landingDomain_open {d n : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {u : ℂ} (hu : ‖u‖=1) (hn : 0<n) (hp : u^(d^n)=u) :
    IsOpen (LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u n) := by
  let S := parabolicReturnParameters d n
  let R := fun i : Fin n=>closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2)
    (u^(d^i.val)))
  have hS : IsClosed S := (parabolicReturnParameters_finite hd hn).isClosed
  have hR : IsClosed (⋃ i : Fin n,R i) := isClosed_iUnion_of_finite fun i=>isClosed_closure
  have hEq : LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u n =
      (S ∪ ⋃ i : Fin n,R i)ᶜ := by
    ext c
    constructor
    · intro hc
      intro hcX
      rcases hcX with hcS|hcR
      · exact hc.2 hcS
      · obtain ⟨i,hi⟩ := mem_iUnion.1 hcR
        have hui : ‖u^(d^i.val)‖=1 := by rw [norm_pow,hu,one_pow]
        have hpi : (u^(d^i.val))^(d^n)=u^(d^i.val) := by rw [← pow_mul,mul_comm,pow_mul,hp]
        rcases phase_closure_subset_phase_or_parabolic hd E hE hui hn hpi hi with hi'|hi'
        · exact hc.1 i.val hi'
        · exact hc.2 hi'
    · intro hc
      refine ⟨?_,fun hs=>hc (Or.inl hs)⟩
      intro i hi
      rw [periodic_phase_mod hd hp i] at hi
      exact hc (Or.inr (mem_iUnion.2 ⟨⟨i%n,Nat.mod_lt _ hn⟩,subset_closure hi⟩))
  rw [hEq]
  exact (hS.union hR).isOpen_compl

/-- Co-landing of the two actual period-n phase rays, away from the
finite set of multiplier-one period-n parameters. -/
def repellingColandingLocus (d : ℕ) (hd : 2≤d) (n : ℕ) (u v : ℂ) : Set ℂ :=
  {c | c∈LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u n ∧
    c∈LandingDomain d (fun p=>globalPhi d hd p.1 p.2) v n ∧
    ∃ z,PeriodicPointOfPeriod d c z n ∧ 1<‖cycleMultiplier d c z n‖ ∧
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c u n) (𝓝[>] 0) (𝓝 z) ∧
      Tendsto (actualPeriodicRay d (fun p=>globalChi d hd p.1 p.2) c v n) (𝓝[>] 0) (𝓝 z)}

/-- The actual co-landing locus is open in the physical parameter plane,
and closed relative to the joint allowed simple periodic-root domain. -/
theorem actual_repellingColanding_open_relative_closed {d n : ℕ} (hd : 2≤d)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (hn : 0<n)
    (hpu : u^(d^n)=u) (hpv : v^(d^n)=v) :
    IsOpen (repellingColandingLocus d hd n u v) ∧
    closure (repellingColandingLocus d hd n u v) ∩
      (LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u n ∩
        LandingDomain d (fun p=>globalPhi d hd p.1 p.2) v n)⊆
      repellingColandingLocus d hd n u v := by
  classical
  let C := globalChart d hd
  let D := LandingDomain d (fun p=>globalPhi d hd p.1 p.2) u n
  let D' := LandingDomain d (fun p=>globalPhi d hd p.1 p.2) v n
  let U := D∩D'
  let S := repellingColandingLocus d hd n u v
  obtain ⟨Y,hY,hYspec⟩ := exists_continuous_periodic_landing_all_parameters hd C hu hn hpu
  obtain ⟨Z,hZ,hZspec⟩ := exists_continuous_periodic_landing_all_parameters hd C hv hn hpv
  let Y₀ : ℂ→ℂ := fun c=>if h : c∈D then Y ⟨c,h⟩ else 0
  let Z₀ : ℂ→ℂ := fun c=>if h : c∈D' then Z ⟨c,h⟩ else 0
  have hY₀ (c : ℂ) (hc : c∈D) : Y₀ c=Y ⟨c,hc⟩ := dite_eq_left hc
  have hZ₀ (c : ℂ) (hc : c∈D') : Z₀ c=Z ⟨c,hc⟩ := dite_eq_left hc
  have hYc : ContinuousOn Y₀ D := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact hY.congr (fun c=>(hY₀ c c.2).symm)
  have hZc : ContinuousOn Z₀ D' := by
    apply continuousOn_iff_continuous_domRestrict.2
    exact hZ.congr (fun c=>(hZ₀ c c.2).symm)
  have hDo : IsOpen D := actual_landingDomain_open hd E hE hu hn hpu
  have hD'o : IsOpen D' := actual_landingDomain_open hd E hE hv hn hpv
  have hUo : IsOpen U := hDo.inter hD'o
  have hEq (c : ℂ) : c∈S↔c∈U ∧ Y₀ c=Z₀ c := by
    constructor
    · rintro ⟨hc,hc',z,hz,hr,hlu,hlv⟩
      have hYu := (hYspec ⟨c,hc⟩).2.2
      have hZv := (hZspec ⟨c,hc'⟩).2.2
      have h1 := tendsto_nhds_unique hYu hlu
      have h2 := tendsto_nhds_unique hZv hlv
      exact ⟨⟨hc,hc'⟩,by rw [hY₀ c hc,hZ₀ c hc',h1,h2]⟩
    · rintro ⟨⟨hc,hc'⟩,he⟩
      have H := hYspec ⟨c,hc⟩
      have H' := hZspec ⟨c,hc'⟩
      rw [hY₀ c hc,hZ₀ c hc'] at he
      exact ⟨hc,hc',Y ⟨c,hc⟩,H.1,H.2.1,H.2.2,he.symm ▸ H'.2.2⟩
  refine ⟨isOpen_iff_mem_nhds.2 ?_,?_⟩
  · intro c hc
    obtain ⟨huc,hcYZ⟩ := (hEq c).1 hc
    have hYcc := hYc.continuousAt (hDo.mem_nhds huc.1)
    have hZcc := hZc.continuousAt (hD'o.mem_nhds huc.2)
    let F := fun b=>secant d b (Y₀ b) (Z₀ b) n
    have hFc : ContinuousAt F c :=
      (continuous_secant_joint d n).continuousAt.comp (continuousAt_id.prodMk (hYcc.prodMk hZcc))
    have hFne : F c≠1 := by
      dsimp [F]
      rw [hcYZ,secant_diagonal,hZ₀ c huc.2]
      exact fun he=>huc.2.2 ⟨Z ⟨c,huc.2⟩,(hZspec ⟨c,huc.2⟩).1,he⟩
    filter_upwards [hUo.mem_nhds huc,hFc.tendsto.eventually_ne hFne] with b hb hne
    refine (hEq b).2 ⟨hb,?_⟩
    by_contra he
    apply hne
    have hsec := secant_sub_identity d b (Y₀ b) (Z₀ b) n
    have hYfix : orbitPoint d b (Y₀ b) n=Y₀ b := by rw [hY₀ b hb.1];exact (hYspec ⟨b,hb.1⟩).1.2
    have hZfix : orbitPoint d b (Z₀ b) n=Z₀ b := by rw [hZ₀ b hb.2];exact (hZspec ⟨b,hb.2⟩).1.2
    rw [hYfix,hZfix] at hsec
    apply mul_left_cancel₀ (sub_ne_zero.2 he)
    exact hsec.symm.trans (mul_one _).symm
  · rintro c ⟨hc,huc⟩
    refine (hEq c).2 ⟨huc,?_⟩
    by_contra he
    have hYcc := hYc.continuousAt (hDo.mem_nhds huc.1)
    have hZcc := hZc.continuousAt (hD'o.mem_nhds huc.2)
    have hne : ∀ᶠ b in 𝓝 c,Y₀ b≠Z₀ b := (hYcc.sub hZcc).tendsto.eventually_ne (sub_ne_zero.2 he) |>.mono
      (fun b h=>sub_ne_zero.1 h)
    obtain ⟨b,hb,hb'⟩ := mem_closure_iff_nhds.1 hc _ hne
    exact hb ((hEq b).1 hb').2

end GeneralMultibrot.ActualRepellingColandingLocus
