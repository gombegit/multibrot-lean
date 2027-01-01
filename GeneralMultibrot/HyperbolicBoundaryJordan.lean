/-
Actual closed normalized multiplier chart injectivity in every unicritical degree:
local multiplier uniqueness, nonrepelling-cycle uniqueness, and compact phase continuation.
No Mandelbrot local connectivity is assumed.
-/
module

public import GeneralMultibrot.LocalPeriodicMultiplier
public import GeneralMultibrot.HyperbolicBoundaryChart

@[expose] public section

open Set Filter Topology Metric Function Complex
open scoped BigOperators

namespace GeneralMultibrot
open GeneralMultibrot.LocalPeriodicMultiplier

/-- The exact-period multiplier of a nonrepelling periodic iterate is nonrepelling. -/
theorem exact_multiplier_le_of_iterate_multiplier_le {d n : ℕ} {c z : ℂ}
    (hz : PeriodicPointOfPeriod d c z n) (hm : ‖cycleMultiplier d c z n‖≤1) :
    ‖cycleMultiplier d c z (minimalPeriod (criticalIter d c) z)‖≤1 := by
  let p := minimalPeriod (criticalIter d c) z
  have hp : ExactPeriodicPoint d c z p := periodicPoint_minimalPeriod hz
  obtain ⟨k,hk⟩ := (show IsPeriodicPt (criticalIter d c) n z from hz.2).minimalPeriod_dvd
  have hk0 : k≠0 := by intro he;rw [he,mul_zero] at hk;exact hz.1.ne' hk
  rw [hk,cycleMultiplier_multiple hp.periodic,norm_pow] at hm
  by_contra! h
  exact (not_lt_of_ge hm) (one_lt_pow₀ h hk0)

/-- Nonrepelling uniqueness stated for arbitrary positive periods, not only exact periods. -/
theorem nonrepelling_periodic_iterates_same_orbit {d p q : ℕ} (hd : 2≤d) {c z w : ℂ}
    (hz : PeriodicPointOfPeriod d c z p) (hw : PeriodicPointOfPeriod d c w q)
    (hmz : ‖cycleMultiplier d c z p‖≤1) (hmw : ‖cycleMultiplier d c w q‖≤1) :
    ∃ i : ℕ,orbitPoint d c z i=w :=
  LevinMixed.nonrepelling_cycles_same_orbit hd (periodicPoint_minimalPeriod hz)
    (periodicPoint_minimalPeriod hw) (exact_multiplier_le_of_iterate_multiplier_le hz hmz)
    (exact_multiplier_le_of_iterate_multiplier_le hw hmw)

/-- Nonrepelling multipliers of the same positive iterate at one parameter agree. -/
theorem nonrepelling_same_period_multiplier_unique {d p : ℕ} (hd : 2≤d) {c z w : ℂ}
    (hz : PeriodicPointOfPeriod d c z p) (hw : PeriodicPointOfPeriod d c w p)
    (hmz : ‖cycleMultiplier d c z p‖≤1) (hmw : ‖cycleMultiplier d c w p‖≤1) :
    cycleMultiplier d c z p=cycleMultiplier d c w p := by
  obtain ⟨i,hi⟩ := nonrepelling_periodic_iterates_same_orbit hd hz hw hmz hmw
  rw [← hi,cycleMultiplier_periodic_shift hz]

/-- Compact phase continuation: all nearby bounded nonrepelling p-cycles have some phase
near the prescribed nonrepelling phase of the limiting parameter. -/
theorem eventual_nonrepelling_cycle_has_nearby_phase {d p : ℕ} (hd : 2≤d) {c z : ℂ}
    (hz : PeriodicPointOfPeriod d c z p) (hm : ‖cycleMultiplier d c z p‖≤1)
    {U : Set (ℂ × ℂ)} (hU : U∈𝓝 (c,z)) :
    ∀ᶠ t in 𝓝 c,∀ w : ℂ,PeriodicPointOfPeriod d t w p →
      ‖cycleMultiplier d t w p‖≤1 → ‖w‖≤2 →
      ∃ i : ℕ,(t,orbitPoint d t w i)∈U := by
  obtain ⟨V,hVU,hVopen,hVmem⟩ := _root_.eventually_nhds_iff.mp hU
  let G : Set (ℂ × ℂ) := ⋃ i : ℕ,(fun v : ℂ × ℂ=>(v.1,orbitPoint d v.1 v.2 i)) ⁻¹' V
  have hG : IsOpen G := by
    apply isOpen_iUnion
    intro i
    exact hVopen.preimage (continuous_fst.prodMk (continuous_orbitPoint_joint d i))
  let K : Set (ℂ × ℂ) := (closedBall c 1 ×ˢ closedBall (0:ℂ) 2) ∩
    {v | orbitPoint d v.1 v.2 p=v.2} ∩ {v | ‖cycleMultiplier d v.1 v.2 p‖≤1}
  have hK : IsCompact K :=
    (((isCompact_closedBall c 1).prod (isCompact_closedBall (0:ℂ) 2)).inter_right
      (isClosed_eq (continuous_orbitPoint_joint d p) continuous_snd)).inter_right
      (isClosed_le (continuous_cycleMultiplier_joint d p).norm continuous_const)
  let S : Set ℂ := Prod.fst '' (K \ G)
  have hS : IsClosed S := ((hK.inter_right hG.isClosed_compl).image continuous_fst).isClosed
  have hcn : c∉S := by
    rintro ⟨v,⟨hv,hvg⟩,hv0⟩
    have hp : PeriodicPointOfPeriod d c v.2 p := ⟨hz.1,by rw [← hv0];exact hv.1.2⟩
    have hmp : ‖cycleMultiplier d c v.2 p‖≤1 := by rw [← hv0];exact hv.2
    obtain ⟨i,hi⟩ := nonrepelling_periodic_iterates_same_orbit hd hp hz hmp hm
    apply hvg
    apply mem_iUnion.2
    refine ⟨i,?_⟩
    change (v.1,orbitPoint d v.1 v.2 i)∈V
    rwa [hv0,hi]
  have hn : Sᶜ∈𝓝 c := hS.isOpen_compl.mem_nhds hcn
  have hb : ball c 1∈𝓝 c := ball_mem_nhds _ (by norm_num)
  filter_upwards [hn,hb] with t ht htb w hw hmw hbnd
  have hv : (t,w)∈K := ⟨⟨⟨ball_subset_closedBall htb,mem_closedBall_zero_iff.2 hbnd⟩,hw.2⟩,hmw⟩
  have hgood : (t,w)∈G := by
    by_contra hn
    exact ht ⟨(t,w),⟨hv,hn⟩,rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.1 hgood
  exact ⟨i,hVU _ hi⟩


/-- The normalized radial parameter path tends to the actual continuous boundary value. -/
theorem radial_multiplier_path_tendsto {F : ℂ→ℂ}
    (hF : ContinuousOn F (closedBall (0:ℂ) 1)) {x : ℂ} (hx : ‖x‖=1) :
    Tendsto (fun t : ℝ=>F ((t:ℂ)*x)) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 (F x)) := by
  have hrad : Continuous (fun t : ℝ=>(t:ℂ)*x) := by fun_prop
  have ht : Tendsto (fun t : ℝ=>(t:ℂ)*x) (𝓝[Ioo (0:ℝ) 1] 1) (𝓝 x) := by
    simpa only [ofReal_one,one_mul] using
      (hrad.tendsto (1:ℝ)).mono_left nhdsWithin_le_nhds
  have hin : ∀ᶠ t : ℝ in 𝓝[Ioo (0:ℝ) 1] 1,(t:ℂ)*x∈closedBall 0 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply mem_closedBall_zero_iff.2
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le,hx,mul_one]
    exact ht.2.le
  exact (hF x (mem_closedBall_zero_iff.2 hx.le)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht hin)

/-- Actual exact attracting phases on a normalized radial path can be selected inside any
pair-neighborhood of the limiting nonrepelling cycle. -/
theorem HyperbolicMultiplierChart.eventual_radial_phase {d p : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall 0 1))
    (hEq : EqOn F A.ψ (ball 0 1))
    {x z : ℂ} (hx : ‖x‖=1) (hz : PeriodicPointOfPeriod d (F x) z p)
    (hm : ‖cycleMultiplier d (F x) z p‖≤1)
    {U : Set (ℂ × ℂ)} (hU : U∈𝓝 (F x,z)) :
    ∀ᶠ t : ℝ in 𝓝[Ioo (0:ℝ) 1] 1,∃ w : ℂ,
      (F ((t:ℂ)*x),w)∈U ∧ ExactPeriodicPoint d (F ((t:ℂ)*x)) w p ∧
      cycleMultiplier d (F ((t:ℂ)*x)) w p=((t:ℂ)*x)^(d-1) := by
  let H := connectedComponentIn (hyperbolicLocus d) c
  have hcH : c∈hyperbolicLocus d := by
    obtain ⟨w,hw,hμ⟩ := hc
    exact ⟨p,w,hw.periodic,hμ⟩
  have hperiod : H⊆attractingPeriodLocus d p :=
    attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hcH) hc
  have hnear := eventual_nonrepelling_cycle_has_nearby_phase hd hz hm hU
  have hlim := radial_multiplier_path_tendsto hF hx
  filter_upwards [self_mem_nhdsWithin,hlim.eventually hnear] with t ht hnt
  have hrin : (t:ℂ)*x∈ball 0 1 := by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le,hx,mul_one]
    exact ht.2
  have htH : F ((t:ℂ)*x)∈H := by rw [hEq hrin];exact A.ψ_maps hrin
  obtain ⟨w,hw,hμ⟩ := hperiod htH
  have hbound : ‖w‖≤2 :=
    norm_periodicPoint_over_hyperbolicComponent_closure hd (subset_closure htH) hw.periodic
  obtain ⟨i,hi⟩ := hnt w hw.periodic hμ.le hbound
  let a := F ((t:ℂ)*x)
  have hper : w∈periodicPts (criticalIter d a) := mk_mem_periodicPts hw.1 hw.periodic.2
  have hmi := minimalPeriod_apply_iterate hper i
  have hw' : ExactPeriodicPoint d a (orbitPoint d a w i) p :=
    ⟨hw.1,hmi.trans hw.2⟩
  have hmEq : cycleMultiplier d a (orbitPoint d a w i) p=cycleMultiplier d a w p :=
    cycleMultiplier_periodic_shift hw.periodic i
  have hA : attractingMultiplier d p a=((t:ℂ)*x)^(d-1) := by dsimp [a];rw [hEq hrin];exact A.normalize _ hrin
  exact ⟨orbitPoint d a w i,hi,hw',hmEq.trans ((attractingMultiplier_eq_of_exact_attracting hd hw hμ).symm.trans hA)⟩

/-- Any actual continuous extension carrying the normalized boundary multiplier relation
is injective on the entire closed disk. -/
theorem HyperbolicMultiplierChart.closedDisk_extension_injective {d p : ℕ} (hd : 2≤d)
    {c : ℂ} (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c)
    {F : ℂ→ℂ} (hF : ContinuousOn F (closedBall 0 1))
    (hEq : EqOn F A.ψ (ball 0 1))
    (hfront : F '' sphere 0 1=frontier (connectedComponentIn (hyperbolicLocus d) c))
    (hrel : ∀ ζ∈closedBall (0:ℂ) 1,∃ z : ℂ,
      PeriodicPointOfPeriod d (F ζ) z p ∧ cycleMultiplier d (F ζ) z p=ζ^(d-1)) :
    InjOn F (closedBall 0 1) := by
  let H := connectedComponentIn (hyperbolicLocus d) c
  have hH : IsOpen H := isOpen_hyperbolicComponent d c
  have hsphere (x : ℂ) (hx : x∈closedBall 0 1) (hxb : x∉ball 0 1) :
      x∈sphere 0 1 := by
    rw [mem_sphere,dist_zero_right]
    have h1 := mem_closedBall_zero_iff.1 hx
    have h2 : ¬‖x‖<1 := fun he=>hxb (mem_ball_zero_iff.2 he)
    exact le_antisymm h1 (le_of_not_gt h2)
  have hbnd_notH (x : ℂ) (hx : x∈sphere 0 1) : F x∉H := by
    have he : F x∈frontier H := by rw [← hfront];exact ⟨x,hx,rfl⟩
    rw [hH.frontier_eq] at he
    exact he.2
  intro x hx y hy hxy
  by_cases hxb : x∈ball 0 1
  · by_cases hyb : y∈ball 0 1
    · exact A.left_inverse.injOn hxb hyb ((hEq hxb).symm.trans (hxy.trans (hEq hyb)))
    · exact False.elim (hbnd_notH y (hsphere y hy hyb) (hxy ▸ (hEq hxb).symm ▸ A.ψ_maps hxb))
  · by_cases hyb : y∈ball 0 1
    · exact False.elim (hbnd_notH x (hsphere x hx hxb) (hxy.symm ▸ (hEq hyb).symm ▸ A.ψ_maps hyb))
    · have hxs := hsphere x hx hxb
      have hys := hsphere y hy hyb
      have hxn : ‖x‖=1 := by simpa only [mem_sphere,dist_zero_right] using hxs
      have hyn : ‖y‖=1 := by simpa only [mem_sphere,dist_zero_right] using hys
      obtain ⟨z,hz,hmz⟩ := hrel x hx
      obtain ⟨z',hz',hmz'⟩ := hrel y hy
      have hmnorm : ‖cycleMultiplier d (F x) z p‖=1 := by rw [hmz,norm_pow,hxn,one_pow]
      have hmnorm' : ‖cycleMultiplier d (F y) z' p‖=1 := by rw [hmz',norm_pow,hyn,one_pow]
      rw [← hxy] at hz' hmz' hmnorm'
      have hμeq : x^(d-1)=y^(d-1) := hmz.symm.trans
        ((nonrepelling_same_period_multiplier_unique hd hz hz' hmnorm.le hmnorm'.le).trans hmz')
      obtain ⟨U,hU,hUnique⟩ := local_neutral_multiplier_parameter_unique hd hz hmnorm
      have hyz : PeriodicPointOfPeriod d (F y) z p := by rwa [← hxy]
      have hym : ‖cycleMultiplier d (F y) z p‖≤1 := by rw [← hxy];exact hmnorm.le
      have hUy : U∈𝓝 (F y,z) := by rwa [← hxy]
      have hRx := A.eventual_radial_phase hd hc hF hEq hxn hz hmnorm.le hU
      have hRy := A.eventual_radial_phase hd hc hF hEq hyn hyz hym hUy
      have hall : ∀ᶠ t : ℝ in 𝓝[Ioo (0:ℝ) 1] 1,x=y := by
        filter_upwards [self_mem_nhdsWithin,hRx,hRy] with t ht htx hty
        obtain ⟨u,hu,hxu,hμx⟩ := htx
        obtain ⟨v,hv,hyv,hμy⟩ := hty
        have hμ : cycleMultiplier d (F ((t:ℂ)*x)) u p=cycleMultiplier d (F ((t:ℂ)*y)) v p := by
          rw [hμx,hμy,mul_pow,mul_pow,hμeq]
        have he := hUnique _ hu _ hv hxu hyv hμ
        have htxB : (t:ℂ)*x∈ball 0 1 := by
          rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le,hxn,mul_one]
          exact ht.2
        have htyB : (t:ℂ)*y∈ball 0 1 := by
          rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1.le,hyn,mul_one]
          exact ht.2
        rw [hEq htxB,hEq htyB] at he
        exact mul_left_cancel₀ (ofReal_ne_zero.mpr ht.1.ne') (A.left_inverse.injOn htxB htyB he)
      have hcl : (1:ℝ)∈closure (Ioo (0:ℝ) 1) := by
        rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]
        exact right_mem_Icc.2 (by norm_num)
      have : (𝓝[Ioo (0:ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      exact eventually_const.mp hall


/-- Every actual normalized multiplier chart has an injective continuous closed-disk
extension with the correct full image and boundary image. -/
theorem HyperbolicMultiplierChart.continuous_injective_closedDisk_extension {d p : ℕ}
    (hd : 2≤d) {c : ℂ} (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c) :
    ∃ F : ℂ→ℂ,ContinuousOn F (closedBall 0 1) ∧ EqOn F A.ψ (ball 0 1) ∧
      InjOn F (closedBall 0 1) ∧
      F '' closedBall 0 1=closure (connectedComponentIn (hyperbolicLocus d) c) ∧
      F '' sphere 0 1=frontier (connectedComponentIn (hyperbolicLocus d) c) ∧
      (∀ ζ∈closedBall (0:ℂ) 1,∃ z : ℂ,
        PeriodicPointOfPeriod d (F ζ) z p ∧ cycleMultiplier d (F ζ) z p=ζ^(d-1)) := by
  obtain ⟨F,hF,hEq,hImg,hfront,hrel⟩ := A.continuous_closedDisk_extension hd hc
  exact ⟨F,hF,hEq,A.closedDisk_extension_injective hd hc hF hEq hfront hrel,hImg,hfront,hrel⟩

/-- A compact domain continuously and injectively mapped onto its specified image
is homeomorphic to that image. -/
theorem exists_homeomorph_of_injOn_compact {S T : Set ℂ} (hS : IsCompact S)
    {f : ℂ→ℂ} (hf : ContinuousOn f S) (hinj : InjOn f S) (him : f '' S=T) :
    Nonempty (S ≃ₜ T) := by
  classical
  let g : S→T := fun x=>⟨f x,by rw [← him];exact ⟨x,x.2,rfl⟩⟩
  have hcont : Continuous g := hf.restrict.subtype_mk _
  have hj : Injective g := by
    intro a b he
    apply Subtype.ext
    exact hinj a.2 b.2 (congrArg Subtype.val he)
  have hsur : Surjective g := by
    intro y
    have hy : y.val∈f '' S := by rw [him];exact y.2
    obtain ⟨x,hx,he⟩ := hy
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let e := Equiv.ofBijective g ⟨hj,hsur⟩
  haveI : CompactSpace S := isCompact_iff_compactSpace.1 hS
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f:=e) hcont⟩

/-- The closure of every actual hyperbolic component is topologically a closed disk. -/
theorem HyperbolicMultiplierChart.closedDisk_homeomorphism {d p : ℕ}
    (hd : 2≤d) {c : ℂ} (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c) :
    Nonempty ((closedBall (0:ℂ) 1 : Set ℂ) ≃ₜ
      (closure (connectedComponentIn (hyperbolicLocus d) c))) := by
  obtain ⟨F,hF,hEq,hinj,hImg,hfront,hrel⟩ := A.continuous_injective_closedDisk_extension hd hc
  exact exists_homeomorph_of_injOn_compact (isCompact_closedBall _ _) hF hinj hImg

/-- Jordan boundary theorem for every actual degree-d hyperbolic component:
its frontier is homeomorphic to the unit circle. -/
theorem HyperbolicMultiplierChart.jordan_boundary {d p : ℕ}
    (hd : 2≤d) {c : ℂ} (hc : c∈attractingPeriodLocus d p) (A : HyperbolicMultiplierChart d p c) :
    Nonempty ((sphere (0:ℂ) 1 : Set ℂ) ≃ₜ
      (frontier (connectedComponentIn (hyperbolicLocus d) c))) := by
  obtain ⟨F,hF,hEq,hinj,hImg,hfront,hrel⟩ := A.continuous_injective_closedDisk_extension hd hc
  exact exists_homeomorph_of_injOn_compact (isCompact_sphere _ _)
    (hF.mono sphere_subset_closedBall) (hinj.mono sphere_subset_closedBall) hfront

end GeneralMultibrot
