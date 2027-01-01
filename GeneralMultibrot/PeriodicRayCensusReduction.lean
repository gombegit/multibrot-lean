/- Exact finite ray-fiber census reduced to one extra boundary ray pair
per nonmain component. The final currently open primitive witness is
an explicit assumption; all combinatorics and actual counts below are
proved, not an assumed two-ray upper bound. -/
module
public import GeneralMultibrot.ParabolicParameterPhaseExact
public import GeneralMultibrot.ParabolicParameterCount
public import GeneralMultibrot.ActualLocalBranchSwitch

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.PowerCovering
open GeneralMultibrot.PeriodicParameterLanding GeneralMultibrot.ActualPeriodicParameterLanding
open GeneralMultibrot.ActualParabolicPhasePeriod GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParabolicParameterPhaseExact
open GeneralMultibrot.ActualLocalBranchSwitch GeneralMultibrot.UnbrokenPeriodicProfile

namespace GeneralMultibrot.PeriodicRayCensusReduction
set_option maxHeartbeats 1500000

/-- A finite surjective map with |codomain|+|marked points| exact
source cardinal and an extra distinct preimage at each marked
point (marked points injective) has no fibers of size >2. -/
theorem finite_extra_fibers_at_most_two {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {f : X→Y} (hf : Surjective f) {g : Z→Y} (hg : Injective g)
    (hcard : Fintype.card X=Fintype.card Y+Fintype.card Z)
    (hExtra : ∀ z : Z,∃ a b : X,a≠b ∧ f a=g z ∧ f b=g z) :
    ∀ y : Y,∃ a b : X,∀ x : X,f x=y→x=a∨x=b := by
  classical
  choose L hL using hf
  have he (z : Z) : ∃ x : X,x≠L (g z) ∧ f x=g z := by
    obtain ⟨a,b,hab,ha,hb⟩ := hExtra z
    by_cases h : a=L (g z)
    · exact ⟨b,by rw [← h];exact hab.symm,hb⟩
    · exact ⟨a,h,ha⟩
  choose M hMne hM using he
  let G : Y ⊕ Z→X := Sum.elim L M
  have hG : Injective G := by
    intro u v hu
    rcases u with a|b <;> rcases v with a'|b'
    · have hh := congrArg f hu
      change f (L a)=f (L a') at hh
      rw [hL,hL] at hh
      exact congrArg Sum.inl hh
    · have hh := congrArg f hu
      change f (L a)=f (M b') at hh
      rw [hL,hM] at hh
      change L a=M b' at hu
      rw [hh] at hu
      exact (hMne b' hu.symm).elim
    · have hh := congrArg f hu
      change f (M b)=f (L a') at hh
      rw [hM,hL] at hh
      change M b=L a' at hu
      rw [← hh] at hu
      exact (hMne b hu).elim
    · have hh := congrArg f hu
      change f (M b)=f (M b') at hh
      rw [hM,hM] at hh
      exact congrArg Sum.inr (hg hh)
  have hBij : Bijective G := (Fintype.bijective_iff_injective_and_card G).2 ⟨hG,by rw [Fintype.card_sum,hcard]⟩
  intro y
  by_cases h : ∃ z,g z=y
  · obtain ⟨z,hz⟩ := h
    refine ⟨L y,M z,fun x hx=>?_⟩
    obtain ⟨a,rfl⟩ := hBij.surjective x
    rcases a with a|b
    · change f (L a)=y at hx
      rw [hL] at hx
      exact Or.inl (congrArg L hx)
    · change f (M b)=y at hx
      rw [hM,← hz] at hx
      exact Or.inr (congrArg M (hg hx))
  · refine ⟨L y,L y,fun x hx=>?_⟩
    obtain ⟨a,rfl⟩ := hBij.surjective x
    rcases a with a|b
    · change f (L a)=y at hx
      rw [hL] at hx
      exact Or.inl (congrArg L hx)
    · change f (M b)=y at hx
      rw [hM] at hx
      exact False.elim (h ⟨b,hx⟩)

/-- If a periodic ray lands at a parameter having a multiplier-one
n-return, its phase period divides n, not merely some unknown period. -/
theorem landed_phase_return_of_multiplier_one {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {c u b : ℂ} (hfix : PeriodicPointOfPeriod d c b n)
    (hμ : cycleMultiplier d c b n=1)
    (hRay : PeriodicLanded E c u) : u^(d^n)=u := by
  obtain ⟨hu,⟨m,hm,hper⟩,hland⟩ := hRay
  let F : ℂ→ℂ := fun z=>z^d
  have hP : IsPeriodicPt F m u := by
    change (fun z : ℂ=>z^d)^[m] u=u
    rw [iterate_phase_power,hper]
  let q := minimalPeriod F u
  have hq : 0<q := hP.minimalPeriod_pos hm
  have hqp : u^(d^q)=u := by
    have h := Function.iterate_minimalPeriod (f:=F) (x:=u)
    simpa only [F,iterate_phase_power] using h
  have hmin (j : ℕ) (hj : 0<j) (hjq : j<q) : u^(d^(0+j))≠u^(d^0) := by
    intro he
    have hJ : IsPeriodicPt F j u := by
      change (fun z : ℂ=>z^d)^[j] u=u
      rw [iterate_phase_power]
      simpa using he
    exact (not_le_of_gt hjq) (Nat.le_of_dvd hj hJ.minimalPeriod_dvd)
  have hc : c∈multibrotSet d := ray_landing_mem hd E hu hland
  have hcl : c∈closure (phaseParameters d (fun p=>globalPhi d hd p.1 p.2) u) := by
    apply mem_closure_of_tendsto hland
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact actual_parameter_ray_in_phase hd E hE hu ht
  obtain ⟨_,hBasin⟩ := actual_parabolic_cluster_has_exact_basin_period hd (globalChart d hd) hc hu hcl
    hn hfix.2 hμ hq (l:=0) (by simpa using hqp) hmin
  obtain ⟨_,hperN,_,_⟩ := ParabolicBasinPeriod.actual_criticalValue_basin_converges hd hn hfix.2 hμ
  have hdiv : q∣n := (hBasin n).mp hperN
  have he : IsPeriodicPt F n u := (Function.isPeriodicPt_iff_minimalPeriod_dvd).2 hdiv
  change (fun z : ℂ=>z^d)^[n] u=u at he
  rwa [iterate_phase_power] at he

/-- The only missing geometric input for the full n-return ray
census is a multiplier-one boundary parameter with at least two
periodic rays for every nonmain hyperbolic center. Given that
explicit input, all actual periodic landing fibers have at most
two phases. This proves the actual counting reduction, including
the center/marked-root injectivity and both exact cardinalities. -/
theorem actual_periodic_ray_fibers_at_most_two_of_center_witness
    {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    (hWitness : ∀ (a : ℂ) (p : ℕ),IsCenter d a p→1<p→
      ∃ c∈closure (connectedComponentIn (hyperbolicLocus d) a),
        (∃ z,PeriodicPointOfPeriod d c z p ∧ cycleMultiplier d c z p=1) ∧
        ∃ u v,u≠v ∧ PeriodicLanded E c u ∧ PeriodicLanded E c v) :
    ∀ c : ℂ,(∃ z,PeriodicPointOfPeriod d c z n ∧ cycleMultiplier d c z n=1)→
      ∃ u v : ℂ,∀ w : ℂ,PeriodicLanded E c w→w=u∨w=v := by
  classical
  obtain ⟨s,hsc,hsm⟩ := CenterTransversality.distinct_centers_count hd (n-1)
  have hs (a : ℂ) : a∈s ↔ criticalOrbit d a n=0 := by
    simpa only [Nat.sub_add_cancel (show 1≤n from hn)] using hsm a
  have hzero (j : ℕ) : criticalOrbit d 0 j=0 := by
    induction j with
    | zero=>simp
    | succ j ih=>rw [criticalOrbit_succ,ih,zero_pow (by omega : d≠0),add_zero]
  have h0s : (0:ℂ)∈s := (hs 0).2 (hzero n)
  let r := s.erase (0:ℂ)
  have hrc : r.card=d^(n-1)-1 := by rw [Finset.card_erase_of_mem h0s,hsc]
  obtain ⟨S,hSc,hSm⟩ := actual_multiplier_one_parameter_count hd hn
  let Q := d^n-1
  have hdN : 1<d^n := one_lt_pow₀ (by omega : 1<d) hn.ne'
  have hQ : 0<Q := by dsimp [Q]; omega
  let U : Set ℂ := {u|u^Q=1}
  have hUfin : U.Finite := powerFiber_finite Q hQ 1 one_ne_zero
  letI : Fintype U := hUfin.fintype
  have hUc : Fintype.card U=Q := by
    rw [← Nat.card_eq_fintype_card]
    exact powerFiber_natCard Q hQ 1 one_ne_zero
  have hNorm (u : U) : ‖(u:ℂ)‖=1 := Complex.norm_eq_one_of_pow_eq_one u.2 hQ.ne'
  have hPer (u : U) : (u:ℂ)^(d^n)=(u:ℂ) := by
    rw [show d^n=Q+1 by dsimp [Q];omega,pow_succ,u.2,one_mul]
  have hUmem {u : ℂ} (hu : ‖u‖=1) (hper : u^(d^n)=u) : u∈U := by
    have h0 : u≠0 := by intro he; rw [he,norm_zero] at hu; norm_num at hu
    change u^Q=1
    apply mul_right_cancel₀ h0
    rw [one_mul,← pow_succ,show Q+1=d^n by dsimp [Q];omega,hper]
  have hEx (u : U) : ∃ c : S,Tendsto (rayPt E (u:ℂ)) (𝓝[>] 0) (𝓝 (c:ℂ)) := by
    obtain ⟨c,hc,hpar,hland⟩ := actual_periodic_parameter_ray_lands hd E hE (hNorm u) hn (hPer u)
    exact ⟨⟨c,(hSm c).2 hpar⟩,hland⟩
  choose f hf using hEx
  have hPreimage (c : S) (u : ℂ) (hu : PeriodicLanded E (c:ℂ) u) : ∃ a : U,(a:ℂ)=u ∧ f a=c := by
    obtain ⟨z,hz,hμ⟩ := (hSm c).1 c.2
    have he := landed_phase_return_of_multiplier_one hd hn E hE hz hμ hu
    let a : U := ⟨u,hUmem hu.1 he⟩
    exact ⟨a,rfl,Subtype.ext (tendsto_nhds_unique (hf a) hu.2.2)⟩
  have hfs : Surjective f := by
    intro c
    obtain ⟨z,hz,hμ⟩ := (hSm c).1 c.2
    obtain ⟨u,hu⟩ := parabolic_parameter_has_periodic_ray hd E hE hz hμ
    obtain ⟨a,_,ha⟩ := hPreimage c u hu
    exact ⟨a,ha⟩
  let P : r→ℕ := fun a=>minimalPeriod (criticalIter d (a:ℂ)) 0
  have hps (a : r) : (a:ℂ)∈s := Finset.mem_of_mem_erase a.2
  have hpn (a : r) : PeriodicPointOfPeriod d (a:ℂ) 0 n := ⟨hn,(hs a).1 (hps a)⟩
  have hcenter (a : r) : IsCenter d (a:ℂ) (P a) := periodicPoint_minimalPeriod (hpn a)
  have hpDiv (a : r) : P a∣n := (show IsPeriodicPt (criticalIter d (a:ℂ)) n 0 from (hpn a).2).minimalPeriod_dvd
  have hp2 (a : r) : 1<P a := by
    by_contra! hle
    have hp0 := (hcenter a).1
    have hp1 : P a=1 := by omega
    have he := (hcenter a).periodic.2
    rw [hp1] at he
    change (0:ℂ)^d+(a:ℂ)=0 at he
    rw [zero_pow (by omega : d≠0),zero_add] at he
    exact (Finset.ne_of_mem_erase a.2) he
  have hL (a : r) : (a:ℂ)∈attractingPeriodLocus d (P a) := ⟨0,hcenter a,by
    rw [(hcenter a).multiplier_zero hd,norm_zero];norm_num⟩
  choose b hb hpar hExtra using fun a : r=>hWitness a (P a) (hcenter a) (hp2 a)
  have hbS (a : r) : b a∈S := by
    apply (hSm _).2
    obtain ⟨z,hz,hμ⟩ := hpar a
    obtain ⟨k,hk⟩ := hpDiv a
    refine ⟨z,⟨hn,?_⟩,?_⟩
    · rw [hk]
      exact (show IsPeriodicPt (criticalIter d (b a)) (P a) z from hz.2).mul_const k
    · rw [hk,cycleMultiplier_multiple hz,hμ,one_pow]
  let g : r→S := fun a=>⟨b a,hbS a⟩
  have hg : Injective g := by
    intro a a' h
    have he : b a=b a' := congrArg Subtype.val h
    have hb' : b a∈closure (connectedComponentIn (hyperbolicLocus d) (a':ℂ)) := he.symm ▸ hb a'
    have hp' := hpar a'
    rw [← he] at hp'
    have hComp := multiplier_one_boundary_component_unique hd (hL a) (hL a') (hb a) hb' (hpar a) hp'
    have haH : (a:ℂ)∈hyperbolicLocus d := (hcenter a).hasAttractingCycle hd
    have ha'H : (a':ℂ)∈hyperbolicLocus d := (hcenter a').hasAttractingCycle hd
    have haIn := mem_connectedComponentIn haH
    have ha'In : (a':ℂ)∈connectedComponentIn (hyperbolicLocus d) (a:ℂ) := hComp.symm ▸ mem_connectedComponentIn ha'H
    obtain ⟨w,hw,hmw⟩ := attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) haIn (hL a) ha'In
    have hpeq : P a'=P a := exact_attracting_period_unique hd (hcenter a') hw
      (by rw [(hcenter a').multiplier_zero hd,norm_zero];norm_num) hmw
    obtain ⟨z,hz,hUnique⟩ := hyperbolicComponent_unique_center hd (hL a)
    apply Subtype.ext
    have h₁ := hUnique (a:ℂ) ⟨haIn,hcenter a⟩
    have h₂ := hUnique (a':ℂ) ⟨ha'In,hpeq ▸ hcenter a'⟩
    exact h₁.trans h₂.symm
  have hExtra' (a : r) : ∃ x y : U,x≠y ∧ f x=g a ∧ f y=g a := by
    obtain ⟨u,v,huv,hu,hv⟩ := hExtra a
    obtain ⟨x,hx,hxf⟩ := hPreimage (g a) u hu
    obtain ⟨y,hy,hyf⟩ := hPreimage (g a) v hv
    exact ⟨x,y,fun he=>huv (hx.symm.trans ((congrArg Subtype.val he).trans hy)),hxf,hyf⟩
  have hcard : Fintype.card U=Fintype.card S+Fintype.card r := by
    rw [hUc,Fintype.card_coe,Fintype.card_coe,hSc,hrc]
    dsimp [Q]
    have he : d^n=d^(n-1)*d := by
      conv_lhs=>rw [← Nat.sub_add_cancel (show 1≤n by omega),pow_succ]
    rw [he, Nat.sub_mul,one_mul,mul_comm d (d^(n-1))]
    have hpos : 0<d^(n-1) := pow_pos (by omega) _
    have hle : d^(n-1)≤d*d^(n-1) := Nat.le_mul_of_pos_left _ (by omega)
    have hmul : d^(n-1)*d=d*d^(n-1) := Nat.mul_comm _ _
    rw [hmul]
    omega
  intro c hc
  let y : S := ⟨c,(hSm c).2 hc⟩
  obtain ⟨u,v,h⟩ := finite_extra_fibers_at_most_two hfs hg hcard hExtra' y
  refine ⟨u,v,fun w hw=>?_⟩
  obtain ⟨x,hx,hxf⟩ := hPreimage y w hw
  exact (h x hxf).imp (fun he=>hx.symm.trans (congrArg Subtype.val he)) (fun he=>hx.symm.trans (congrArg Subtype.val he))

end GeneralMultibrot.PeriodicRayCensusReduction
