/- Saturated finite ray census implies the unique actual
two-ray multiplier-one boundary attachment of each nonmain component.
Adapted from the exact checked census, preserving the actual roots.
-/
module
public import GeneralMultibrot.ActualCenterRayWitness
noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.UnramifiedRaySwitch GeneralMultibrot.PowerCovering
open GeneralMultibrot.PeriodicParameterLanding GeneralMultibrot.ActualPeriodicParameterLanding
open GeneralMultibrot.ActualParabolicPhasePeriod GeneralMultibrot.PeriodicParameterExclusion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ParabolicParameterPhaseExact
open GeneralMultibrot.ActualLocalBranchSwitch GeneralMultibrot.UnbrokenPeriodicProfile
open GeneralMultibrot.PeriodicRayCensusReduction
namespace GeneralMultibrot.ActualRootDoubleRayUnique
set_option maxHeartbeats 2000000
theorem finite_extra_double_fiber_support {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    {f : X→Y} (hf : Surjective f) {g : Z→Y} (hg : Injective g)
    (hcard : Fintype.card X=Fintype.card Y+Fintype.card Z)
    (hExtra : ∀ z : Z,∃ a b : X,a≠b ∧ f a=g z ∧ f b=g z) :
    ∀ y:Y, (∃ a b:X,a≠b ∧ f a=y ∧ f b=y)→ y∈range g := by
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
  intro y hy
  by_contra hnot
  have hsingle:∀ x:X,f x=y→x=L y:=by
    intro x hx
    obtain ⟨a,rfl⟩:=hBij.surjective x
    rcases a with a|b
    · change f (L a)=y at hx
      rw [hL] at hx
      exact congrArg L hx
    · change f (M b)=y at hx
      rw [hM] at hx
      exact False.elim (hnot ⟨b,hx⟩)
  obtain ⟨a,b,hab,ha,hb⟩:=hy
  exact hab ((hsingle a ha).trans (hsingle b hb).symm)

theorem actual_two_ray_boundary_unique
    {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    (E : ExteriorData d) (hE : ∀ c,E.chart c=parameterPhi d hd c)
    {a₀ x y:ℂ} (hc₀:IsCenter d a₀ n) (hN:1<n)
    (hx:x∈closure (connectedComponentIn (hyperbolicLocus d) a₀))
    (hy:y∈closure (connectedComponentIn (hyperbolicLocus d) a₀))
    (hxpar:∃ z,PeriodicPointOfPeriod d x z n ∧ cycleMultiplier d x z n=1)
    (hypar:∃ z,PeriodicPointOfPeriod d y z n ∧ cycleMultiplier d y z n=1)
    (hxR:∃ u v,u≠v ∧ PeriodicLanded E x u ∧ PeriodicLanded E x v)
    (hyR:∃ u v,u≠v ∧ PeriodicLanded E y u ∧ PeriodicLanded E y v):
    x=y := by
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
  have hWitness:∀ a:r,∃ c∈closure (connectedComponentIn (hyperbolicLocus d) (a:ℂ)),
      (∃ z,PeriodicPointOfPeriod d c z (P a) ∧ cycleMultiplier d c z (P a)=1) ∧
      (∃ u v,u≠v ∧ PeriodicLanded E c u ∧ PeriodicLanded E c v) ∧
      ((a:ℂ)=a₀→c=x):=by
    intro a
    by_cases he:(a:ℂ)=a₀
    · have hpEq:P a=n:=by unfold P;rw [he];exact hc₀.2
      exact ⟨x,by rw [he];exact hx,by rw [hpEq];exact hxpar,hxR,fun _=>rfl⟩
    · obtain ⟨c,hc,hcpar,hcR⟩:=ActualCenterRayWitness.actual_all_center_characteristic_witness hd E hE
        (a:ℂ) (P a) (hcenter a) (hp2 a)
      exact ⟨c,hc,hcpar,hcR,fun h=>(he h).elim⟩
  choose b hb hpar hExtra hbEq using hWitness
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
  let Y:S:=⟨y,(hSm y).2 hypar⟩
  obtain ⟨u,v,huv,hu,hv⟩:=hyR
  obtain ⟨U₁,hU₁,hUF₁⟩:=hPreimage Y u hu
  obtain ⟨U₂,hU₂,hUF₂⟩:=hPreimage Y v hv
  have hU12:U₁≠U₂:=fun e=>huv (hU₁.symm.trans ((congrArg Subtype.val e).trans hU₂))
  obtain ⟨a,ha⟩:=finite_extra_double_fiber_support hfs hg hcard hExtra' Y ⟨U₁,U₂,hU12,hUF₁,hUF₂⟩
  have he:b a=y:=congrArg Subtype.val ha
  have hL0:a₀∈attractingPeriodLocus d n:=⟨0,hc₀,by rw [hc₀.multiplier_zero hd,norm_zero];norm_num⟩
  have hComp:=multiplier_one_boundary_component_unique hd (hL a) hL0 (he ▸ hb a) hy (he ▸ hpar a) hypar
  have haH:(a:ℂ)∈hyperbolicLocus d:=(hcenter a).hasAttractingCycle hd
  have h0H:a₀∈hyperbolicLocus d:=hc₀.hasAttractingCycle hd
  have haIn:=mem_connectedComponentIn haH
  have h0In:a₀∈connectedComponentIn (hyperbolicLocus d) (a:ℂ):=hComp.symm ▸ mem_connectedComponentIn h0H
  obtain ⟨z,hz,hmz⟩:=attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) haIn (hL a) h0In
  have hpEq:n=P a:=exact_attracting_period_unique hd hc₀ hz
    (by rw [hc₀.multiplier_zero hd,norm_zero];norm_num) hmz
  obtain ⟨z₀,hz₀,hUnique⟩:=hyperbolicComponent_unique_center hd (hL a)
  have ha0:(a:ℂ)=a₀:=(hUnique (a:ℂ) ⟨haIn,hcenter a⟩).trans (hUnique a₀ ⟨h0In,hpEq ▸ hc₀⟩).symm
  exact (hbEq a ha0).symm.trans he


end GeneralMultibrot.ActualRootDoubleRayUnique
