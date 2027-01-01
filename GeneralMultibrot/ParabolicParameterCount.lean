/-
Exact finite count of actual multiplier-one parameter fibers, without assuming
parameter-ray characteristic grouping or MLC. The proof uses the actual
closed hyperbolic multiplier charts and the verified parent/satellite census.
-/
module

public import GeneralMultibrot.ActualSatelliteExistence
public import GeneralMultibrot.CenterTransversality

@[expose] public section

open Set Filter Topology Metric Function Complex
open scoped BigOperators

namespace GeneralMultibrot

/-- A parabolic parameter which belongs to two actual component closures cannot
have multiplier one at both of their respective periods, unless they are equal. -/
theorem multiplier_one_boundary_component_unique {d m n : ℕ} (hd : 2≤d) {a b x : ℂ}
    (ha : a∈attractingPeriodLocus d m) (hb : b∈attractingPeriodLocus d n)
    (hxA : x∈closure (connectedComponentIn (hyperbolicLocus d) a))
    (hxB : x∈closure (connectedComponentIn (hyperbolicLocus d) b))
    (hm : ∃ w,PeriodicPointOfPeriod d x w m ∧ cycleMultiplier d x w m=1)
    (hn : ∃ w,PeriodicPointOfPeriod d x w n ∧ cycleMultiplier d x w n=1) :
    connectedComponentIn (hyperbolicLocus d) a=connectedComponentIn (hyperbolicLocus d) b := by
  by_contra hne
  obtain ⟨p,q,z,hq,hz,hμ,hopts⟩ :=
    distinct_hyperbolic_closure_meeting_satellite hd ha hb hne hxA hxB
  have hmnorm := Complex.norm_eq_one_of_pow_eq_one hμ.pow_eq_one (by omega)
  have hμne : cycleMultiplier d x z p≠1 := by
    intro he
    have h := (hμ.pow_eq_one_iff_dvd 1).1 (by rw [pow_one,he])
    exact (not_le_of_gt (by omega : 1<q)) (Nat.le_of_dvd (by norm_num) h)
  rcases hopts with ⟨hmP,hnP⟩|⟨hnP,hmP⟩
  · rw [hmP] at hm
    obtain ⟨w,hw,hmw⟩ := hm
    have hnormw : ‖cycleMultiplier d x w p‖≤1 := by rw [hmw,norm_one]
    exact hμne ((nonrepelling_same_period_multiplier_unique hd hz.periodic hw hmnorm.le hnormw).trans hmw)
  · rw [hnP] at hn
    obtain ⟨w,hw,hmw⟩ := hn
    have hnormw : ‖cycleMultiplier d x w p‖≤1 := by rw [hmw,norm_one]
    exact hμne ((nonrepelling_same_period_multiplier_unique hd hz.periodic hw hmnorm.le hnormw).trans hmw)

/-- Every actual n-return multiplier-one parameter belongs to the boundary of an
actual component of period dividing n, whose own boundary multiplier is one. -/
theorem multiplier_one_parameter_has_component {d n : ℕ} (hd : 2≤d) {x z : ℂ}
    (hz : PeriodicPointOfPeriod d x z n) (hm : cycleMultiplier d x z n=1) :
    ∃ (p : ℕ) (a : ℂ),p∣n ∧ a∈attractingPeriodLocus d p ∧
      x∈frontier (connectedComponentIn (hyperbolicLocus d) a) ∧
      PeriodicPointOfPeriod d x z p ∧ cycleMultiplier d x z p=1 := by
  let p₀ := minimalPeriod (criticalIter d x) z
  have hp₀ : ExactPeriodicPoint d x z p₀ := periodicPoint_minimalPeriod hz
  obtain ⟨k,hk⟩ := (show IsPeriodicPt (criticalIter d x) n z from hz.2).minimalPeriod_dvd
  have hk0 : 0<k := by
    by_contra! h
    have he : k=0 := by omega
    rw [he,mul_zero] at hk
    exact hz.1.ne' hk
  let mu := cycleMultiplier d x z p₀
  have hpow : mu^k=1 := by rw [hk,cycleMultiplier_multiple hp₀.periodic] at hm;exact hm
  let q := orderOf mu
  have hq0 : 0<q := (isOfFinOrder_iff_pow_eq_one.2 ⟨k,hk0,hpow⟩).orderOf_pos
  have hprim : IsPrimitiveRoot mu q := IsPrimitiveRoot.orderOf mu
  obtain ⟨l,hl⟩ := (hprim.pow_eq_one_iff_dvd k).1 hpow
  let p := p₀*q
  have hpdiv : p∣n := ⟨l,by rw [hk,hl,Nat.mul_assoc]⟩
  have hp : PeriodicPointOfPeriod d x z p :=
    ⟨Nat.mul_pos hp₀.1 hq0,by
      simpa only [p,orbitPoint,Function.iterate_mul] using
        (Function.iterate_fixed (show (criticalIter d x)^[p₀] z=z from hp₀.periodic.2) q)⟩
  have hmp : cycleMultiplier d x z p=1 := by rw [show p=p₀*q from rfl,cycleMultiplier_multiple hp₀.periodic];exact hprim.pow_eq_one
  have hex : ∃ a∈attractingPeriodLocus d p,x∈closure (connectedComponentIn (hyperbolicLocus d) a) := by
    by_cases hq1 : q=1
    · have hmu1 : mu=1 := by have he := hprim.pow_eq_one; rwa [hq1,pow_one] at he
      have hmuN : ‖cycleMultiplier d x z p₀‖≤1 := by change ‖mu‖≤1;rw [hmu1,norm_one]
      simpa only [p,hq1,mul_one] using nonrepelling_exact_in_same_period_component_closure hd hp₀ hmuN
    · exact actual_satellite_component_exists hd (by omega) hp₀ hprim
  obtain ⟨a,ha,hcl⟩ := hex
  have hnot : x∉connectedComponentIn (hyperbolicLocus d) a := by
    intro hx
    have hattr : HasAttractingCycle d x := connectedComponentIn_subset _ _ hx
    exact attracting_excludes_neutral hd hattr ⟨n,z,hz,by rw [hm,norm_one]⟩
  refine ⟨p,a,hpdiv,ha,?_,hp,hmp⟩
  rw [(isOpen_hyperbolicComponent d a).frontier_eq]
  exact ⟨hcl,hnot⟩


/-- Exact number of distinct actual parameters with an n-return of multiplier one.
This is the number of actual centers of period dividing n times d−1. -/
theorem actual_multiplier_one_parameter_count {d n : ℕ} (hd : 2≤d) (hn : 0<n) :
    ∃ S : Finset ℂ,S.card=(d-1)*d^(n-1) ∧
      ∀ c : ℂ,c∈S ↔ ∃ z,PeriodicPointOfPeriod d c z n ∧ cycleMultiplier d c z n=1 := by
  classical
  obtain ⟨s,hscard,hsmem⟩ := CenterTransversality.distinct_centers_count hd (n-1)
  have hsMem (a : ℂ) : a∈s ↔ criticalOrbit d a n=0 := by
    simpa only [Nat.sub_add_cancel (show 1≤n from hn)] using hsmem a
  let P : s→ℕ := fun a=>minimalPeriod (criticalIter d (a:ℂ)) 0
  have hpn (a : s) : PeriodicPointOfPeriod d (a:ℂ) 0 n := ⟨hn,(hsMem a).1 a.2⟩
  have hcenter (a : s) : IsCenter d (a:ℂ) (P a) := periodicPoint_minimalPeriod (hpn a)
  have hpDiv (a : s) : P a∣n :=
    (show IsPeriodicPt (criticalIter d (a:ℂ)) n 0 from (hpn a).2).minimalPeriod_dvd
  have hL (a : s) : (a:ℂ)∈attractingPeriodLocus d (P a) := ⟨0,hcenter a,by
    rw [(hcenter a).multiplier_zero hd,norm_zero];norm_num⟩
  let A (a : s) : HyperbolicMultiplierChart d (P a) (a:ℂ) :=
    Classical.choice (hyperbolicComponent_biholomorphic_multiplier_chart hd (hL a))
  choose F hF hEq hInj hImg hfront hrel using
    (fun a : s=>(A a).continuous_injective_closedDisk_extension hd (hL a))
  let r := (Levin.powerRoots (d-1) (1:ℂ)).toFinset
  have hrCard : r.card=d-1 := by
    unfold r
    rw [Multiset.toFinset_card_of_nodup (Levin.powerRoots_nodup (by omega) one_ne_zero),
      Levin.powerRoots_card]
  have hrMem (ζ : ℂ) : ζ∈r ↔ ζ^(d-1)=1 := by
    unfold r
    rw [Multiset.mem_toFinset]
    exact Levin.mem_powerRoots_iff (by omega)
  let g : s × r→ℂ := fun v=>F v.1 v.2
  have hζNorm (ζ : r) : ‖(ζ:ℂ)‖=1 :=
    Complex.norm_eq_one_of_pow_eq_one ((hrMem ζ).1 ζ.2) (by omega)
  have hζSphere (ζ : r) : (ζ:ℂ)∈sphere 0 1 := by rw [mem_sphere,dist_zero_right];exact hζNorm ζ
  have hboundary (v : s × r) : g v∈frontier (connectedComponentIn (hyperbolicLocus d) (v.1:ℂ)) := by
    rw [← hfront v.1]
    exact ⟨v.2,hζSphere v.2,rfl⟩
  have hpar (v : s × r) : ∃ z,PeriodicPointOfPeriod d (g v) z (P v.1) ∧
      cycleMultiplier d (g v) z (P v.1)=1 := by
    obtain ⟨z,hz,hm⟩ := hrel v.1 v.2 (sphere_subset_closedBall (hζSphere v.2))
    exact ⟨z,hz,hm.trans ((hrMem v.2).1 v.2.2)⟩
  have hgInj : Injective g := by
    intro u v he
    have hu := hpar u
    have hv := hpar v
    have hxU : g u∈closure (connectedComponentIn (hyperbolicLocus d) (u.1:ℂ)) :=
      frontier_subset_closure (hboundary u)
    have hxV : g u∈closure (connectedComponentIn (hyperbolicLocus d) (v.1:ℂ)) := by rw [he];exact frontier_subset_closure (hboundary v)
    rw [← he] at hv
    have hcomp := multiplier_one_boundary_component_unique hd (hL u.1) (hL v.1) hxU hxV hu hv
    have huH : (u.1:ℂ)∈hyperbolicLocus d := (hcenter u.1).hasAttractingCycle hd
    have hvH : (v.1:ℂ)∈hyperbolicLocus d := (hcenter v.1).hasAttractingCycle hd
    have huHu := mem_connectedComponentIn huH
    have hvHu : (v.1:ℂ)∈connectedComponentIn (hyperbolicLocus d) (u.1:ℂ) := by
      rw [hcomp];exact mem_connectedComponentIn hvH
    have hperiod := attractingPeriod_constant_on_preconnected hd isPreconnected_connectedComponentIn
      (connectedComponentIn_subset _ _) huHu (hL u.1) hvHu
    obtain ⟨w,hw,hmw⟩ := hperiod
    have hpeq : P v.1=P u.1 := exact_attracting_period_unique hd (hcenter v.1) hw
      (by rw [(hcenter v.1).multiplier_zero hd,norm_zero];norm_num) hmw
    have hcv : IsCenter d (v.1:ℂ) (P u.1) := by rw [← hpeq];exact hcenter v.1
    have huZero : attractingMultiplier d (P u.1) (u.1:ℂ)=0 := by
      rw [attractingMultiplier_eq_of_exact_attracting hd (hcenter u.1)
        (by rw [(hcenter u.1).multiplier_zero hd,norm_zero];norm_num),
        (hcenter u.1).multiplier_zero hd]
    have hvZero : attractingMultiplier d (P u.1) (v.1:ℂ)=0 := by
      rw [attractingMultiplier_eq_of_exact_attracting hd hcv
        (by rw [hcv.multiplier_zero hd,norm_zero];norm_num),hcv.multiplier_zero hd]
    have heUV : u.1=v.1 := Subtype.ext
      (((A u.1).center_unique hd huHu huZero).trans ((A u.1).center_unique hd hvHu hvZero).symm)
    have hePow : F u.1 u.2=F u.1 v.2 := by
      change F u.1 u.2=F v.1 v.2 at he
      rwa [← heUV] at he
    exact Prod.ext heUV (Subtype.ext (hInj u.1 (sphere_subset_closedBall (hζSphere u.2))
      (sphere_subset_closedBall (hζSphere v.2)) hePow))
  let S : Finset ℂ := Finset.univ.image g
  have hSCard : S.card=(d-1)*d^(n-1) := by
    unfold S
    rw [Finset.card_image_of_injective _ hgInj,Finset.card_univ,Fintype.card_prod,Fintype.card_coe,
      Fintype.card_coe,hscard,hrCard,mul_comm]
  refine ⟨S,hSCard,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨z,hz,hm⟩ := hpar v
    obtain ⟨k,hk⟩ := hpDiv v.1
    refine ⟨z,⟨hn,?_⟩,?_⟩
    · rw [hk]
      simpa only [orbitPoint,Function.iterate_mul] using
        (Function.iterate_fixed (show (criticalIter d (g v))^[P v.1] z=z from hz.2) k)
    · rw [hk,cycleMultiplier_multiple hz,hm,one_pow]
  · rintro ⟨z,hz,hm⟩
    obtain ⟨p,a,hdiv,ha,hxb,hzp,hmp⟩ := multiplier_one_parameter_has_component hd hz hm
    obtain ⟨b,⟨hbH,hb⟩,_⟩ := hyperbolicComponent_unique_center hd ha
    have hbMem : b∈s := by
      apply (hsMem b).2
      obtain ⟨k,hk⟩ := hdiv
      rw [hk,← orbitPoint_at_critical]
      simpa only [orbitPoint,Function.iterate_mul] using
        (Function.iterate_fixed (show (criticalIter d b)^[p] 0=0 from hb.periodic.2) k)
    let bs : s := ⟨b,hbMem⟩
    have hpeq : P bs=p := hb.2
    have hcomp := connectedComponentIn_eq hbH
    have hxImg : x∈F bs '' sphere 0 1 := by rw [hfront bs,← hcomp];exact hxb
    obtain ⟨ζ,hζ,hζx⟩ := hxImg
    obtain ⟨w,hw,hmw⟩ := hrel bs ζ (sphere_subset_closedBall hζ)
    rw [hζx,hpeq] at hw hmw
    have hζN : ‖ζ‖=1 := by simpa only [mem_sphere,dist_zero_right] using hζ
    have hmwn : ‖cycleMultiplier d x w p‖≤1 := by rw [hmw,norm_pow,hζN,one_pow]
    have hmzn : ‖cycleMultiplier d x z p‖≤1 := by rw [hmp,norm_one]
    have hζpow : ζ^(d-1)=1 := hmw.symm.trans ((nonrepelling_same_period_multiplier_unique hd hw hzp hmwn hmzn).trans hmp)
    let ζr : r := ⟨ζ,(hrMem ζ).2 hζpow⟩
    exact Finset.mem_image.2 ⟨(bs,ζr),Finset.mem_univ _,hζx⟩

end GeneralMultibrot
