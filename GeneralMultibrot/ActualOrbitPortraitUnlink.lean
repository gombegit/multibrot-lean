/-
Actual degree-d unlinked landing-angle portraits and exact d-fold
rotational copies, verified using true Green rays and the existing
Janiszewski angular separation construction.
-/
module
public import GeneralMultibrot.ActualCoLandingPeriod
public import GeneralMultibrot.ActualDynamicalSectorSeparation
public import GeneralMultibrot.ActualDynamicalRayOrder

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.PowerCovering

namespace GeneralMultibrot.ActualOrbitPortraitUnlink
set_option maxHeartbeats 1000000

theorem physicalStrip_eq_angle_ray {d : ℕ} (hd : 2≤d) (c : ℂ) (θ t : ℝ) :
    physicalStrip hd c (t,θ)=rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ) t := by
  unfold physicalStrip stripExp rayPt phaseAngle
  have h : stripComplex (t,θ)=(t:ℂ)+(2*π*θ:ℝ)*I := by
    apply Complex.ext <;> simp [stripComplex]
  rw [h,exp_add,← ofReal_exp]

theorem completedRay_disjoint_of_distinct_land {d : ℕ} (hd : 2≤d)
    {c x y : ℂ} (hc : c∈multibrotSet d) (hxy : x≠y)
    {α β : ℝ} (ha : α∈landingAngles d hd c x) (hb : β∈landingAngles d hd c y) :
    Disjoint (actualClosedRay hd c α x) (actualClosedRay hd c β y) := by
  have ha' : Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>] 0) (𝓝 x) := by simp only [physicalStrip_eq_angle_ray];exact ha
  have hb' : Tendsto (fun t=>physicalStrip hd c (t,β)) (𝓝[>] 0) (𝓝 y) := by simp only [physicalStrip_eq_angle_ray];exact hb
  rw [Set.disjoint_left]
  rintro z ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
  have hg := congrArg (greenPotential d c) he
  rw [completedRay_green hd hc hb' t ht,completedRay_green hd hc ha' s hs] at hg
  subst t
  rcases hs.eq_or_lt with he0|hs0
  · subst s
    exact hxy (by simpa [completedRay,extendLanding] using he.symm)
  · simp only [completedRay,extendLanding,ite_eq_left hs0] at he
    obtain ⟨_,n,hn⟩ := (physicalStrip_fibers hd hc (q:=(s,β)) (q':=(s,α)) hs0 hs0).1 he
    have hp : phaseAngle α=phaseAngle β := phaseAngle_eq_iff.2 ⟨n,hn⟩
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle α)) (𝓝[>] 0) (𝓝 x) at ha
    rw [hp] at ha
    exact hxy (tendsto_nhds_unique ha hb)

theorem completedRay_preconnected {d : ℕ} (hd : 2≤d) {c x : ℂ}
    (hc : c∈multibrotSet d) {α : ℝ} (ha : α∈landingAngles d hd c x) :
    IsPreconnected (actualClosedRay hd c α x) := by
  have ha' : Tendsto (fun t=>physicalStrip hd c (t,α)) (𝓝[>] 0) (𝓝 x) := by simp only [physicalStrip_eq_angle_ray];exact ha
  exact isPreconnected_Ici.image _ (completedRay_continuous hd hc ha').continuousOn

/-- Distinct actual landing points cannot have alternating angular pairs. -/
theorem actual_unlink_real {d : ℕ} (hd : 2≤d) {c x y : ℂ}
    (hc : c∈multibrotSet d) (hxy : x≠y)
    {A B α β : ℝ} (hAB : A<B) (hB : B<A+1)
    (ha : A∈landingAngles d hd c x) (hb : B∈landingAngles d hd c x)
    (hc' : α∈landingAngles d hd c y) (hd' : β∈landingAngles d hd c y)
    (hα : α∈Ioo A B) (hβ : β∈Ioo B (A+1)) : False := by
  have hA : Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x) := by simp only [physicalStrip_eq_angle_ray];exact ha
  have hB' : Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x) := by simp only [physicalStrip_eq_angle_ray];exact hb
  let S := actualClosedRay hd c α y ∪ actualClosedRay hd c β y
  have hyα : y∈actualClosedRay hd c α y := ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hyβ : y∈actualClosedRay hd c β y := ⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  have hS : IsPreconnected S := (completedRay_preconnected hd hc hc').union y hyα hyβ (completedRay_preconnected hd hc hd')
  have hSα : physicalStrip hd c (1,α)∈S := Or.inl ⟨1,by norm_num,by simp [completedRay,extendLanding]⟩
  have hSβ : physicalStrip hd c (1,β)∈S := Or.inr ⟨1,by norm_num,by simp [completedRay,extendLanding]⟩
  have hOff : S⊆(actualClosedRay hd c A x ∪ actualClosedRay hd c B x)ᶜ := by
    rintro z (hz|hz) (ht|ht)
    · exact Set.disjoint_left.1 (completedRay_disjoint_of_distinct_land hd hc hxy ha hc') ht hz
    · exact Set.disjoint_left.1 (completedRay_disjoint_of_distinct_land hd hc hxy hb hc') ht hz
    · exact Set.disjoint_left.1 (completedRay_disjoint_of_distinct_land hd hc hxy ha hd') ht hz
    · exact Set.disjoint_left.1 (completedRay_disjoint_of_distinct_land hd hc hxy hb hd') ht hz
  exact actual_ray_pair_separates_angular_sides hd hc hAB hB hα hβ one_pos one_pos hA hB' hS hSα hSβ hOff

theorem physical_ray_rotation {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    (θ : ℝ) (j : ℤ) (s : ℝ) :
    pr d hd c (θ+(j:ℝ)/d) s=phaseAngle ((j:ℝ)/d)*pr d hd c θ s := by
  let η : ℝ := (j:ℝ)/d
  let a := pr d hd c (θ+η)
  let b := pr d hd c θ
  let R : ℝ→ℂ := fun t=>a t/b t
  have hd0 : (d:ℝ)≠0 := by exact_mod_cast (show d≠0 by omega)
  have hD : (d:ℝ)*η=j := by unfold η;field_simp
  have hzero (t : ℝ) : b t≠0 := by
    intro he
    have hK : b t∈filledJuliaSet d c := by
      rw [he]
      exact (mem_multibrotSet_iff_bounded d c).1 hc
    exact ray_not_mem_filledJulia hd (globalChart d hd) hc (norm_phaseAngle θ) (Real.exp_pos t) hK
  have hpow (t : ℝ) : (R t)^d=1 := by
    have hmapA := map_ray hd (globalChart d hd) hc (norm_phaseAngle (θ+η)) (Real.exp_pos t)
    have hmapB := map_ray hd (globalChart d hd) hc (norm_phaseAngle θ) (Real.exp_pos t)
    have hph : phaseAngle (θ+η)^d=phaseAngle θ^d := by
      rw [← phaseAngle_pow,← phaseAngle_pow]
      apply phaseAngle_eq_iff.2
      refine ⟨j,?_⟩
      rw [mul_add,hD]
    rw [hph,← hmapB] at hmapA
    change criticalIter d c (a t)=criticalIter d c (b t) at hmapA
    have he : (a t)^d=(b t)^d := add_right_cancel hmapA
    dsimp [R]
    rw [div_pow,he,div_self (pow_ne_zero _ (hzero t))]
  have hR : Continuous R := (continuous_pr hd hc (θ+η)).div (continuous_pr hd hc θ) hzero
  have hConst : ∀ t,R t=R 0 := by
    intro t
    apply eq_of_npow_eq (by omega : 0<d) isPreconnected_univ (hR.continuousOn)
      (continuousOn_const : ContinuousOn (fun _ : ℝ=>R 0) univ)
      (fun t _=>by rw [hpow,hpow]) (fun _ _ h=>by have he := hpow 0;rw [h,zero_pow (by omega)] at he;norm_num at he)
      (show (0:ℝ)∈univ from mem_univ _) rfl (mem_univ _)
  let W : ℝ→ℝ→ℂ := fun θ s=>exp ((Real.exp s:ℂ)+(2*π*θ:ℝ)*I)
  have ha := pr_ratio_asymptotic hd hc (θ+η)
  have hb := pr_ratio_asymptotic hd hc θ
  have hlim : Tendsto R atTop (𝓝 (phaseAngle η)) := by
    have ht := (ha.div hb one_ne_zero).const_mul (phaseAngle η)
    rw [div_self one_ne_zero,mul_one] at ht
    apply ht.congr
    intro t
    change phaseAngle η*((a t/W (θ+η) t)/(b t/W θ t))=a t/b t
    have he : W (θ+η) t=phaseAngle η*W θ t := by
      unfold W phaseAngle
      rw [← exp_add]
      congr 1
      push_cast;ring
    rw [he]
    have hW : W θ t≠0 := exp_ne_zero _
    field_simp [hzero t,hW,show phaseAngle η≠0 from exp_ne_zero _]
  have hR0 := tendsto_nhds_unique (tendsto_const_nhds.congr fun t=>(hConst t).symm) hlim
  have hEq := (hConst s).trans hR0
  change a s/b s=phaseAngle η at hEq
  exact (div_eq_iff (hzero s)).1 hEq

/-- Rotation through each d-th root of unity sends the actual ray and its
landing to the corresponding physical point. -/
theorem landingAngles_rotate {d : ℕ} (hd : 2≤d) {c x : ℂ} (hc : c∈multibrotSet d)
    {θ : ℝ} (hθ : θ∈landingAngles d hd c x) (j : ℤ) :
    θ+(j:ℝ)/d∈landingAngles d hd c (phaseAngle ((j:ℝ)/d)*x) := by
  have h := (hθ.comp Real.tendsto_exp_atBot_nhdsGT).const_mul (phaseAngle ((j:ℝ)/d))
  have ht : Tendsto (pr d hd c (θ+(j:ℝ)/d)) atBot (𝓝 (phaseAngle ((j:ℝ)/d)*x)) :=
    h.congr fun s=>(physical_ray_rotation hd hc θ j s).symm
  apply (ht.comp Real.tendsto_log_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  unfold pr
  rw [Function.comp_apply,Real.exp_log (show 0<t from ht')]

end GeneralMultibrot.ActualOrbitPortraitUnlink
