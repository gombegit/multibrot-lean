/-
Exact actual landing-root and ray-sheet correspondence for an arbitrary
finite iterate, and the d selected landing lifts inside an actual full
unicritical return component.
-/
module
public import GeneralMultibrot.ActualReturnDegree
public import GeneralMultibrot.RayPullbackLanding

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.DynamicalRays
open GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.PowerCovering
open GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualDynamicalBoettcher
open Classical
namespace GeneralMultibrot.ActualMarkedRaySheet

set_option maxHeartbeats 1500000

/-- Distinct actual lifted rays over a regular landing of the nth iterate
    have distinct actual landing roots. -/
theorem distinct_iterate_lifted_landings {d : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d)
    {u v z z' w : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1) (n : ℕ)
    (hphase : u^(d^n)=v^(d^n)) (huv : u≠v) (hw : w∉criticalValueSet d c n)
    (hz : (criticalIter d c)^[n] z=w) (hz' : (criticalIter d c)^[n] z'=w)
    (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z))
    (hland' : Tendsto (rayPt χ c v) (𝓝[>] 0) (𝓝 z')) : z≠z' := by
  intro h; subst z'
  have hder := iterate_deriv_ne_zero hd c n (hz.symm ▸ hw)
  have hdf := ((iterate_holo d c n).analyticAt z).hasStrictDerivAt
  have hleft := hdf.eventually_left_inverse hder
  obtain ⟨t,ht,h1,h2⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,0<t from self_mem_nhdsWithin).and
    ((hland.eventually hleft).and (hland'.eventually hleft))).exists
  have heF : (criticalIter d c)^[n] (rayPt χ c u t) =
      (criticalIter d c)^[n] (rayPt χ c v t) := by
    rw [map_iterate_ray hd C hc hu ht,map_iterate_ray hd C hc hv ht,hphase]
  have heray : rayPt χ c u t=rayPt χ c v t := h1.symm.trans ((congrArg _ heF).trans h2)
  have heφ := congrArg (fun q => φ (c,q)) heray
  rw [ray_phi hd C hc hu ht,ray_phi hd C hc hv ht] at heφ
  exact huv (mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_pos _).ne') heφ)

/-- All d^n actual lifted rays over a regular landing value exhaust the
    actual distinct iterate preimages. There is no omitted finite branch. -/
theorem exact_iterate_landing_preimages {d : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d)
    {v w : ℂ} (hv : ‖v‖=1) (n : ℕ) (hw : w∉criticalValueSet d c n)
    (hland : Tendsto (rayPt χ c v) (𝓝[>] 0) (𝓝 w)) :
    ∃ e : {u : ℂ // u^(d^n)=v} ≃ {z : ℂ // (criticalIter d c)^[n] z=w},
      ∀ u : {u : ℂ // u^(d^n)=v}, Tendsto (rayPt χ c (u:ℂ)) (𝓝[>] 0) (𝓝 (e u : ℂ)) := by
  have hD0 : 0<d^n := pow_pos (by omega) _
  have hnorm (u : {u : ℂ // u^(d^n)=v}) : ‖(u:ℂ)‖=1 := by
    apply (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤1) hD0.ne').mp
    rw [← norm_pow,u.2,hv,one_pow]
  have hroot (u : {u : ℂ // u^(d^n)=v}) :
      ∃ z : ℂ, (criticalIter d c)^[n] z=w ∧ z∈frontier (filledJuliaSet d c) ∧
        Tendsto (rayPt χ c (u:ℂ)) (𝓝[>] 0) (𝓝 z) :=
    ray_landing_pullback_iterate hd C hc (hnorm u) n (by rw [u.2]; exact hland)
  choose z hz hzJ hzLand using hroot
  let F : {u : ℂ // u^(d^n)=v} → {z : ℂ // (criticalIter d c)^[n] z=w} := fun u => ⟨z u,hz u⟩
  have hi : Injective F := by
    intro u u' he
    by_contra h
    exact distinct_iterate_lifted_landings hd C hc (hnorm u) (hnorm u') n
      (u.2.trans u'.2.symm) (fun e => h (Subtype.ext e)) hw (hz u) (hz u')
      (hzLand u) (hzLand u') (congrArg Subtype.val he)
  have hv0 : v≠0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  have hcount := iterate_fiber_natCard (by omega : 0<d) c n w hw
  have hcountD := powerFiber_natCard (d^n) hD0 v hv0
  have hfin : Finite {z : ℂ // (criticalIter d c)^[n] z=w} :=
    Nat.finite_of_card_ne_zero (by rw [hcount]; exact hD0.ne')
  have hcard : Nat.card {u : ℂ // u^(d^n)=v}=Nat.card {z : ℂ // (criticalIter d c)^[n] z=w} :=
    hcountD.trans hcount.symm
  have hbij := (Nat.bijective_iff_injective_and_card F).2 ⟨hi,hcard⟩
  exact ⟨Equiv.ofBijective F hbij,fun u => hzLand u⟩

/-- A true lifted ray tail lies in the actual marked preimage component
    whenever its actual landing root lies there and the image tail lies
    in the target. Connectedness and landing give the entire tail,
    not merely a selected terminal point. -/
theorem lifted_tail_in_component {d : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) {c : ℂ} (hc : c∈multibrotSet d)
    {u z : ℂ} (hu : ‖u‖=1) (n : ℕ)
    {V : Set ℂ} (hVo : IsOpen V) {a : ℂ} {s : ℝ} (hs : 0<s)
    (hz : z∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a)
    (hland : Tendsto (rayPt χ c u) (𝓝[>] 0) (𝓝 z))
    (hImg : ∀ t∈Ioo (0:ℝ) s, rayPt χ c (u^(d^n)) ((d:ℝ)^n*t)∈V) :
    ∀ t∈Ioo (0:ℝ) s, rayPt χ c u t∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a := by
  let U := connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) a
  have hUo : IsOpen U := (hVo.preimage (return_continuous d c n)).connectedComponentIn
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, rayPt χ c u t∈U := hland.eventually (hUo.mem_nhds hz)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0,t ∈ Ioo (0:ℝ) s := Ioo_mem_nhdsGT hs
  obtain ⟨t,ht,htr⟩ := (hsmall.and hnear).exists
  let B := rayPt χ c u '' Ioo (0:ℝ) s
  have hB : IsPreconnected B := isPreconnected_Ioo.image _
    ((continuousOn_ray hd C hc hu).mono Ioo_subset_Ioi_self)
  have hBsub : B ⊆ ((criticalIter d c)^[n]) ⁻¹' V := by
    rintro _ ⟨t,ht,rfl⟩
    change (criticalIter d c)^[n] (rayPt χ c u t)∈V
    rw [map_iterate_ray hd C hc hu ht.1]
    exact hImg t ht
  have hBU := hB.subset_connectedComponentIn (mem_image_of_mem _ ht) hBsub
  rw [← connectedComponentIn_eq htr] at hBU
  exact fun t ht => hBU (mem_image_of_mem _ ht)

/-- Exactly d of the genuine lifted landing rays of the actual return lie
    in its source, characterized by their actual landing root and not by
    a guessed sector word. -/
theorem selected_landing_lift_count {d n : ℕ} (hd : 2≤d) (c : ℂ)
    (hc : c∈multibrotSet d) (hn : 0<n)
    {V : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    (h0 : (criticalIter d c)^[n] 0∈V)
    (hSkip : ∀ z ∈ connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0,
     ∀ i,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    {v w : ℂ} (hv : ‖v‖=1) (hwV : w∈V) (hw : w∉criticalValueSet d c n)
    (hland : Tendsto (rayPt (fun p => globalChi d hd p.1 p.2) c v) (𝓝[>] 0) (𝓝 w)) :
    Nat.card {u : {u : ℂ // u^(d^n)=v} //
      ∃ z∈connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0,
        Tendsto (rayPt (fun p => globalChi d hd p.1 p.2) c (u:ℂ)) (𝓝[>] 0) (𝓝 z)} = d := by
  let χ : ℂ × ℂ → ℂ := fun p=>globalChi d hd p.1 p.2
  let U := connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0
  obtain ⟨e,he⟩ := exact_iterate_landing_preimages hd (globalChart d hd) hc hv n hw hland
  have hcrit : w≠(criticalIter d c)^[n] 0 := by
    exact (not_mem_criticalValueSet_iff.mp hw n hn le_rfl)
  have heq (u : {u : ℂ // u^(d^n)=v}) :
      (∃ z∈U,Tendsto (rayPt χ c (u:ℂ)) (𝓝[>] 0) (𝓝 z)) ↔ (e u : ℂ)∈U := by
    constructor
    · rintro ⟨z,hz,hzl⟩
      have e' := tendsto_nhds_unique hzl (he u)
      rwa [← e']
    · exact fun hz => ⟨e u,hz,he u⟩
  let E : {u : {u : ℂ // u^(d^n)=v} //
      ∃ z∈U,Tendsto (rayPt χ c (u:ℂ)) (𝓝[>] 0) (𝓝 z)} ≃
      {z : {z : ℂ // (criticalIter d c)^[n] z=w} // (z:ℂ)∈U} :=
    (Equiv.subtypeEquivRight heq).trans (Equiv.subtypeEquiv e fun _ => Iff.rfl)
  let E' : {z : {z : ℂ // (criticalIter d c)^[n] z=w} // (z:ℂ)∈U} ≃
      {z : ℂ // z∈U ∧ (criticalIter d c)^[n] z=w} :=
    ⟨fun z=>⟨z,z.2,z.1.2⟩,fun z=>⟨⟨z,z.2.2⟩,z.2.1⟩,
      fun _ => Subtype.ext rfl,fun _ => Subtype.ext rfl⟩
  exact (Nat.card_congr (E.trans E')).trans
    (critical_return_fiber_natCard hd c hn hVo hVc hVb hVf h0 hSkip hwV hcrit)

end GeneralMultibrot.ActualMarkedRaySheet
