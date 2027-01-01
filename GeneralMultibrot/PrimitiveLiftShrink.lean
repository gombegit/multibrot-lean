/-
SPDX-License-Identifier: Apache-2.0
Adapted expansion and finite path subdivision from Kaarel Kurik,
mandelbrot-mlc, commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
MLC/KahnTreeB.lean (expand, step_path, shrink). Replaces actual quadratic
inverse branch and filled set with the exact degree-d polynomial and
actual degree-d bounded orbit; uses checked quarter theorem and
checked degree-independent normalized growth instead of source distortion.
-/
module
public import GeneralMultibrot.PrimitiveMarkedContacts
public import GeneralMultibrot.LittleCycleDynamics
public import GeneralMultibrot.KoebeQuarter
public import GeneralMultibrot.UnboundedChartDistortion
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Set Filter Topology Metric Function Complex
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering

namespace GeneralMultibrot.PrimitiveLiftShrink

noncomputable section
set_option maxHeartbeats 800000

/-- Actual bounded orbit from returns to any fixed bounded physical
disk at arbitrarily high times. -/
theorem filled_of_frequent_bounded {d : ℕ} (hd : 2≤d) {c z : ℂ} {B : ℝ}
    (h : ∃ᶠ n in atTop, ‖(criticalIter d c)^[n] z‖≤B) :
    z∈filledJuliaSet d c := by
  let R := max (2+‖c‖) B
  change Bornology.IsBounded (range fun n : ℕ => (criticalIter d c)^[n] z)
  refine isBounded_iff_forall_norm_le.mpr ⟨R,?_⟩
  rintro _ ⟨m,rfl⟩
  obtain ⟨n,hmn,hn⟩ := frequently_atTop.mp h m
  apply backward_bound hd (le_max_left _ _) (N:=n-m)
  rw [←iterate_add_apply,Nat.sub_add_cancel hmn]
  exact hn.trans (le_max_right _ _)

/-- Exact inverse derivative of the actual iterate branch. -/
theorem branch_derivative {d n : ℕ} {c a : ℂ} {r : ℝ} {G : ℂ→ℂ}
    (hG : DifferentiableOn ℂ G (ball a r))
    (hEq : ∀ w∈ball a r,(criticalIter d c)^[n] (G w)=w)
    {w : ℂ} (hw : w∈ball a r) :
    deriv G w * deriv ((criticalIter d c)^[n]) (G w)=1 := by
  have h1 := (hG.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have h2 := ((iterate_holo d c n) (G w)).hasDerivAt.comp w h1
  have h3 : HasDerivAt (fun w : ℂ=>w) 1 w := hasDerivAt_id w
  have h4 : (((criticalIter d c)^[n]) ∘ G)=ᶠ[𝓝 w] fun w=>w := by
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv using hEq v hv
  rw [mul_comm]
  exact (h2.congr_of_eventuallyEq h4.symm).unique h3

/-- True degree-d Julia expansion over every fixed disk avoiding the
positive critical orbit. No derivative expansion hypothesis is assumed. -/
theorem julia_expand {d : ℕ} (hd : 2≤d) (c : ℂ) {a : ℂ} {R : ℝ}
    (hR : 0<R) (hAvoid : ∀ j,1≤j→criticalOrbit d c j∉ball a R)
    {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ n in atTop,∀ y∈frontier (filledJuliaSet d c),
      (criticalIter d c)^[n] y=a → ‖deriv ((criticalIter d c)^[n]) y‖⁻¹<δ := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨ν,hν,h1⟩ := extraction_of_frequently_atTop hcon
  push Not at h1
  choose y y1 y2 y3 using h1
  have hc := isCompact_filledJuliaSet hd c
  obtain ⟨y₀,hy₀,ψ,hψ,hlim⟩ := (hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset).tendsto_subseq y1
  have key : ∀ k,ball (y k) (R*δ/4)⊆(criticalIter d c)^[ν k] ⁻¹' ball a R := by
    intro k
    have hAvoid' : ball a R⊆(criticalValueSet d c (ν k))ᶜ := by
      intro w hw
      rw [mem_compl_iff,not_mem_criticalValueSet_iff]
      intro j hj hj' he
      exact hAvoid j (by omega) (he ▸ hw)
    obtain ⟨G,hG,hEq,hGa⟩ := inverse_on_ball hd c (ν k) hR (y2 k) hAvoid'
    have h2 := branch_derivative hG hEq (mem_ball_self hR)
    rw [hGa] at h2
    have h3 : ‖deriv G a‖=‖deriv ((criticalIter d c)^[ν k]) (y k)‖⁻¹ := by
      rw [eq_inv_of_mul_eq_one_left h2,norm_inv]
    have hinj : InjOn G (ball a R) := by
      intro u hu v hv he
      rw [←hEq u hu,←hEq v hv,he]
    have h4 := GeneralMultibrot.KoebeQuarter.quarter' hR hG hinj
    rw [hGa,h3] at h4
    intro w hw
    obtain ⟨v,hv,rfl⟩ := h4 (ball_subset_ball (by have := y3 k; gcongr) hw)
    rw [mem_preimage,hEq v hv]
    exact hv
  have h2 : ball y₀ (R*δ/8)⊆filledJuliaSet d c := by
    intro w hw
    apply filled_of_frequent_bounded hd (B:=‖a‖+R)
    have h3 : ∀ᶠ k in atTop,(criticalIter d c)^[ν (ψ k)] w∈ball a R := by
      filter_upwards [hlim.eventually (ball_mem_nhds y₀ (by positivity : 0<R*δ/8))] with k hk
      refine key _ ?_
      rw [mem_ball] at hw ⊢
      have h5 : dist (y (ψ k)) y₀<R*δ/8 := hk
      calc
        dist w (y (ψ k))≤dist w y₀+dist y₀ (y (ψ k)) := dist_triangle _ _ _
        _<R*δ/4 := by rw [dist_comm y₀]; linarith
    have h4 : ∀ᶠ k in atTop,‖(criticalIter d c)^[ν (ψ k)] w‖≤‖a‖+R := by
      filter_upwards [h3] with k hk
      rw [mem_ball,dist_eq_norm] at hk
      linarith [norm_sub_norm_le ((criticalIter d c)^[ν (ψ k)] w) a]
    exact (hν.comp hψ).tendsto_atTop.frequently h4.frequently
  exact hy₀.2 (mem_interior.2 ⟨_,h2,isOpen_ball,mem_ball_self (by positivity)⟩)


/-- A fixed numerical constant from normalized schlicht growth. -/
def growConst : ℝ :=
  1+8*Real.exp (((1+(3/4:ℝ))/(1-3/4))*(1-Real.log (1/4)))

theorem one_le_growConst : 1≤growConst := by
  unfold growConst; linarith [Real.exp_pos (((1+(3/4:ℝ))/(1-3/4))*(1-Real.log (1/4)))]

/-- The normalized growth theorem gives a joint displacement and
derivative bound for a true univalent function on half the physical
disk. A constant independent of the disk and the iterate is all that
the finite path subdivision requires. -/
theorem branch_growth {G : ℂ→ℂ} {a : ℂ} {R : ℝ}
    (hR : 0<R) (hG : DifferentiableOn ℂ G (ball a R))
    (hInj : InjOn G (ball a R)) {w : ℂ} (hw : dist w a≤R/2) :
    dist (G w) (G a)≤growConst*R*‖deriv G a‖ ∧
      ‖deriv G w‖≤growConst*‖deriv G a‖ := by
  let E := Real.exp (((1+(3/4:ℝ))/(1-3/4))*(1-Real.log (1/4)))
  have hE : 0<E := Real.exp_pos _
  let φ := fun z : ℂ=>a+(R:ℂ)*z
  have hφ : MapsTo φ (ball (0:ℂ) 1) (ball a R) := by
    intro z hz
    rw [mem_ball,dist_eq_norm]
    change ‖a+(R:ℂ)*z-a‖<R
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le]
    simpa using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz) hR
  have hφinj : Injective φ := by
    intro z u he
    exact mul_left_cancel₀ (by exact_mod_cast hR.ne') (add_left_cancel he)
  let f := G∘φ
  have hf : DifferentiableOn ℂ f (ball (0:ℂ) 1) := hG.comp (by unfold φ; fun_prop) hφ
  have hfi : InjOn f (ball (0:ℂ) 1) := hInj.comp hφinj.injOn hφ
  have hf0 : f 0=G a := by simp [f,φ]
  have hderiv : ‖deriv f 0‖=R*‖deriv G a‖ := by
    have hG0 := (hG.differentiableAt (ball_mem_nhds a hR)).hasDerivAt
    have hφ0 : HasDerivAt φ (R:ℂ) 0 := by
      unfold φ
      simpa using ((hasDerivAt_id (0:ℂ)).const_mul (R:ℂ)).const_add a
    have hGa0 : HasDerivAt G (deriv G a) (φ 0) := by simpa [φ] using hG0
    have h := hGa0.comp 0 hφ0
    have he : HasDerivAt f (deriv G a * (R:ℂ)) 0 := by simpa [f,φ] using h
    rw [he.deriv,norm_mul,Complex.norm_real,Real.norm_of_nonneg hR.le,mul_comm]
  have hGrowth (z : ℂ) (hz : dist z a≤3*R/4) :
      dist (G z) (G a)≤R*‖deriv G a‖*E := by
    let u := (z-a)/(R:ℂ)
    have hu : ‖u‖≤(3/4:ℝ) := by
      rw [show u=(z-a)/(R:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,
        div_le_iff₀ hR,←dist_eq_norm]
      linarith
    have hφu : φ u=z := by
      have hR' : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
      dsimp [φ,u]
      field_simp
      ring
    have h := GeneralMultibrot.UnboundedChartDistortion.schlicht_difference_upper
      (hf.analyticOnNhd isOpen_ball) hfi (by norm_num : 0≤(3/4:ℝ))
      (by norm_num : (3/4:ℝ)<1) hu
    have hfu : f u=G z := by unfold f; simp only [Function.comp_apply,hφu]
    rw [hfu,hf0,hderiv] at h
    simpa [dist_eq_norm,E] using h
  constructor
  · have h := hGrowth w (by linarith)
    unfold growConst
    calc
      dist (G w) (G a)≤R*‖deriv G a‖*E := h
      _≤(1+8*E)*R*‖deriv G a‖ := by nlinarith [norm_nonneg (deriv G a),mul_nonneg hE.le (mul_nonneg hR.le (norm_nonneg (deriv G a)))]
  · have hsub : ball w (R/4)⊆ball a R := by
      intro v hv
      exact mem_ball.mpr ((dist_triangle v w a).trans_lt (by have := mem_ball.mp hv; linarith))
    have hMap : MapsTo G (ball w (R/4)) (closedBall (G w) (2*R*‖deriv G a‖*E)) := by
      intro v hv
      have hv' : dist v a≤3*R/4 := (dist_triangle v w a).trans (by have := mem_ball.mp hv; linarith)
      rw [mem_closedBall]
      calc
        dist (G v) (G w)≤dist (G v) (G a)+dist (G a) (G w) := dist_triangle _ _ _
        _≤2*R*‖deriv G a‖*E := by rw [dist_comm (G a)]; linarith [hGrowth v hv',hGrowth w (by linarith)]
    have h := Complex.norm_deriv_le_div_of_mapsTo_ball (hG.mono hsub) hMap (by linarith)
    have hEq : 2*R*‖deriv G a‖*E/(R/4)=8*‖deriv G a‖*E := by field_simp; ring
    rw [hEq] at h
    refine h.trans ?_
    change 8*‖deriv G a‖*E≤(1+8*E)*‖deriv G a‖
    nlinarith [norm_nonneg (deriv G a)]

/-- A single actual path-lift segment; all branches and coincidence
are derived on the chosen disk, rather than assumed from an abstract
derivative recursion. -/
theorem step_path {d : ℕ} (hd : 2≤d) (c : ℂ) {n : ℕ} {R : ℝ} (hR : 0<R)
    {ρ τ : ℝ→ℂ} {s t : ℝ} (hst : s≤t)
    (hρ : ∀ u∈Icc s t,dist (ρ u) (ρ s)≤R/2)
    (hx : ∀ j,1≤j→criticalOrbit d c j∉ball (ρ s) R)
    (hρc : ContinuousOn ρ (Icc s t)) (hτ : ContinuousOn τ (Icc s t))
    (h : ∀ u∈Icc s t,(criticalIter d c)^[n] (τ u)=ρ u) :
    ∀ u∈Icc s t,dist (τ u) (τ s)≤growConst*R*‖deriv ((criticalIter d c)^[n]) (τ s)‖⁻¹ ∧
      ‖deriv ((criticalIter d c)^[n]) (τ u)‖⁻¹≤growConst*‖deriv ((criticalIter d c)^[n]) (τ s)‖⁻¹ := by
  have hAvoid : ball (ρ s) R⊆(criticalValueSet d c n)ᶜ := by
    intro v hv
    rw [mem_compl_iff,not_mem_criticalValueSet_iff]
    intro j hj _ he
    exact hx j (by omega) (he ▸ hv)
  obtain ⟨G,hG,hEq,hGa⟩ := inverse_on_ball hd c n hR (h s ⟨le_rfl,hst⟩) hAvoid
  have hb : ∀ u∈Icc s t,ρ u∈ball (ρ s) R := fun u hu=>(hρ u hu).trans_lt (by linarith)
  have e : EqOn τ (fun u=>G (ρ u)) (Icc s t) :=
    moving_iterate_roots_eqOn (by omega : 0<d) n isPreconnected_Icc
      (c:=fun _=>c) continuousOn_const hτ (hG.continuousOn.comp hρc hb)
      h (fun u hu=>hEq _ (hb u hu)) (fun u hu=>hAvoid (hb u hu))
      ⟨le_rfl,hst⟩ hGa.symm
  have dn : ∀ u∈Icc s t,‖deriv G (ρ u)‖=‖deriv ((criticalIter d c)^[n]) (τ u)‖⁻¹ := by
    intro u hu
    have h2 := branch_derivative hG hEq (hb u hu)
    rw [show τ u=G (ρ u) from e hu,eq_inv_of_mul_eq_one_left h2,norm_inv]
  have hinj : InjOn G (ball (ρ s) R) := by
    intro u hu v hv he
    rw [←hEq u hu,←hEq v hv,he]
  intro u hu
  have he := branch_growth hR hG hinj (hρ u hu)
  have hs : s∈Icc s t:=⟨le_rfl,hst⟩
  have eu : τ u=G (ρ u) := e hu
  have es : τ s=G (ρ s) := e hs
  rw [dn s hs,dn u hu,←eu,←es] at he
  exact he

/-- Actual compact path lifts shrink when their starting points lie
on the true Julia boundary of the arbitrary-degree unicritical map and
the original path avoids the finite postcritical set. -/
theorem shrink {d : ℕ} (hd : 2≤d) (c : ℂ)
    (hfin : (range fun j=>criticalOrbit d c j).Finite)
    {ρ : ℝ→ℂ} {b : ℝ} (hb : 0≤b) (hρ : ContinuousOn ρ (Icc 0 b))
    (h0 : ∀ t∈Icc 0 b,∀ j,ρ t≠criticalOrbit d c j)
    {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n in atTop,∀ τ : ℝ→ℂ,ContinuousOn τ (Icc 0 b) →
      (∀ t∈Icc 0 b,(criticalIter d c)^[n] (τ t)=ρ t) →
      τ 0∈frontier (filledJuliaSet d c) →
      ∀ t∈Icc 0 b,dist (τ t) (τ 0)<ε := by
  have hcp : IsCompact (ρ '' Icc 0 b) := isCompact_Icc.image_of_continuousOn hρ
  obtain ⟨R,hR,hR'⟩ : ∃ R>0,∀ t∈Icc 0 b,∀ j,1≤j→criticalOrbit d c j∉ball (ρ t) R := by
    obtain ⟨R,h1,h2⟩ := hcp.exists_thickening_subset_open hfin.isClosed.isOpen_compl
      (by rintro _ ⟨t,ht,rfl⟩ ⟨j,hj⟩;exact h0 t ht j hj.symm)
    exact ⟨R,h1,fun t ht j _ hj=>h2 (mem_thickening_iff.2 ⟨ρ t,⟨t,ht,rfl⟩,hj⟩) ⟨j,rfl⟩⟩
  obtain ⟨η,hη,hη'⟩ := Metric.uniformContinuousOn_iff.1 (isCompact_Icc.uniformContinuousOn_of_continuous hρ)
    (R/2) (by linarith)
  obtain ⟨m,hm⟩ := exists_nat_gt (b/η)
  have hm0 : (0:ℝ)<m := (div_nonneg hb hη.le).trans_lt hm
  have hbm : b/m<η := by rw [div_lt_iff₀ hm0];rw [div_lt_iff₀ hη] at hm;linarith
  have hbm0 : 0≤b/m := div_nonneg hb hm0.le
  let A := growConst
  have hA1 : 1≤A := one_le_growConst
  have hA0 : 0≤A := zero_le_one.trans hA1
  have hC : 0<ε/(m*(A*R*A^m)+1) := by positivity
  filter_upwards [julia_expand hd c hR (hR' 0 ⟨le_rfl,hb⟩) hC] with n hn τ hτ hτρ hτ0 t ht
  have hd' := hn _ hτ0 (hτρ 0 ⟨le_rfl,hb⟩)
  let D := ‖deriv ((criticalIter d c)^[n]) (τ 0)‖⁻¹
  have hD0 : 0≤D := by positivity
  have key : ∀ k : ℕ,k≤m→∀ u∈Icc 0 (k*(b/m)),
      dist (τ u) (τ 0)≤k*(A*R*A^m*D) ∧
      ‖deriv ((criticalIter d c)^[n]) (τ u)‖⁻¹≤A^k*D := by
    intro k
    induction k with
    | zero =>
      intro _ u hu
      obtain rfl : u=0 := by simpa using hu
      simp [D]
    | succ k ih =>
      intro hk u hu
      have ih := ih (by omega)
      set s : ℝ := k*(b/m)
      have hs0 : 0≤s := by positivity
      rcases le_total u s with h1|h1
      · obtain ⟨g1,g2⟩ := ih u ⟨hu.1,h1⟩
        refine ⟨g1.trans ?_,g2.trans ?_⟩
        · push_cast; nlinarith [show 0≤A*R*A^m*D by positivity]
        · rw [pow_succ]; nlinarith [show 0≤A^k*D by positivity]
      · have hsu : u-s≤b/m := by have := hu.2;push_cast at this;simp only [s];linarith
        have hub : u≤b := by
          refine hu.2.trans ?_
          calc
            ((k+1:ℕ):ℝ)*(b/m)≤m*(b/m) := by gcongr
            _=b := by field_simp
        have hsub : Icc s u⊆Icc 0 b := Icc_subset_Icc hs0 hub
        have hsm := hsub ⟨le_rfl,h1⟩
        obtain ⟨g1,g2⟩ := ih s ⟨hs0,le_rfl⟩
        obtain ⟨g3,g4⟩ := step_path hd c hR h1
          (fun v hv=>(hη' v (hsub hv) s hsm
            (by rw [Real.dist_eq,abs_of_nonneg (by linarith [hv.1])];linarith [hv.2])).le)
          (hR' s hsm) (hρ.mono hsub) (hτ.mono hsub)
          (fun v hv=>hτρ v (hsub hv)) u ⟨h1,le_rfl⟩
        have hAm : A^k≤A^m := pow_le_pow_right₀ hA1 (by omega)
        constructor
        · calc
            dist (τ u) (τ 0)≤dist (τ u) (τ s)+dist (τ s) (τ 0) := dist_triangle _ _ _
            _≤A*R*(A^m*D)+k*(A*R*A^m*D) := by
              refine add_le_add (g3.trans ?_) g1
              change A*R*‖deriv ((criticalIter d c)^[n]) (τ s)‖⁻¹≤A*R*(A^m*D)
              gcongr
              exact g2.trans (by gcongr)
            _=_ := by push_cast;ring
        · calc
            _≤A*(A^k*D) := g4.trans (by change A*‖deriv ((criticalIter d c)^[n]) (τ s)‖⁻¹≤A*(A^k*D);gcongr)
            _=_ := by ring
  have h1 := (key m le_rfl t ⟨ht.1,by rw [mul_div_cancel₀ _ hm0.ne'];exact ht.2⟩).1
  refine h1.trans_lt ?_
  change D<ε/(m*(A*R*A^m)+1) at hd'
  rw [lt_div_iff₀ (by positivity)] at hd'
  nlinarith


open GeneralMultibrot.PrimitivePhysicalAccess GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveAccessExhaustion

/-- The endpoint of a genuine vertical access is never interior to its
obstacle; no landing regularity of the ambient Julia set is assumed. -/
theorem vertical_start_not_interior {D : Set ℂ} {γ : ℝ→ℂ}
    (g : VerticalArc D γ) : γ 0∉interior D := by
  intro hn
  obtain ⟨t,ht,htu⟩ := ((g.start_tendsto.eventually
    (isOpen_interior.mem_nhds hn)).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  exact g.avoid t htu (interior_subset ht)

/-- Marked actual forward phase transport. Starting at arbitrary phase
i, surjectivity of the actual map between the marked adjacent disks
gives preimages in phase i-n for each n, not merely some abstract
backward choice. -/
theorem cyclic_disk_lift {p : ℕ} [NeZero p] {κ : Type*} [Finite κ]
    (H : FinitePhysicalHull (ZMod p) κ) {F : ℂ→ℂ}
    (hOnto : ∀ i : ZMod p,SurjOn F (H.C i) (H.C (i+1)))
    (i : ZMod p) (n : ℕ) {w : ℂ} (hw : w∈H.C i) :
    ∃ y∈H.C (i-(n:ZMod p)),F^[n] y=w := by
  induction n with
  | zero => exact ⟨w,by simpa using hw,rfl⟩
  | succ n ih =>
    obtain ⟨y,hy,he⟩ := ih
    have hphase : i-(n:ZMod p)=i-((n+1:ℕ):ZMod p)+1 := by push_cast;ring
    rw [hphase] at hy
    obtain ⟨x,hx,hx'⟩ := hOnto (i-((n+1:ℕ):ZMod p)) hy
    exact ⟨x,hx,by rw [iterate_succ_apply,hx',he]⟩

/-- Cofinally many actual iterated lifts from any specified marked
phase to any specified target phase, from one cyclic surjectivity
condition only. -/
theorem cyclic_disk_lift_cofinal {p : ℕ} [NeZero p] {κ : Type*} [Finite κ]
    (H : FinitePhysicalHull (ZMod p) κ) {F : ℂ→ℂ}
    (hOnto : ∀ i : ZMod p,SurjOn F (H.C i) (H.C (i+1)))
    (i j : ZMod p) {w : ℂ} (hw : w∈H.C j) (N : ℕ) :
    ∃ n≥N,∃ y∈H.C i,F^[n] y=w := by
  let n := (j-i).val+p*N
  have hn : N≤n := by
    have hp : 0<p := NeZero.pos p
    have h := Nat.le_mul_of_pos_left N hp
    omega
  have hphase : j-(n:ZMod p)=i := by
    simp only [n]
    push_cast
    rw [ZMod.natCast_zmod_val,ZMod.natCast_self]
    ring
  obtain ⟨y,hy,he⟩ := cyclic_disk_lift H hOnto j n hw
  rw [hphase] at hy
  exact ⟨n,hn,y,hy,he⟩

/-- Genuine Kahn forward access step for a marked cyclic collection
of physical disks: after some actual polynomial lift, replace only
its uniformly shrinking prefix while retaining its actual tail. The
return to the designated leaf is cofinal by cyclic disk surjectivity.
All critical orbit values must lie in the interior of the union, and
every individual disk frontier is required to be in the true Julia
boundary (as for actual center Fatou closures). -/
theorem forward_access_actual_marked {p : ℕ} [NeZero p] {κ : Type*} [Finite κ]
    (H : FinitePhysicalHull (ZMod p) κ)
    {d : ℕ} (hd : 2≤d) (c : ℂ) (leaf : ZMod p)
    (hOnto : ∀ i : ZMod p,SurjOn (criticalIter d c) (H.C i) (H.C (i+1)))
    (hFD : MapsTo (criticalIter d c) H.diskUnion H.diskUnion)
    (hFT : MapsTo (criticalIter d c) H.hull H.hull)
    (hFin : (range fun j=>criticalOrbit d c j).Finite)
    (hPO : ∀ j,criticalOrbit d c j∈interior H.diskUnion)
    (hJ : ∀ i,frontier (H.C i)⊆frontier (filledJuliaSet d c))
    {γ : ℝ→ℂ} (g : VerticalArc H.diskUnion γ) :
    ∃ n : ℕ,∃ lifted repaired : HalfRay H.diskUnion,
      (∀ t : Half,(criticalIter d c)^[n] (lifted.path t)=g.toHalf.path t) ∧
      repaired.path halfZero∈H.C leaf ∧
      (∀ t : Half,0<(t:ℝ)→ repaired.path t∉H.hull) ∧ lifted.Homotopic repaired := by
  have hCD : H.C leaf⊆H.diskUnion := subset_iUnion H.C leaf
  have hDT : H.diskUnion⊆H.hull := subset_union_left
  obtain ⟨X⟩ := H.actual_exterior leaf
  obtain ⟨N,⟨A⟩⟩ := H.actual_collar leaf
  obtain ⟨ε,hε,hRepair⟩ := repair_small_prefix_off_hull X.strip A (H.disk_compact leaf)
    hCD hDT X.onto
  obtain ⟨i,hi⟩ := mem_iUnion.mp g.start
  have hAvoid (t : ℝ) (ht : t∈Ico (0:ℝ) 1) (j : ℕ) : γ t≠criticalOrbit d c j := by
    intro he
    rcases ht.1.eq_or_lt with hz|hz
    · rw [←hz] at he
      exact vertical_start_not_interior g (he ▸ hPO j)
    · exact g.avoid t ⟨hz,ht.2⟩ (he ▸ interior_subset (hPO j))
  obtain ⟨R,hR⟩ := H.full_connected.1.isBounded.exists_norm_le
  obtain ⟨η,hη,hTop⟩ := g.top R
  let b := max (1-η/2) (1/2)
  have hb : 0<b := lt_max_of_lt_right (by norm_num)
  have hb' : b<1 := max_lt (by linarith) (by norm_num)
  have hTail : ∀ t∈Ico b 1,γ t∉H.hull := by
    intro t ht hn
    have h1 := (le_max_left (1-η/2) (1/2)).trans ht.1
    exact not_lt_of_ge (hR _ hn) (hTop t ⟨hb.trans_le ht.1,ht.2⟩ (by linarith))
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp
    (shrink hd c hFin hb.le (g.cont.mono (fun t ht=>⟨ht.1,ht.2.trans_lt hb'⟩))
      (fun t ht=>hAvoid t ⟨ht.1,ht.2.trans_lt hb'⟩) hε)
  obtain ⟨n,hn,y,hy,hy'⟩ := cyclic_disk_lift_cofinal H hOnto leaf i hi n₀
  have hU : ∀ t : Half,g.toHalf.path t∉criticalValueSet d c n := by
    intro t
    rw [not_mem_criticalValueSet_iff]
    exact fun j _ _=>hAvoid t t.property j
  obtain ⟨a,ha,hLift⟩ := lift_actual_polynomial_iterate_halfRay (n:=n) hd c hFD
    g.toHalf hU (hCD hy) hy'
  have hA0 : a.path halfZero∈H.C leaf := ha.symm ▸ hy
  have hJ' : a.path halfZero∈frontier (filledJuliaSet d c) := by
    apply hJ leaf
    refine ⟨subset_closure hA0,fun h=>?_⟩
    apply vertical_start_not_interior (HalfRay.extendReal_vertical a)
    rw [show HalfRay.extendReal a 0=a.path halfZero from HalfRay.extendReal_eq a halfZero]
    exact interior_mono hCD h
  let δ := HalfRay.extendReal a
  have hδ0 : δ 0=a.path halfZero := HalfRay.extendReal_eq a halfZero
  have hδc : ContinuousOn δ (Icc 0 b) :=
    (HalfRay.extendReal_vertical a).cont.mono (fun t ht=>⟨ht.1,ht.2.trans_lt hb'⟩)
  have hδLift : ∀ t∈Icc 0 b,(criticalIter d c)^[n] (δ t)=γ t := by
    intro t ht
    let u : Half := ⟨t,ht.1,ht.2.trans_lt hb'⟩
    rw [show δ t=a.path u from HalfRay.extendReal_eq a u]
    exact hLift u
  have hδJ : δ 0∈frontier (filledJuliaSet d c) := hδ0.symm ▸ hJ'
  have hSmall : ∀ t : Half,(t:ℝ)≤b→dist (a.path t) (a.path halfZero)<ε := by
    intro t ht
    have h := hn₀ n hn δ hδc hδLift hδJ t ⟨t.property.1,ht⟩
    rwa [show δ t=a.path t from HalfRay.extendReal_eq a t,hδ0] at h
  have hTail' : ∀ t : Half,b≤(t:ℝ)→a.path t∉H.hull := by
    intro t ht hn'
    apply hTail t ⟨ht,t.property.2⟩
    change g.toHalf.path t∈H.hull
    rw [←hLift t]
    exact (hFT.iterate n) hn'
  obtain ⟨r,hr,hLeaf,hoff,_⟩ := hRepair a hA0 b hb hb' hSmall hTail'
  exact ⟨n,a,r,hLift,hLeaf,hoff,hr⟩

end
end GeneralMultibrot.PrimitiveLiftShrink
