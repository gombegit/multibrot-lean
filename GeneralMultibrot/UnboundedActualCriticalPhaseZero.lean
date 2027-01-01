/-
Private GeneralMultibrot research development.
The physical critical-point phase of the actual attracting log cycle
on the positive real multiplier radius is constant under continuation.
A single genuine cyclic relabeling establishes Sat.phase0 without
assuming any arbitrary indexing has it.
-/
module
public import GeneralMultibrot.ActualVisitSatelliteData
public import GeneralMultibrot.AttractingBasinKernelInterior
public import GeneralMultibrot.AttractingBasinImmediate
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
namespace GeneralMultibrot.UnboundedActualCriticalPhaseZero
open UnboundedNearRoot
open UnboundedCuspTheory (CuspDegree)
open AttractingBasinImmediate AttractingBasinKernelInterior FatouComponentCover GeneralMultibrot.ActualPeriodicParameterLanding
set_option maxHeartbeats 1600000
variable [Deg : CuspDegree]

/-- A global cyclic relabeling preserves every genuine Cyc field. -/
def shift {K Λ : ℝ} (Z : Cyc K Λ) (j : ℤ) : Cyc K Λ where
  n:=Z.n
  k:=Z.k
  h:=Z.h
  c:=Z.c
  w i:=Z.w (i+j)
  n_pos:=Z.n_pos
  two_le:=Z.two_le
  kh:=Z.kh
  ord:=Z.ord
  per i:=by rw [show i+Z.n+j=i+j+Z.n by ring,Z.per]
  c_diff:=Z.c_diff
  c_turn:=Z.c_turn
  w_diff i:=Z.w_diff (i+j)
  w_turn i s hs:=by rw [Z.w_turn _ _ hs,show i+j+Z.h=i+Z.h+j by ring]
  dyn i s hs:=by rw [Z.dyn _ _ hs,show i+j+1=i+1+j by ring]
  mult i:=Z.mult (i+j)
  ne i i' s hs hne:=Z.ne _ _ s hs (by simpa using hne)
  near i i' s hs hne:=by
    rw [show i+Z.h+j=i+j+Z.h by ring]
    exact Z.near _ _ s hs (by simpa using hne)
  free M s hs l hl i:=Z.free M s hs l hl (i+j)
  root i x:=by rw [show i+Z.h+j=i+j+Z.h by ring];exact Z.root (i+j) x

/-- Some phase of the genuine actual marked cycle is the physical
critical-point immediate attracting phase, and this one phase index
works on the entire real positive-multiplier interval. -/
theorem actual_constant_critical_phase {K Λ : ℝ} (Z : Cyc K Λ) :
    ∃ j : ℕ,j<Z.n ∧ ∀ t : ℝ,t<Λ→t<0→
      Z.w (j:ℤ) ((t:ℂ)+Real.pi*I) ∈ fatouComponent Deg.d (Z.c ((t:ℂ)+Real.pi*I)) 0 := by
  let J : Set ℝ := Iio (min Λ 0)
  let σ := fun t : J=>(t:ℝ)+Real.pi*Complex.I
  let c := fun t : J=>Z.c (σ t)
  let a := fun i : Fin Z.n=>fun t : J=>Z.w (i.val:ℤ) (σ t)
  have hσ (t : J) : (σ t).re<Λ := by
    have hh : (t:ℝ)<Λ := (lt_min_iff.1 t.2).1
    simpa [σ] using hh
  have ht0 (t : J) : (t:ℝ)<0 := (lt_min_iff.1 t.2).2
  have hμ : ∀ (i : Fin Z.n) (t : J),‖cycleMultiplier Deg.d (c t) (a i t) Z.n‖<1 := by
    intro i t
    have hh := (Z.mult (i.val:ℤ) (σ t) (hσ t)).deriv
    rw [GeneralMultibrot.UnboundedNearRoot.f,deriv_iterate_eq_cycleMultiplier] at hh
    change ‖cycleMultiplier Deg.d (Z.c (σ t)) (Z.w (i.val:ℤ) (σ t)) Z.n‖<1
    rw [hh]
    have he : Complex.exp (σ t)=-(Real.exp (t:ℝ):ℂ) := by
      unfold σ
      rw [Complex.exp_add,Complex.exp_pi_mul_I,mul_neg_one,←Complex.ofReal_exp]
    rw [he,←sub_eq_add_neg,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (ht0 t).le))]
    linarith [Real.exp_pos (t:ℝ)]
  have hfix : ∀ (i : Fin Z.n) (t : J),PeriodicPointOfPeriod Deg.d (c t) (a i t) Z.n := by
    intro i t
    refine ⟨Z.n_pos,?_⟩
    change (UnboundedNearRoot.f (Z.c (σ t)))^[Z.n] (Z.w (i.val:ℤ) (σ t))=Z.w (i.val:ℤ) (σ t)
    rw [Cyc.iter_w (hσ t),Z.per]
  have hExist : ∀ t : J,∃ i : Fin Z.n,(0:ℂ)∈fatouComponent Deg.d (c t) (a i t) := by
    intro t
    let i₀ : Fin Z.n := ⟨0,Z.n_pos⟩
    obtain ⟨i,hi,h0⟩ := actual_attracting_cycle_immediate_critical Deg.hd (hfix i₀ t).1 (hfix i₀ t).2 (hμ i₀ t)
    refine ⟨⟨i,hi⟩,?_⟩
    -- Rewriting the actual i-th return along the marked phase at zero.
    have hOrb : (criticalIter Deg.d (c t))^[i] (a i₀ t)=a ⟨i,hi⟩ t := by
      change (UnboundedNearRoot.f (Z.c (σ t)))^[i] (Z.w 0 (σ t))=Z.w (i:ℤ) (σ t)
      rw [Cyc.iter_w (hσ t),zero_add]
    exact hOrb ▸ h0
  have hUnique : ∀ t : J,∀ i j : Fin Z.n,
      (0:ℂ)∈fatouComponent Deg.d (c t) (a i t)→
      (0:ℂ)∈fatouComponent Deg.d (c t) (a j t)→i=j := by
    intro t i j hi hj
    have hiComp : fatouComponent Deg.d (c t) 0=fatouComponent Deg.d (c t) (a i t) :=
      (connectedComponentIn_eq hi).symm
    have hjComp : fatouComponent Deg.d (c t) 0=fatouComponent Deg.d (c t) (a j t) :=
      (connectedComponentIn_eq hj).symm
    have hjInside : a j t∈fatouComponent Deg.d (c t) (a j t) :=
      mem_connectedComponentIn (attracting_point_interior_filled Deg.hd (hfix j t) (hμ j t))
    have he := actual_attracting_return_fixed_unique Deg.hd (hfix i t).1 (hfix i t).2 (hμ i t)
      ((hiComp.symm.trans hjComp).symm ▸ hjInside) (hfix j t).2
    by_contra hne
    have hdvd : ¬ (Z.n:ℤ)∣(j.val:ℤ)-(i.val:ℤ) := by
      intro hh
      have hlt : |(j.val:ℤ)-(i.val:ℤ)|<Z.n := by rw [abs_lt];constructor <;> omega
      have h0 := Int.eq_zero_of_abs_lt_dvd hh hlt
      apply hne
      exact Fin.ext (by omega)
    exact Z.ne (i.val:ℤ) (j.val:ℤ) (σ t) (hσ t) hdvd he
  choose i₀ hi₀ using hExist
  have hσc : Continuous σ := by unfold σ;fun_prop
  have hc : Continuous c := by
    have hh : DifferentiableOn ℂ Z.c {s : ℂ|s.re<Λ} := fun s hs=>(Z.c_diff s hs).differentiableWithinAt
    exact hh.continuousOn.comp_continuous hσc hσ
  have ha (i : Fin Z.n) : Continuous (a i) := by
    have hh : DifferentiableOn ℂ (Z.w i.val) {s : ℂ|s.re<Λ} := fun s hs=>(Z.w_diff _ s hs).differentiableWithinAt
    exact hh.continuousOn.comp_continuous hσc hσ
  have hLoc : IsLocallyConstant i₀ := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    let i := i₀ t
    obtain ⟨r,hr,hKern⟩ := attracting_component_kernel_local Deg.hd (hfix i t)
      (hμ i t) (hc.tendsto t) ((ha i).tendsto t) 0 (hi₀ t)
    filter_upwards [hKern] with t' ht'
    exact hUnique t' (i₀ t') i (hi₀ t') (ht' (mem_ball_self hr))
  let t₀ : J := ⟨min Λ 0-1,by change min Λ 0-1<min Λ 0;linarith⟩
  let j := i₀ t₀
  haveI : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.1 ((convex_Iio _).isPreconnected)
  refine ⟨j.val,j.isLt,?_⟩
  intro t hΛ h0
  let u : J := ⟨t,lt_min_iff.2 ⟨hΛ,h0⟩⟩
  have hj : i₀ u=j := hLoc.apply_eq_of_preconnectedSpace u t₀
  have hHit : (0:ℂ)∈fatouComponent Deg.d (c u) (a j u) := by simpa [hj] using hi₀ u
  have hComp : fatouComponent Deg.d (c u) 0=fatouComponent Deg.d (c u) (a j u) :=
    (connectedComponentIn_eq hHit).symm
  have hIn : a j u∈fatouComponent Deg.d (c u) (a j u) :=
    mem_connectedComponentIn (attracting_point_interior_filled Deg.hd (hfix j u) (hμ j u))
  exact hComp.symm ▸ hIn

theorem actual_cyc_critical_zero {K Λ : ℝ} (Z : Cyc K Λ) :
    ∃ W : Cyc K Λ,W.n=Z.n ∧ W.k=Z.k ∧ W.h=Z.h ∧ W.c=Z.c ∧
      (∃ j : ℕ,j<Z.n ∧ ∀ i,W.w i=Z.w (i+j)) ∧
      ∀ t : ℝ,t<Λ→t<0→W.w 0 ((t:ℂ)+Real.pi*I) ∈
        fatouComponent Deg.d (W.c ((t:ℂ)+Real.pi*I)) 0 := by
  obtain ⟨j,hj,hphase⟩ := actual_constant_critical_phase Z
  refine ⟨shift Z j,rfl,rfl,rfl,rfl,⟨j,hj,fun _=>rfl⟩,?_⟩
  intro t ht ht0
  simpa [shift] using hphase t ht ht0

end GeneralMultibrot.UnboundedActualCriticalPhaseZero
