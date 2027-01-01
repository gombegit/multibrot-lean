/-
Change of variables for the actual degree-d polynomial. The inverse branches over the slit
plane are indexed by the *distinct actual* d-th roots of unity, not a double-cover model.
We only need an upper bound on the pushforward mass, so no assumption about measure of
preimages of the slit boundary is used. The determinant computation and radial slit idea
are adapted from Kaarel Kurik, mandelbrot-mlc, MLC/Cylinder.lean and MLC/QuadDiff.lean,
commit 1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache-2.0).
-/
module

public import GeneralMultibrot.LevinPushforward
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open Set Filter Topology Metric Function Complex MeasureTheory
open scoped BigOperators

namespace GeneralMultibrot.Levin

/-- Real density corresponding to the actual rational complex pushforward. -/
noncomputable def pushDensity (d : ℕ) (c : ℂ) (g : ℂ→ℝ) (w : ℂ) : ℝ :=
  ((powerRoots d (w-c)).map (fun u => g u/‖factor d u‖^2)).sum

theorem norm_push_le_pushDensity (d : ℕ) (c w : ℂ) (Q : ℂ→ℂ) :
    ‖push d c Q w‖ ≤ pushDensity d c (fun u => ‖Q u‖) w := by
  unfold push pushDensity factor
  refine (norm_multiset_sum_le _).trans_eq ?_
  simp [Multiset.map_map,norm_pow,Function.comp_apply]

/-- Scaling the actual roots of unity enumerates all actual noncritical preimages. -/
theorem powerRoots_scale {d : ℕ} (hd : 0<d) {s r : ℂ} (hs : s≠0) (hr : r^d=s) :
    powerRoots d s = (powerRoots d 1).map (fun ζ=>ζ*r) := by
  have hr0 : r≠0 := by
    intro he
    rw [he,zero_pow hd.ne'] at hr
    exact hs hr.symm
  have hinj : Injective (fun ζ : ℂ => ζ*r) := fun x y h => mul_right_cancel₀ hr0 h
  apply (Multiset.Nodup.ext (powerRoots_nodup hd hs)
    ((powerRoots_nodup hd one_ne_zero).map hinj)).2
  intro w
  rw [mem_powerRoots_iff hd,Multiset.mem_map]
  constructor
  · intro hw
    refine ⟨w/r,(mem_powerRoots_iff hd).2 ?_,div_mul_cancel₀ _ hr0⟩
    rw [div_pow,hw,hr,div_self hs]
  · rintro ⟨ζ,hζ,rfl⟩
    rw [mul_pow,(mem_powerRoots_iff hd).1 hζ,hr,one_mul]

/-- The actual inverse branch labelled by a root of unity. -/
noncomputable def inverseBranch (d : ℕ) (c ζ w : ℂ) : ℂ :=
  ζ*((w-c)^((d:ℂ)⁻¹))

theorem inverseBranch_right_inverse {d : ℕ} (hd : 0<d) {c ζ : ℂ}
    (hζ : ζ∈powerRoots d 1) (w : ℂ) : criticalIter d c (inverseBranch d c ζ w)=w := by
  simp only [criticalIter,inverseBranch,mul_pow,(mem_powerRoots_iff hd).1 hζ,
    Complex.cpow_nat_inv_pow _ hd.ne',one_mul]
  ring

theorem inverseBranch_hasDerivAt {d : ℕ} (hd : 2≤d) {c ζ w : ℂ}
    (hζ : ζ∈powerRoots d 1) (hw : w-c∈slitPlane) :
    HasDerivAt (inverseBranch d c ζ) (factor d (inverseBranch d c ζ w))⁻¹ w := by
  have h0 : inverseBranch d c ζ w≠0 := by
    intro he
    have h := inverseBranch_right_inverse (by omega : 0<d) (c:=c) hζ w
    rw [he,criticalIter,zero_pow (by omega : d≠0),zero_add] at h
    exact slitPlane_ne_zero hw (sub_eq_zero.mpr h.symm)
  have hsub : ContinuousAt (fun v : ℂ => v-c) w := continuousAt_id.sub continuousAt_const
  have hcont : ContinuousAt (inverseBranch d c ζ) w := by
    unfold inverseBranch
    have hh : ContinuousAt (fun u : ℂ => u^((d:ℂ)⁻¹)) (w-c) := continuousAt_cpow_const hw
    have hv : ContinuousAt (fun v : ℂ => (v-c)^((d:ℂ)⁻¹)) w :=
      ContinuousAt.comp' (g:=fun u : ℂ => u^((d:ℂ)⁻¹)) (f:=fun v : ℂ => v-c) hh hsub
    exact continuousAt_const.mul hv
  exact HasDerivAt.of_local_left_inverse hcont
    (hasDerivAt_criticalIter d c (inverseBranch d c ζ w))
    (factor_ne_zero hd h0) (Eventually.of_forall (inverseBranch_right_inverse (by omega) hζ))

/-- Absolute real Jacobian determinant of multiplication by a complex scalar. -/
theorem abs_det_complex_mul (a : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det| = ‖a‖^2 := by
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖^2 := by
    rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply,coe_basisOneI,Complex.sq_norm,Complex.normSq_apply]
  rw [h,abs_of_nonneg (by positivity)]

/-- The density equals the finite sum over these distinct inverse branches at every
noncritical value, including all d sheets. -/
theorem pushDensity_eq_branch_sum {d : ℕ} (hd : 0<d) (c w : ℂ) (hw : w≠c) (g : ℂ→ℝ) :
    pushDensity d c g w =
      ∑ ζ∈(powerRoots d 1).toFinset,
        g (inverseBranch d c ζ w)/‖factor d (inverseBranch d c ζ w)‖^2 := by
  classical
  have h := powerRoots_scale hd (sub_ne_zero.mpr hw)
    (Complex.cpow_nat_inv_pow (w-c) hd.ne')
  rw [pushDensity,h,Multiset.map_map]
  change ((powerRoots d 1).map (fun ζ=>g (inverseBranch d c ζ w) /
    ‖factor d (inverseBranch d c ζ w)‖^2)).sum = _
  rw [Finset.sum,Multiset.toFinset_val,(powerRoots_nodup hd one_ne_zero).dedup]

/-- Inverse-branch images of a set avoiding the slit boundary are mutually disjoint. -/
theorem inverseBranch_images_disjoint {d : ℕ} (hd : 0<d) {c ζ ξ : ℂ}
    (hζ : ζ∈powerRoots d 1) (hξ : ξ∈powerRoots d 1) (hne : ζ≠ξ)
    {S : Set ℂ} (hS : ∀ w∈S,w≠c) :
    Disjoint (inverseBranch d c ζ '' S) (inverseBranch d c ξ '' S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u,hu,he⟩ ⟨v,hv,hev⟩
  have huv : u=v := by
    rw [← inverseBranch_right_inverse hd hζ u,← inverseBranch_right_inverse hd hξ v,he,hev]
  subst v
  have hr : ((u-c)^((d:ℂ)⁻¹) : ℂ)≠0 := by
    intro he0
    have hpow := Complex.cpow_nat_inv_pow (u-c) hd.ne'
    rw [he0,zero_pow hd.ne'] at hpow
    exact hS u hu (sub_eq_zero.mp hpow.symm)
  exact hne (mul_right_cancel₀ hr (he.trans hev.symm))

/-- The complete degree-d Jacobian estimate for pushforward mass on a measurable set
inside the slit plane. Its preimage may be replaced by any larger integration domain.
This does not require injectivity of the polynomial on its whole preimage. -/
theorem integral_pushDensity_le {d : ℕ} (hd : 2≤d) {c : ℂ} {S A : Set ℂ}
    (hS : MeasurableSet S) (hslit : ∀ w∈S,w-c∈slitPlane) (hsub : criticalIter d c ⁻¹' S⊆A)
    {g : ℂ→ℝ} (hg : IntegrableOn g A) (hgn : ∀ w,0≤g w) :
    IntegrableOn (pushDensity d c g) S ∧ ∫ w in S,pushDensity d c g w ≤ ∫ w in A,g w := by
  classical
  let R := (powerRoots d 1).toFinset
  let B (ζ : ℂ) := inverseBranch d c ζ '' S
  let J (ζ w : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ
    (factor d (inverseBranch d c ζ w))⁻¹).restrictScalars ℝ
  let F (ζ w : ℂ) := g (inverseBranch d c ζ w)/‖factor d (inverseBranch d c ζ w)‖^2
  have hζpow (ζ : ℂ) (hζ : ζ∈R) : ζ∈powerRoots d 1 := Multiset.mem_toFinset.1 hζ
  have hmaps (ζ : ℂ) (hζ : ζ∈R) : B ζ⊆A := by
    rintro _ ⟨w,hw,rfl⟩
    apply hsub
    change criticalIter d c (inverseBranch d c ζ w)∈S
    rwa [inverseBranch_right_inverse (by omega : 0<d) (hζpow ζ hζ)]
  have hBint (ζ : ℂ) (hζ : ζ∈R) := hg.mono_set (hmaps ζ hζ)
  have hD (ζ : ℂ) (hζ : ζ∈R) (w : ℂ) (hw : w∈S) :
      HasFDerivWithinAt (inverseBranch d c ζ) (J ζ w) S w :=
    ((inverseBranch_hasDerivAt hd (hζpow ζ hζ) (hslit w hw)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hInj (ζ : ℂ) (hζ : ζ∈R) : InjOn (inverseBranch d c ζ) S := by
    intro u hu v hv he
    rw [← inverseBranch_right_inverse (by omega : 0<d) (hζpow ζ hζ) u,
      ← inverseBranch_right_inverse (by omega : 0<d) (hζpow ζ hζ) v,he]
  have hJac (ζ w : ℂ) : |(J ζ w).det| • g (inverseBranch d c ζ w)=F ζ w := by
    dsimp [J,F]
    rw [abs_det_complex_mul,norm_inv,inv_pow,div_eq_mul_inv,mul_comm]
  have hI (ζ : ℂ) (hζ : ζ∈R) : IntegrableOn (F ζ) S := by
    have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS
      (hD ζ hζ) (hInj ζ hζ) g).1 (hBint ζ hζ)
    exact h.congr_fun (fun w _=>hJac ζ w) hS
  have hInt (ζ : ℂ) (hζ : ζ∈R) : ∫ w in S,F ζ w = ∫ w in B ζ,g w := by
    rw [show B ζ=inverseBranch d c ζ '' S from rfl,
      integral_image_eq_integral_abs_det_fderiv_smul volume hS (hD ζ hζ) (hInj ζ hζ)]
    exact setIntegral_congr_fun hS (fun w _=>(hJac ζ w).symm)
  have hBmeas (ζ : ℂ) (hζ : ζ∈R) : MeasurableSet (B ζ) := by
    rw [show B ζ=inverseBranch d c ζ '' S from rfl,← range_domRestrict]
    exact (measurableEmbedding_of_fderivWithin hS (hD ζ hζ) (hInj ζ hζ)).measurableSet_range
  have hdis : Set.Pairwise (↑R) (Disjoint on B) := by
    intro ζ hζ ξ hξ hne
    exact inverseBranch_images_disjoint (by omega) (hζpow ζ hζ) (hζpow ξ hξ) hne
      (fun w hw => sub_ne_zero.mp (slitPlane_ne_zero (hslit w hw)))
  have hEq (w : ℂ) (hw : w∈S) : pushDensity d c g w=∑ ζ∈R,F ζ w :=
    pushDensity_eq_branch_sum (by omega) c w (sub_ne_zero.mp (slitPlane_ne_zero (hslit w hw))) g
  have hsumI : IntegrableOn (fun w=>∑ ζ∈R,F ζ w) S := integrable_finsetSum R hI
  refine ⟨hsumI.congr_fun (fun w hw=>(hEq w hw).symm) hS,?_⟩
  calc
    _ = ∫ w in S,∑ ζ∈R,F ζ w := setIntegral_congr_fun hS hEq
    _ = ∑ ζ∈R,∫ w in S,F ζ w := integral_finsetSum R hI
    _ = ∑ ζ∈R,∫ w in B ζ,g w := Finset.sum_congr rfl hInt
    _ = ∫ w in ⋃ ζ∈R,B ζ,g w := (integral_biUnion_finset R hBmeas hdis hBint).symm
    _ ≤ ∫ w in A,g w := setIntegral_mono_set hg (.of_forall hgn)
      (Eventually.of_forall (fun w hw=>by
        obtain ⟨ζ,hζ,hw⟩ := Set.mem_iUnion₂.1 hw
        exact hmaps ζ hζ hw))


/-- The translated real line is planar-Lebesgue null. -/
theorem volume_null_shifted_real_line (c : ℂ) : volume {z : ℂ | (z-c).im=0}=0 := by
  have h0 : volume {z : ℂ | z.im=0}=0 := by
    have he : {z : ℂ | z.im=0}=(LinearMap.ker Complex.imLm : Set ℂ) := by ext; simp
    rw [he]
    refine Measure.addHaar_submodule _ _ (fun h=>?_ )
    have hI : Complex.I ∈ LinearMap.ker Complex.imLm := h ▸ Submodule.mem_top
    simp at hI
  exact (measurePreserving_sub_right volume c).quasiMeasurePreserving.preimage_null h0

/-- Invariant rational differentials satisfy the required one-sided mass inequality.
Only the null *target* line is discarded; the entire original preimage can be used as
the larger comparison domain, avoiding any claim about its slit-boundary preimages. -/
theorem integral_norm_le_of_push_invariant {d : ℕ} (hd : 2≤d) {c : ℂ}
    {Q : ℂ→ℂ} (hInv : ∀ᵐ w : ℂ ∂volume,push d c Q w=Q w)
    {S A : Set ℂ} (hS : MeasurableSet S) (hsub : criticalIter d c ⁻¹' S⊆A)
    (hIS : IntegrableOn (fun w=>‖Q w‖) S) (hIA : IntegrableOn (fun w=>‖Q w‖) A) :
    ∫ w in S,‖Q w‖ ≤ ∫ w in A,‖Q w‖ := by
  let T := S ∩ {w : ℂ | (w-c).im≠0}
  have hTmeas : MeasurableSet T := hS.inter
    (measurableSet_eq_fun (Complex.measurable_im.comp (measurable_id.sub measurable_const)) measurable_const).compl
  have hT : T=ᵐ[volume] S := by
    refine ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 inter_subset_left]; simp,?_⟩
    apply measure_mono_null (t:={w : ℂ | (w-c).im=0}) _ (volume_null_shifted_real_line c)
    intro w hw
    change (w-c).im=0
    by_contra hne
    exact hw.2 ⟨hw.1,hne⟩
  have htSub : criticalIter d c ⁻¹' T⊆A := fun w hw=>hsub hw.1
  have hJ := integral_pushDensity_le hd hTmeas (fun w hw=>Or.inr hw.2) htSub hIA
    (fun w=>norm_nonneg (Q w))
  have hnorm : ∀ᵐ w : ℂ ∂volume.restrict T, ‖Q w‖≤pushDensity d c (fun u=>‖Q u‖) w :=
    (ae_restrict_of_ae hInv).mono (fun w hw=>by rw [← hw]; exact norm_push_le_pushDensity d c w Q)
  calc
    _ = ∫ w in T,‖Q w‖ := (setIntegral_congr_set hT).symm
    _ ≤ ∫ w in T,pushDensity d c (fun u=>‖Q u‖) w :=
      integral_mono_ae (hIS.mono_set inter_subset_left) hJ.1 hnorm
    _ ≤ _ := hJ.2

/-- The degree-d algebraic invariant is valid almost everywhere, since its explicitly
excluded values are a finite pole set and the critical value. -/
theorem invariantCycleData_push_ae {d p : ℕ} {c z : ℂ} (D : InvariantCycleData d p c z) :
    ∀ᵐ w : ℂ ∂volume,push d c (cycleQ d p c z D.initialCoeff) w=cycleQ d p c z D.initialCoeff w := by
  have hfin : (Set.range (fun i : Fin p=>orbitPoint d c z i)).Countable := (finite_range _).countable
  filter_upwards [(countable_singleton c).ae_notMem volume,hfin.ae_notMem volume] with w hc hb
  apply D.pushInvariant w (by simpa using hc)
  intro i hi he
  exact hb ⟨⟨i,hi⟩,he.symm⟩

end GeneralMultibrot.Levin
