/-
Private GeneralMultibrot research development.
Bounded-isolation closest-pair stationary return tends locally
to the identity, in its genuine affine units. This is the
all-degree source Step B, with the actual analytic transport of
Proposition 2.5 as its displayed geometric hypothesis.
-/
module
public import GeneralMultibrot.UnboundedBoundedIsolationCoefficients

@[expose] public section
noncomputable section
open Set Filter Function Topology Metric Complex MeasureTheory
open scoped BigOperators
namespace GeneralMultibrot.UnboundedBoundedIsolationIdentity
open GeneralMultibrot.Levin GeneralMultibrot.ActualShortestPortraitSector
open UnboundedNearNeutralNormalizedChain UnboundedNearNeutralActualIdentity UnboundedNearNeutralExtraction
open UnboundedBoundedIsolationCoefficients UnboundedLargeIsolationComplete

/-- Actual separated orbit disks in the closest-pair transport
geometry, with the true global spacing function. -/
theorem phase_third_disjoint {d p : ℕ} {c z : ℂ} {s : ℕ→ℝ} {ρ C : ℝ}
    (hG : BoundedPhaseTransport d p c z s ρ C)
    {i j : ℕ} (hi : i<p) (hj : j<p) (hne : i≠j) :
    Disjoint (ball (orbitPoint d c z i) (s i/3)) (ball (orbitPoint d c z j) (s j/3)) := by
  apply ball_disjoint_ball
  rw [dist_eq_norm]
  have h1 := hG.spacing i hi j hj hne
  have h2 := hG.spacing j hj i hi hne.symm
  rw [norm_sub_rev] at h2
  linarith [hG.pos i hi.le]

/-- Actual Step B: all genuine stationary families with bounded
closest-pair transport and multipliers tending to one have their
true normalized return tend locally to the identity. This is
derived from actual invariant differential mass, exact orbit
transport and normalized simple coefficient estimates. -/
theorem actual_bounded_isolation_identity
    {ι : Type*} {𝒰 : Ultrafilter ι} {d : ℕ} (hd : 2≤d)
    (p : ι→ℕ) (c z : ι→ℂ) (hp : ∀ n,ExactPeriodicPoint d (c n) (z n) (p n))
    (hm0 : ∀ n,cycleMultiplier d (c n) (z n) (p n)≠0)
    (hμ : Tendsto (fun n=>cycleMultiplier d (c n) (z n) (p n)) 𝒰 (𝓝 1))
    (A : ∀ n,InvariantCycleData d (p n) (c n) (z n))
    (s : ι→ℕ→ℝ) {ρ C : ℝ} (hρ : 0<ρ) (hC : 1≤C)
    (hG : ∀ n,BoundedPhaseTransport d (p n) (c n) (z n) (s n) ρ C) :
    IdAt (𝒰 : Filter ι) (fun n=>normalizedPartial d (c n) (z n) (s n) (p n)) 0 := by
  let l := fun n=>(s n 0:ℂ)
  have hs : ∀ n,0 < s n 0 := fun n=>(hG n).pos 0 (Nat.zero_le _)
  have hl : ∀ n,l n≠0 := fun n=>Complex.ofReal_ne_zero.2 (hs n).ne'
  let a := fun n=>(A n).initialCoeff
  let M := fun n=>max 1 ‖l n*a n‖
  let ω := fun n=>(M n:ℂ)⁻¹
  have hM : ∀ n,0<M n := fun n=>one_pos.trans_le (le_max_left _ _)
  have hωnorm : ∀ n,‖ω n‖=(M n)⁻¹ := fun n=>by
    unfold ω
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hM n)]
  have hω : ∀ n,‖ω n‖≤1 := fun n=>by
    rw [hωnorm]
    exact inv_le_one_of_one_le₀ (le_max_left _ _)
  let B := C*(1+32*C^2/ρ)
  have hB : 0<B := by
    unfold B
    have hc : 0<C := by linarith
    positivity
  have hCoef : ∀ n j,‖normalizedResidues d (p n) (c n) (z n) (A n).initialCoeff (l n) (ω n) j‖≤B := by
    intro n j
    have hj := j.isLt
    have hh := actual_bounded_phase_coefficients hd hρ hC (hG n) (hm0 n) (a:=(A n).initialCoeff) j hj.le
    unfold normalizedResidues
    rw [norm_mul,hωnorm,inv_mul_le_iff₀ (hM n)]
    rw [mul_comm (M n) B]
    change ‖l n*poleCoeff d (c n) (z n) (A n).initialCoeff j‖≤B*M n
    refine hh.trans ?_
    have hC0 : 0<C := by linarith
    have hM1 : 1≤M n := le_max_left _ _
    have hMa : ‖l n*a n‖≤M n := le_max_right _ _
    have hE : 0≤32*C^2/ρ := by positivity
    unfold B
    change C*(‖l n*a n‖+32*C^2/ρ)≤C*(1+32*C^2/ρ)*M n
    have he : ‖l n*a n‖+32*C^2/ρ≤(1+32*C^2/ρ)*M n := by nlinarith [mul_nonneg hE (sub_nonneg.2 hM1)]
    exact (mul_le_mul_of_nonneg_left he hC0.le).trans_eq (by ring)
  have hAnchor : ∀ n,1≤‖ω n‖∨
      1≤‖normalizedResidues d (p n) (c n) (z n) (A n).initialCoeff (l n) (ω n) ⟨0,(hp n).1⟩‖ := by
    intro n
    by_cases h : ‖l n*a n‖≤1
    · left
      rw [hωnorm,show M n=1 from max_eq_left h,inv_one]
    · right
      change 1≤‖ω n*(l n*a n)‖
      rw [norm_mul,hωnorm,show M n=‖l n*a n‖ from max_eq_right (le_of_not_ge h),
        inv_mul_cancel₀ (by linarith : ‖l n*a n‖≠0)]
  have hSep : ∀ n,∀ i j : Fin (p n),i≠j→(1:ℝ)≤
      ‖normalizedPoles d (p n) (c n) (z n) (l n) i-
        normalizedPoles d (p n) (c n) (z n) (l n) j‖ := by
    intro n i j hij
    have hh := (hG n).spacing i i.isLt j j.isLt (fun he=>hij (Fin.ext he))
    have hh' := (hG n).minimum i i.isLt.le
    unfold normalizedPoles l
    rw [←sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs n),
      le_div_iff₀ (hs n),one_mul]
    exact hh'.trans hh
  let K := fun n=>normalizedPartial d (c n) (z n) (s n) (p n)
  let Φ := fun n x=>z n+l n*x
  have hKa : ∀ n w,AnalyticAt ℂ (K n) w := fun n=>normalizedPartial_analytic ((hG n).pos _ le_rfl).ne'
  have hK0 : ∀ n,K n 0=0 := fun n=>normalizedPartial_zero
  have hF : ∀ n x,orbitPoint d (c n) (Φ n x) (p n)=z n+l n*K n x := by
    intro n x
    unfold K normalizedPartial
    rw [(hp n).periodic.2,(hG n).last]
    change orbitPoint d (c n) (Φ n x) (p n)=z n+l n*((orbitPoint d (c n) (Φ n x) (p n)-z n)/l n)
    field_simp [hl n]
    ring
  have hMem : ∀ n,MapsTo (Φ n) (ball (0:ℂ) ρ) (ball (z n) (ρ*s n 0)) := by
    intro n x hx
    unfold Φ l
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs n),mul_comm ρ]
    exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hx) (hs n)
  have hInj : ∀ n,InjOn (fun x=>orbitPoint d (c n) (Φ n x) (p n)) (ball (0:ℂ) ρ\{0}) := by
    intro n x hx y hy he
    have hh := (hG n).inj (p n) le_rfl (hMem n hx.1) (hMem n hy.1) he
    change z n+l n*x=z n+l n*y at hh
    exact mul_left_cancel₀ (hl n) (add_left_cancel hh)
  have hKI : ∀ n,InjOn (K n) (ball (0:ℂ) ρ) := by
    intro n x hx y hy he
    have hT : orbitPoint d (c n) (Φ n x) (p n)=orbitPoint d (c n) (Φ n y) (p n) := by rw [hF,hF,he]
    have hh := (hG n).inj (p n) le_rfl (hMem n hx) (hMem n hy) hT
    exact mul_left_cancel₀ (hl n) (add_left_cancel hh)
  have hBound : ∀ n,∀ x∈ball (0:ℂ) ρ,‖K n x‖≤(1/3:ℝ) := by
    intro n x hx
    have hh := (hG n).near (p n) le_rfl (hMem n hx)
    change orbitPoint d (c n) (Φ n x) (p n)∈_ at hh
    rw [(hp n).periodic.2,(hG n).last,hF,mem_ball_iff_norm,add_sub_cancel_left,norm_mul] at hh
    change ‖(s n 0:ℂ)‖*‖K n x‖<s n 0/3 at hh
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hs n)] at hh
    exact (lt_of_mul_lt_mul_left (by linarith : s n 0*‖K n x‖<s n 0*(1/3)) (hs n).le).le
  have hPole : ∀ n,∀ x∈ball (0:ℂ) ρ\{0},orbitPoint d (c n) (Φ n x) (p n)∉range ((A n).fluxData (hp n)).b := by
    intro n x hx he
    obtain ⟨j,hj⟩ := he
    change orbitPoint d (c n) (z n) j=orbitPoint d (c n) (Φ n x) (p n) at hj
    by_cases hj0 : j.val=0
    · rw [hj0,orbitPoint_zero,hF] at hj
      have he' : l n*K n x=0 := by linear_combination -hj
      have hk := (mul_eq_zero.1 he').resolve_left (hl n)
      exact hx.2 (hKI n hx.1 (mem_ball_self hρ) (hk.trans (hK0 n).symm))
    · have hh := (hG n).near (p n) le_rfl (hMem n hx.1)
      change orbitPoint d (c n) (Φ n x) (p n)∈_ at hh
      rw [(hp n).periodic.2,(hG n).last,←hj,mem_ball_iff_norm] at hh
      have hDis := (hG n).spacing 0 (hp n).1 j j.isLt (fun he=>hj0 he.symm)
      rw [orbitPoint_zero,norm_sub_rev] at hDis
      linarith [hs n]
  let O := fun n j=>ball (orbitPoint d (c n) (z n) j) (s n j/3)
  have hOverlap : ∀ n y,∑ j∈Finset.Icc 1 (p n),
      ((fun x=>orbitPoint d (c n) (Φ n x) j) '' (ball (0:ℂ) ρ\{0})).indicator
        (fun _=>(1:ℝ)) y≤(1:ℕ) := by
    intro n y
    simp only [Nat.cast_one]
    apply overlap_one_of_pairwise
    intro j hj k hk hjk
    obtain ⟨hj1,hjp⟩ := Finset.mem_Icc.1 hj
    obtain ⟨hk1,hkp⟩ := Finset.mem_Icc.1 hk
    have hne : j%p n≠k%p n := by
      intro he
      by_cases h1 : j=p n
      · rw [h1,Nat.mod_self] at he
        rw [Nat.mod_eq_of_lt (by omega : k<p n)] at he;omega
      · by_cases h2 : k=p n
        · rw [h2,Nat.mod_self,Nat.mod_eq_of_lt (by omega : j<p n)] at he;omega
        · rw [Nat.mod_eq_of_lt (by omega : j<p n),Nat.mod_eq_of_lt (by omega : k<p n)] at he
          exact hjk he
    have hDj := phase_third_disjoint (hG n) (Nat.mod_lt _ (hp n).1) (Nat.mod_lt _ (hp n).1) hne
    have hO : ∀ i≤p n,O n i=O n (i%p n) := by
      intro i hi
      unfold O
      by_cases h : i=p n
      · rw [h,Nat.mod_self,(hp n).periodic.2,(hG n).last,orbitPoint_zero]
      · rw [Nat.mod_eq_of_lt (by omega : i<p n)]
    have hDj' : Disjoint (O n j) (O n k) := by rw [hO j hjp,hO k hkp];exact hDj
    exact hDj'.mono (by rintro _ ⟨x,hx,rfl⟩;exact (hG n).near j hjp (hMem n hx.1))
      (by rintro _ ⟨x,hx,rfl⟩;exact (hG n).near k hkp (hMem n hx.1))
  exact actual_near_neutral_identity_extraction hd p c z hp hm0 hμ A l ω hl hω
    one_pos hB.le hSep hCoef ⟨1,one_pos,Eventually.of_forall hAnchor⟩ hρ K Φ (fun _=>id) K
    (fun n x _=>(hKa n x).differentiableAt.differentiableWithinAt) hBound hK0 (Or.inl fun _=>⟨rfl,rfl⟩)
    (fun n x _=>rfl) (fun n x _=>hF n x) hInj hPole hOverlap

end GeneralMultibrot.UnboundedBoundedIsolationIdentity
