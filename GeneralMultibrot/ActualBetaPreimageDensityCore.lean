/-
Actual preimages of a nonzero fixed point are dense in the true Julia
boundary, reduced to the explicit elementary Schottky disk bound.
The reduction (not an axiom) is degree independent. Preimage rays are
obtained by actual power-lifting and degree-d rotational symmetry.
-/
module
public import GeneralMultibrot.ActualOrbitPortraitUnlink
public import GeneralMultibrot.LittleCycleDynamics
public import GeneralMultibrot.RayPullbackLanding

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalBoettcherGlobal GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.RayPullbackLanding
open GeneralMultibrot.LittleCycleDynamics

namespace GeneralMultibrot.ActualBetaPreimageDensityCore
set_option maxHeartbeats 1500000

/-- The classical omitted-pair estimate. Kept as a proposition until
the independent elementary proof is integrated. -/
def SchottkyDiskBound : Prop :=
  ∀ K : ℝ,∃ S : ℝ,∀ g : ℂ→ℂ,DifferentiableOn ℂ g (ball 0 1)→
    (∀ w∈ball (0:ℂ) 1,g w≠0 ∧ g w≠1)→‖g 0‖≤K→
    ∀ w : ℂ,‖w‖≤1/2→‖g w‖≤S

theorem rotation_root_power {d : ℕ} (hd : 2≤d) (j : ℤ) :
    (phaseAngle ((j:ℝ)/d))^d=1 := by
  have hd0 : (0:ℝ)≠d := by exact_mod_cast (show d≠0 by omega).symm
  rw [← phaseAngle_pow,show (d:ℝ)*((j:ℝ)/d)=j from by field_simp]
  rw [← zero_add (j:ℝ),phaseAngle_add_int]
  simp [phaseAngle]

/-- Any nonzero fixed point has a distinct rotational preimage. -/
theorem exists_distinct_fixed_preimage {d : ℕ} (hd : 2≤d) {c b : ℂ}
    (hb : b≠0) (hfix : criticalIter d c b=b) :
    ∃ v : ℂ,v≠b∧criticalIter d c v=b := by
  let v := phaseAngle (1/(d:ℝ))*b
  have hdR : 1<(d:ℝ) := by exact_mod_cast (show 1<d by omega)
  have hd0 := zero_lt_one.trans hdR
  have hphase : phaseAngle (1/(d:ℝ))≠1 := by
    intro he
    have h0 : phaseAngle 0=1 := by simp [phaseAngle]
    rw [← h0] at he
    obtain ⟨j,hj⟩ := phaseAngle_eq_iff.1 he
    have h0' : (0:ℝ)<j := by linarith [div_pos one_pos hd0]
    have h1' : (j:ℝ)<1 := by linarith [(div_lt_one hd0).2 hdR]
    have hj0 : 0<j := by exact_mod_cast h0'
    have hj1 : j<1 := by exact_mod_cast h1'
    omega
  refine ⟨v,?_,?_⟩
  · intro he
    apply hphase
    exact mul_right_cancel₀ hb (he.trans (one_mul b).symm)
  · change (phaseAngle (1/(d:ℝ))*b)^d+c=b
    rw [mul_pow,show (phaseAngle (1/(d:ℝ)))^d=1 from by simpa only [Int.cast_one] using rotation_root_power hd 1,one_mul]
    exact hfix

/-- Classical actual boundary preimage density, from the explicit
Schottky bound and the bounded orbit at the boundary point itself. -/
theorem fixed_preimages_dense_boundary {d : ℕ} (hd : 2≤d)
    (hSch : SchottkyDiskBound) {c b z : ℂ} (hb : b≠0)
    (hfix : criticalIter d c b=b)
    (hz : z∈frontier (filledJuliaSet d c)) {δ : ℝ} (hδ : 0<δ) :
    ∃ n : ℕ,∃ y : ℂ,‖y-z‖<δ ∧ orbitPoint d c y n=b := by
  obtain ⟨b',hb'ne,hb'⟩ := exists_distinct_fixed_preimage hd hb hfix
  have hgap : b'-b≠0 := sub_ne_zero.2 hb'ne
  have hgap0 : 0<‖b'-b‖ := norm_pos_iff.2 hgap
  have hzK : z∈filledJuliaSet d c := by
    have h := hz.1
    rwa [(isClosed_filledJuliaSet hd c).closure_eq] at h
  let R := 1+‖c‖
  have hR (n : ℕ) : ‖orbitPoint d c z n‖≤R := iterate_filled_norm_bound d hd hzK n
  obtain ⟨S,hS⟩ := hSch ((R+‖b‖)/‖b'-b‖)
  by_contra! hNo
  let F : ℕ→ℂ→ℂ := fun n w=>(orbitPoint d c (z+(δ:ℂ)*w) n-b)/(b'-b)
  have hFd (n : ℕ) : DifferentiableOn ℂ (F n) (ball 0 1) := by
    unfold F
    have hD : Differentiable ℂ (fun z : ℂ=>orbitPoint d c z n) := fun z=>(hasDerivAt_orbitPoint d c z n).differentiableAt
    exact (((hD.comp (by fun_prop : Differentiable ℂ (fun w : ℂ=>z+(δ:ℂ)*w))).sub_const b).div_const _).differentiableOn
  have hNear (w : ℂ) (hw : w∈ball (0:ℂ) 1) : ‖z+(δ:ℂ)*w-z‖<δ := by
    rw [add_sub_cancel_left,norm_mul,norm_real,Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hw)
  have hFO (n : ℕ) (w : ℂ) (hw : w∈ball (0:ℂ) 1) : F n w≠0 ∧ F n w≠1 := by
    constructor
    · exact div_ne_zero (sub_ne_zero.2 (hNo n _ (hNear w hw))) hgap
    · intro he
      have he' := (div_eq_one_iff_eq hgap).1 he
      have hEq : orbitPoint d c (z+(δ:ℂ)*w) n=b' := by linear_combination he'
      apply hNo (n+1) _ (hNear w hw)
      rw [orbitPoint_succ,hEq]
      exact hb'
  have hF0 (n : ℕ) : ‖F n 0‖≤(R+‖b‖)/‖b'-b‖ := by
    dsimp [F]
    rw [mul_zero,add_zero,norm_div]
    gcongr
    exact (norm_sub_le _ _).trans (by linarith [hR n])
  have hFbound (n : ℕ) (w : ℂ) (hw : ‖w‖≤1/2) :
      ‖orbitPoint d c (z+(δ:ℂ)*w) n‖≤S*‖b'-b‖+‖b‖ := by
    have h := hS (F n) (hFd n) (hFO n) (hF0 n) w hw
    dsimp [F] at h
    rw [norm_div,div_le_iff₀ hgap0] at h
    have hh := norm_add_le (orbitPoint d c (z+(δ:ℂ)*w) n-b) b
    rw [sub_add_cancel] at hh
    linarith
  have hball : ball z (δ/2)⊆filledJuliaSet d c := by
    intro y hy
    let w := (y-z)/(δ:ℂ)
    have hw : ‖w‖≤1/2 := by
      dsimp [w]
      rw [norm_div,norm_real,Real.norm_of_nonneg hδ.le,div_le_iff₀ hδ]
      have h := mem_ball_iff_norm.1 hy
      linarith
    have hEq : z+(δ:ℂ)*w=y := by
      have hδC : (δ:ℂ)≠0 := by exact_mod_cast hδ.ne'
      dsimp [w];field_simp;ring
    change Bornology.IsBounded (range fun n : ℕ=>orbitPoint d c y n)
    refine isBounded_iff_forall_norm_le.2 ⟨S*‖b'-b‖+‖b‖,?_⟩
    rintro _ ⟨n,rfl⟩
    have h := hFbound n w hw
    rwa [hEq] at h
  exact hz.2 (mem_interior.2 ⟨ball z (δ/2),hball,isOpen_ball,mem_ball_self (half_pos hδ)⟩)

/-- Every actual preimage of a landed point is itself the landing of
an actual exterior ray. Critical preimages are included. -/
theorem preimage_of_ray_landing_has_ray {d : ℕ} (hd : 2≤d)
    {c y x : ℂ} (hc : c∈multibrotSet d)
    {θ : ℝ} (hθ : θ∈landingAngles d hd c y) (hx : criticalIter d c x=y) :
    ∃ α : ℝ,α∈landingAngles d hd c x := by
  let α := θ/(d:ℝ)
  have hd0 : (d:ℝ)≠0 := Nat.cast_ne_zero.2 (by omega)
  have hPhase : (phaseAngle α)^d=phaseAngle θ := by
    rw [← phaseAngle_pow,show (d:ℝ)*α=θ from by dsimp [α];field_simp]
  have hL : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c ((phaseAngle α)^d)) (𝓝[>] 0) (𝓝 y) := by
    rw [hPhase];exact hθ
  obtain ⟨z,hz,_,hzL⟩ := ray_landing_pullback hd (globalChart d hd) hc (norm_phaseAngle α) hL
  have hzPow : z^d=x^d := by
    have h := hz.trans hx.symm
    unfold criticalIter at h
    exact add_right_cancel h
  by_cases hz0 : z=0
  · have hx0 : x=0 := by
      by_contra he
      rw [hz0,zero_pow (by omega)] at hzPow
      exact pow_ne_zero _ he hzPow.symm
    exact ⟨α,hx0.symm ▸ hz0 ▸ hzL⟩
  have hR : (x/z)^d=1 := by rw [div_pow,← hzPow,div_self (pow_ne_zero _ hz0)]
  obtain ⟨a,ha⟩ := exists_real_angle (Complex.norm_eq_one_of_pow_eq_one hR (by omega : d≠0))
  have he : phaseAngle ((d:ℝ)*a)=phaseAngle 0 := by rw [phaseAngle_pow,ha,hR,phaseAngle];simp
  obtain ⟨j,hj⟩ := phaseAngle_eq_iff.1 he
  have ha' : a=(j:ℝ)/d := by apply (eq_div_iff hd0).2;linarith
  have hX : phaseAngle ((j:ℝ)/d)*z=x := by rw [← ha',ha,div_mul_cancel₀ _ hz0]
  exact ⟨α+(j:ℝ)/d,hX ▸ landingAngles_rotate hd hc (show α∈landingAngles d hd c z from hzL) j⟩

theorem iterate_preimage_of_ray_landing_has_ray {d : ℕ} (hd : 2≤d)
    {c y x : ℂ} (hc : c∈multibrotSet d)
    {θ : ℝ} (hθ : θ∈landingAngles d hd c y) {n : ℕ} (hx : orbitPoint d c x n=y) :
    ∃ α : ℝ,α∈landingAngles d hd c x := by
  induction n generalizing x with
  | zero =>
    rw [orbitPoint_zero] at hx
    exact ⟨θ,hx.symm ▸ hθ⟩
  | succ n ih =>
    rw [show orbitPoint d c x (n+1)=orbitPoint d c (criticalIter d c x) n from by
      rw [orbitPoint_add];rfl] at hx
    obtain ⟨α,hα⟩ := ih hx
    exact preimage_of_ray_landing_has_ray hd hc hα rfl

end GeneralMultibrot.ActualBetaPreimageDensityCore
