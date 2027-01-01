/- SPDX-License-Identifier: Apache-2.0
Finite real periodic orbit compactness for the genuine degree-d
root model multiplied by any real scalar in [1/2,1]. This replaces
the quadratic-only orbit estimate x−1/x and ensures actual finite
nonpole limiting marks, not informal asymptotics. -/
module
public import GeneralMultibrot.SatelliteRootRealExpansion
public import GeneralMultibrot.SatelliteRootModelInfinity

@[expose] public section
open Set Filter Topology Metric Complex Polynomial Function
open GeneralMultibrot.SatelliteRootRealExpansion GeneralMultibrot.SatelliteTwoCoords
namespace GeneralMultibrot.SatelliteRealOrbitCompactness
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000

/-- Symmetric rational partial fractions on the real line away from
both pole sets, with every residue retained. -/
theorem root_model_symmetric_far {d : ℕ} (hd : 0<d) {z : ℂ}
    (hz : modelPoleRadius d<‖z‖) :
    rootHalfPlaneModel d z=z*(1-((modelDen d).roots.map fun b=>(b^2+1)/(z^2-b^2)).sum) := by
  have hDen (u : ℂ) (hu : modelPoleRadius d<‖u‖) : (modelDen d).eval u≠0 := by
    intro h
    have hm := (Polynomial.mem_roots (modelDen_ne_zero hd)).mpr h
    exact not_lt_of_ge (modelPole_le_radius hm) hu
  have hp := root_model_partial_nonpole hd (hDen z hz)
  have hm := root_model_partial_nonpole hd (hDen (-z) (by simpa using hz))
  rw [rootHalfPlaneModel_odd] at hm
  have hs : ((modelDen d).roots.map fun b=>(b^2+1)/(z-b)).sum-
      ((modelDen d).roots.map fun b=>(b^2+1)/(-z-b)).sum =
      2*z*((modelDen d).roots.map fun b=>(b^2+1)/(z^2-b^2)).sum := by
    rw [←Multiset.sum_map_sub,←Multiset.sum_map_mul_left]
    congr 1
    apply Multiset.map_congr rfl
    intro b hb
    have h₁ : z-b≠0 := sub_ne_zero.mpr (fun h=>not_lt_of_ge (modelPole_le_radius hb) (h ▸ hz))
    have h₃ : -z-b≠0 := sub_ne_zero.mpr (fun h=>not_lt_of_ge (modelPole_le_radius hb) (by rw [←h,norm_neg];exact hz))
    have h₂ : z+b≠0 := by intro h;apply h₃;linear_combination -h
    have h₄ : z^2-b^2≠0 := by rw [show z^2-b^2=(z-b)*(z+b) by ring];exact mul_ne_zero h₁ h₂
    field_simp [h₁,h₂,h₃,h₄]
    ring
  linear_combination (hp-hm-hs)/2

/-- All actual finite poles are in the interior of this explicit
radius. For real arguments beyond it, the normalized map strictly
reduces absolute value but by at most a factor of two. -/
def realOrbitRadius (d : ℕ) : ℝ := 2*modelPoleRadius d+2*modelPoleMass d+2

theorem realOrbitRadius_pos (d : ℕ) : 0<realOrbitRadius d := by
  unfold realOrbitRadius;linarith [modelPoleRadius_pos d,modelPoleMass_nonneg d]

theorem root_model_real_far {d : ℕ} (hd : 2≤d) {z : ℂ} (hreal : z.im=0)
    (hz : realOrbitRadius d<‖z‖) : ‖z‖/2≤‖rootHalfPlaneModel d z‖ ∧ ‖rootHalfPlaneModel d z‖<‖z‖ := by
  have hd0 : 0<d := by omega
  let S := (modelDen d).roots
  let x := z.re
  have hzEq : z=(x:ℂ) := by apply Complex.ext <;> simp [x,hreal]
  have hzn : 0<‖z‖ := (realOrbitRadius_pos d).trans hz
  have hR:=modelPoleRadius_pos d
  have hMass:=modelPoleMass_nonneg d
  have hzR : modelPoleRadius d<‖z‖ := by unfold realOrbitRadius at hz;linarith
  have hFar : 2*modelPoleRadius d<‖z‖ := by unfold realOrbitRadius at hz;linarith
  have hNorm : ‖z‖=|x| := by rw [hzEq,norm_real,Real.norm_eq_abs]
  have hsq : ‖z‖^2=x^2 := by rw [hNorm,sq_abs]
  have hBig : 4*modelPoleMass d<‖z‖^2 := by
    unfold realOrbitRadius at hz
    nlinarith [sq_nonneg (modelPoleMass d),mul_nonneg hMass (show 0≤‖z‖ by exact norm_nonneg _)]
  let a : ℂ→ℝ := fun b=>(b.re^2+1)/(x^2-b.re^2)
  have hb (b : ℂ) (hb : b∈S) : b=(b.re:ℂ) := by apply Complex.ext <;> simp [modelDen_roots_real hd0 hb]
  have hDen (b : ℂ) (hb' : b∈S) : ‖z‖^2/2≤x^2-b.re^2 := by
    have hhalf : ‖b‖≤‖z‖/2 := by linarith [modelPole_le_radius hb']
    have hh := pow_le_pow_left₀ (norm_nonneg b) hhalf 2
    rw [hb b hb',norm_real,Real.norm_eq_abs,sq_abs] at hh
    rw [hsq]
    nlinarith [hsq]
  have hApos (b : ℂ) (hb' : b∈S) : 0<a b := by
    exact div_pos (by positivity) (lt_of_lt_of_le (by positivity : 0<‖z‖^2/2) (hDen b hb'))
  have hSpos : 0<(S.map a).sum := by
    have hcard : S.card=d-1 := modelDen_roots_card hd0
    have hN : S≠0 := by intro h;rw [h,Multiset.card_zero] at hcard;omega
    obtain ⟨b,hb'⟩ := Multiset.exists_mem_of_ne_zero hN
    exact (hApos b hb').trans_le (Multiset.single_le_sum
      (s:=S.map a) (fun u hu=>by obtain ⟨b',hb',rfl⟩ := Multiset.mem_map.1 hu;exact (hApos b' hb').le)
      (a b) (Multiset.mem_map.mpr ⟨b,hb',rfl⟩))
  have hSL : (S.map a).sum≤2*modelPoleMass d/‖z‖^2 := by
    have he : 2*modelPoleMass d/‖z‖^2=(S.map fun b=>2*(b.re^2+1)/‖z‖^2).sum := by
      unfold modelPoleMass
      rw [←Multiset.sum_map_mul_left,←Multiset.sum_map_div]
    rw [he]
    apply Multiset.sum_map_le_sum_map
    intro b hb'
    calc a b≤(b.re^2+1)/(‖z‖^2/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) (hDen b hb')
      _ = _ := by ring
  have hSL' : (S.map a).sum<1/2 := hSL.trans_lt ((div_lt_iff₀ (by positivity)).2 (by linarith))
  have hCast (b : ℂ) (hb' : b∈S) : (b^2+1)/(z^2-b^2)=(a b:ℂ) := by
    rw [hb b hb',hzEq]
    dsimp [a];push_cast;rfl
  have hSumCast : (S.map fun b=>(b^2+1)/(z^2-b^2)).sum=((S.map a).sum:ℂ) := by
    rw [Multiset.map_congr rfl hCast]
    have he (T : Multiset ℂ) : (T.map fun b=>(a b:ℂ)).sum=((T.map a).sum:ℂ) := by
      induction T using Multiset.induction_on with
      | empty=>simp
      | cons b T ih=>simp [ih,Complex.ofReal_add]
    exact he S
  rw [root_model_symmetric_far hd0 hzR,show (S.map fun b=>(b^2+1)/(z^2-b^2)).sum=((S.map a).sum:ℂ) from hSumCast,
    norm_mul,show (1:ℂ)-↑((S.map a).sum)=((1-(S.map a).sum:ℝ):ℂ) by push_cast;rfl,
    norm_real,Real.norm_of_nonneg (by linarith)]
  exact ⟨by nlinarith,by nlinarith⟩

/-- The exact scalar multiple of the degree-d model on the positive
attracting side. -/
def scaledRoot (d : ℕ) (σ : ℝ) (z : ℂ) : ℂ := (σ:ℂ)*rootHalfPlaneModel d z

theorem scaledRoot_real (d : ℕ) (σ : ℝ) {z : ℂ} (hz : z.im=0) : (scaledRoot d σ z).im=0 := by
  have h : (rootHalfPlaneModel d z).im=0 := by simpa using root_model_iterate_real d hz 1
  simp [scaledRoot,mul_im,h]

theorem scaledRoot_iter_real (d : ℕ) (σ : ℝ) {z : ℂ} (hz : z.im=0) (j : ℕ) :
    ((scaledRoot d σ)^[j] z).im=0 := by
  induction j with
  | zero=>exact hz
  | succ j ih=>rw [Function.iterate_succ_apply'];exact scaledRoot_real d σ ih

/-- Every actual real periodic orbit of relative period m in the
positive scalar model stays in a fixed explicit compact disk,
independent of the near-parabolic parameter. -/
theorem scaled_real_periodic_bound {d m : ℕ} (hd : 2≤d) (hm : 0<m)
    {σ : ℝ} (hσ : (1/2:ℝ)≤σ) (hσ' : σ≤1) {z : ℂ} (hz : z.im=0)
    (hFix : (scaledRoot d σ)^[m] z=z) : ∀ j : ℕ,‖(scaledRoot d σ)^[j] z‖≤4^m*realOrbitRadius d := by
  let G := scaledRoot d σ
  let L := realOrbitRadius d
  have hL : 0<L := realOrbitRadius_pos d
  have hσ0 : 0<σ := by linarith
  have hStep (u : ℂ) (hu : u.im=0) (hfar : L<‖u‖) : ‖u‖/4≤‖G u‖ ∧ ‖G u‖<‖u‖ := by
    have hh := root_model_real_far hd hu hfar
    rw [show G u=(σ:ℂ)*rootHalfPlaneModel d u from rfl,norm_mul,norm_real,Real.norm_of_nonneg hσ0.le]
    exact ⟨by nlinarith [norm_nonneg (rootHalfPlaneModel d u)],(mul_le_of_le_one_left (norm_nonneg _) hσ').trans_lt hh.2⟩
  have hBack (u : ℂ) (hu : u.im=0) : ‖u‖≤4*max L ‖G u‖ := by
    by_cases h : L<‖u‖
    · linarith [(hStep u hu h).1,le_max_right L ‖G u‖]
    · linarith [le_max_left L ‖G u‖]
  intro j
  let w := G^[j] z
  have hw : w.im=0 := scaledRoot_iter_real d σ hz j
  have hwFix : G^[m] w=w := by
    change G^[m] (G^[j] z)=G^[j] z
    rw [←Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,hFix]
  have hr (k : ℕ) : (G^[k] w).im=0 := scaledRoot_iter_real d σ hw k
  have hSmall : ∃ k<m,‖G^[k] w‖≤L := by
    by_contra! h
    have hrec : ∀ k<m,‖G^[k+1] w‖<‖G^[k] w‖ := by
      intro k hk;rw [Function.iterate_succ_apply'];exact (hStep _ (hr k) (h k hk)).2
    have hdec : ∀ k≤m,‖G^[k] w‖≤‖w‖ ∧ (0<k→‖G^[k] w‖<‖w‖) := by
      intro k;induction k with
      | zero=>simp
      | succ k ih=>
        intro hk
        have hlt : k<m := by omega
        have he := (hrec k hlt).trans_le (ih hlt.le).1
        exact ⟨he.le,fun _=>he⟩
    have hh := (hdec m le_rfl).2 hm
    rw [hwFix] at hh
    exact (lt_irrefl ‖w‖) hh
  obtain ⟨k,hkm,hk⟩ := hSmall
  have hIterBack : ∀ k : ℕ,∀ i : ℕ,‖G^[i] w‖≤4^k*max L ‖G^[i+k] w‖ := by
    intro k;induction k with
    | zero=>intro i;simp
    | succ k ih=>
      intro i
      have hh := hBack (G^[i] w) (hr i)
      have hj := ih (i+1)
      rw [Function.iterate_succ_apply'] at hj
      -- use the actual next point in the max, retaining the first cutoff L
      have hNext : ‖G (G^[i] w)‖≤4^k*max L ‖G^[i+(k+1)] w‖ := by
        rw [show i+(k+1)=i+1+k by omega];exact hj
      have hLNext : L≤4^k*max L ‖G^[i+(k+1)] w‖ := by
        exact (le_max_left _ _).trans (le_mul_of_one_le_left (hL.le.trans (le_max_left L _)) (one_le_pow₀ (by norm_num)))
      rw [pow_succ]
      nlinarith [hh,mul_le_mul_of_nonneg_left (max_le hLNext hNext) (show (0:ℝ)≤4 by norm_num)]
  have hW := hIterBack k 0
  simp only [Function.iterate_zero_apply,zero_add] at hW
  rw [max_eq_left hk] at hW
  exact hW.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hkm.le) hL.le)

end
end GeneralMultibrot.SatelliteRealOrbitCompactness
