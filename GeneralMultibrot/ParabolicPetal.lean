/- Actual parabolic local dynamics in the arbitrary-degree family.
No Fatou classification, boundary regularity or a priori petal model
is assumed. The local coordinate is the reciprocal of the first
nontrivial return monomial. -/
module

public import GeneralMultibrot.InvariantProfileEndpoints
public import GeneralMultibrot.CriticalFatouSheet
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function Polynomial
open GeneralMultibrot.RationalRayLanding GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.FatouComponentCover

namespace GeneralMultibrot.ParabolicPetal
set_option maxHeartbeats 750000

/-- Exact Taylor factor of the ACTUAL translated parabolic return,
with finite positive order and nonzero leading coefficient. -/
theorem actual_parabolic_factor {d q : ℕ} (hd : 2≤d) {c b : ℂ}
    (hq : 0<q) (hfix : (criticalIter d c)^[q] b=b)
    (hμ : cycleMultiplier d c b q=1) :
    ∃ (k:ℕ) (H:ℂ[X]), 0<k ∧ H.eval 0≠0 ∧
      ∀ z,(criticalIter d c)^[q] (b+z)=b+z+z^(k+1)*H.eval z := by
  let P := (iteratedPolynomial d c q).comp (X+C b)-C b-X
  have hEval (z : ℂ) : P.eval z=(criticalIter d c)^[q] (b+z)-b-z := by
    simp [P,Polynomial.eval_comp,add_comm]
  have hP0 : P≠0 := by
    intro h
    have hAll : {z : ℂ | (criticalIter d c)^[q] z=z}=univ := by
      ext z
      simp only [Set.mem_ofPred_eq,mem_univ,iff_true]
      have he := hEval (z-b)
      rw [h,Polynomial.eval_zero,show b+(z-b)=z by ring] at he
      linear_combination -he
    have hf := finite_fixed_iterate hd c hq
    rw [hAll] at hf
    exact Set.infinite_univ.not_finite hf
  have hc0 : P.coeff 0=0 := by
    simpa [← Polynomial.coeff_zero_eq_eval_zero,hfix] using hEval 0
  have hc1 : P.coeff 1=0 := by
    have hD : HasDerivAt (fun z : ℂ=>(criticalIter d c)^[q] (b+z)-b-z) 0 0 := by
      have h := hasDerivAt_orbitPoint d c b q
      rw [hμ] at h
      have h' : HasDerivAt (fun z : ℂ=>b+z) 1 0 := (hasDerivAt_id' (0:ℂ)).const_add b
      have hh : HasDerivAt (fun w=>orbitPoint d c w q) (1:ℂ) (b+0) := by simpa using h
      have he := (hh.comp 0 h').sub_const b |>.sub (hasDerivAt_id' (0:ℂ))
      have hhEq : ((fun x : ℂ=>orbitPoint d c (b+x) q-b) - fun x=>x) = (fun z : ℂ=>(criticalIter d c)^[q] (b+z)-b-z) := rfl
      change HasDerivAt ((fun x : ℂ=>orbitPoint d c (b+x) q-b) - fun x=>x) (1*1-1:ℂ) 0 at he
      rw [hhEq] at he
      convert he using 1; norm_num
    have he : P.derivative.eval 0=0 := (P.hasDerivAt 0).unique (hD.congr_of_eventuallyEq (Eventually.of_forall fun z=>hEval z))
    simpa [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative] using he
  let m := P.natTrailingDegree
  have hm : 2≤m := Polynomial.le_natTrailingDegree hP0 (fun i hi=>by
    interval_cases i <;> assumption)
  obtain ⟨H,hH⟩ := (Polynomial.X_pow_dvd_iff.mpr (fun i hi=>Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi) :
      X^m∣P)
  have h0 : H.eval 0≠0 := by
    have hCoeff := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP0
    change P.coeff m≠0 at hCoeff
    rw [hH,mul_comm] at hCoeff
    have hEq : (H*X^m).coeff m=H.coeff 0 := by
      simpa only [zero_add] using Polynomial.coeff_mul_X_pow H m 0
    rw [hEq] at hCoeff
    simpa [← Polynomial.coeff_zero_eq_eval_zero] using hCoeff
  refine ⟨m-1,H,by omega,h0,fun z=>?_⟩
  have he := hEval z
  rw [hH, Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at he
  rw [show m-1+1=m by omega]
  linear_combination -he


/-- Elementary finite sum identity for the reciprocal coordinate;
it avoids any complex-power branch. -/
theorem sum_geometric_displacement (k : ℕ) (t : ℂ) :
    (1+t)^k-1=t*(∑ i∈Finset.range k,(1+t)^i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Finset.sum_range_succ]
    linear_combination ih

/-- In the actual first nonzero reciprocal monomial, a parabolic
iterate is asymptotically translation by one on the punctured disk. -/
theorem parabolic_reciprocal_translation {k:ℕ} (hk : 0<k)
    {H:ℂ[X]} (h0 : H.eval 0≠0) :
    let A : ℂ := -1/((k:ℂ)*H.eval 0)
    let W : ℂ→ℂ := fun z=>A/z^k
    let F : ℂ→ℂ := fun z=>z+z^(k+1)*H.eval z
    Tendsto (fun z=>W (F z)-W z) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
  intro A W F
  let v : ℂ→ℂ := fun z=>z^k*H.eval z
  let S : ℂ→ℂ := fun t=>∑ i∈Finset.range k,(1+t)^i
  have hv : Continuous v := (continuous_id.pow k).mul H.continuous
  have hv0 : v 0=0 := by simp [v,zero_pow hk.ne']
  have hS : Continuous S := continuous_finsetSum _ (fun i _ => ((continuous_const.add continuous_id).pow i))
  have hS0 : S 0=(k:ℂ) := by simp [S]
  have hmain : (fun z=>W (F z)-W z) =ᶠ[𝓝[≠] (0:ℂ)]
      (fun z=> -A*H.eval z*S (v z)/(1+v z)^k) := by
    have hsmall : ∀ᶠ z in 𝓝 (0:ℂ),1+v z≠0 := by
      exact (continuous_const.add hv).continuousAt.eventually_ne (by simp [hv0])
    filter_upwards [self_mem_nhdsWithin, hsmall.filter_mono nhdsWithin_le_nhds] with z hz hv'
    have hz0 : z≠0 := hz
    have hF : F z=z*(1+v z) := by dsimp [F,v]; rw [pow_succ]; ring
    have hgeom := sum_geometric_displacement k (v z)
    change (1+v z)^k-1=v z*S (v z) at hgeom
    change A/(F z)^k-A/z^k= -A*H.eval z*S (v z)/(1+v z)^k
    rw [hF,mul_pow]
    have alg (α x y a s : ℂ) (hx : x≠0) (hy : y≠0)
        (he : y-1=x*a*s) : α/(x*y)-α/x= -α*a*s/y := by
      field_simp
      linear_combination -α*he
    exact alg A (z^k) ((1+v z)^k) (H.eval z) (S (v z))
      (pow_ne_zero _ hz0) (pow_ne_zero _ hv') hgeom
  have hd : ContinuousAt (fun z : ℂ=> -A*H.eval z*S (v z)/(1+v z)^k) 0 := by
    apply ContinuousAt.div
    · exact ((continuous_const.mul H.continuous).mul (hS.comp hv)).continuousAt
    · exact (((continuous_const.add hv).pow k).continuousAt)
    · simp [hv0]
  have hval : -A*H.eval 0*S (v 0)/(1+v 0)^k=1 := by
    rw [hv0,hS0,add_zero,one_pow,div_one]
    dsimp [A]
    field_simp [h0,show (k:ℂ)≠0 by exact_mod_cast hk.ne']
  exact ((hval ▸ hd.tendsto).mono_left nhdsWithin_le_nhds).congr' hmain.symm


/-- Reciprocal monomial attracting sectors. The set may have several
components, as required for higher-order parabolic returns. -/
def petalDomain (k : ℕ) (A : ℂ) (R B : ℝ) : Set ℂ :=
  {z : ℂ | z≠0 ∧ R<(A/z^k).re ∧ |(A/z^k).im|<B*(A/z^k).re}

theorem petalDomain_open (k : ℕ) (A : ℂ) (R B : ℝ) :
    IsOpen (petalDomain k A R B) := by

  rw [isOpen_iff_mem_nhds]
  intro z hz
  let W := fun w : ℂ=>A/w^k
  have hW : ContinuousAt W z :=
    continuousAt_const.div (continuous_id.continuousAt.pow k) (pow_ne_zero _ hz.1)
  have hRe := (continuous_re.continuousAt.comp hW)
  have hIm := (continuous_im.continuousAt.comp hW).abs
  have h₀ : ∀ᶠ w in 𝓝 z,w≠0 := continuous_id.continuousAt.eventually_ne hz.1
  have h₁ : ∀ᶠ w in 𝓝 z,R<(W w).re := hRe.tendsto.eventually_const_lt hz.2.1
  have h₂ : ∀ᶠ w in 𝓝 z,|(W w).im|<B*(W w).re :=
    hIm.eventually_lt (hRe.const_mul B) hz.2.2
  filter_upwards [h₀,h₁,h₂] with w hw hR' hB'
  exact ⟨hw,hR',hB'⟩

/-- A sufficiently high reciprocal-sector point lies in any fixed
small Euclidean disk about zero. -/
theorem petal_norm_lt {k : ℕ} (_hk : 0<k) {A : ℂ} {R B r : ℝ}
    (hr : 0<r) (hR : ‖A‖/r^k≤R) {z : ℂ}
    (hz : z∈petalDomain k A R B) : ‖z‖<r := by
  by_contra! hzr
  have hden : 0<‖z‖^k := pow_pos (norm_pos_iff.mpr hz.1) _
  have hnorm : ‖A/z^k‖≤‖A‖/r^k := by
    rw [norm_div,norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hr _) (pow_le_pow_left₀ hr.le hzr _)
  exact (not_lt_of_ge (hnorm.trans hR)) (hz.2.1.trans_le (Complex.re_le_norm _))

/-- Exact nonlinear map carries the two actual sectors forward, and
increases the reciprocal real coordinate by at least 1/2 at each
step. This is a genuine Leau attracting region, not an assumed model. -/
theorem exists_invariant_petals {k : ℕ} (hk : 0<k) {H : ℂ[X]}
    (hH : H.eval 0≠0) :
    let A : ℂ := -1/((k:ℂ)*H.eval 0)
    let W : ℂ→ℂ := fun z=>A/z^k
    let F : ℂ→ℂ := fun z=>z+z^(k+1)*H.eval z
    ∃ R>0,∀ B : ℝ,1/2≤B→∀ z∈petalDomain k A R B,
      F z∈petalDomain k A R B ∧ (W z).re+1/2≤(W (F z)).re := by
  intro A W F
  have hδ : ∀ᶠ z in 𝓝[≠] (0:ℂ),‖W (F z)-W z-1‖<1/4 := by
    have h := (parabolic_reciprocal_translation hk hH).sub_const (1:ℂ)
    have hn := h.norm
    rw [sub_self,norm_zero] at hn
    exact hn.eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  have hsmall : ∀ᶠ z in 𝓝[≠] (0:ℂ),F z≠0 := by
    have hv : Continuous (fun z : ℂ=>1+z^k*H.eval z) :=
      continuous_const.add ((continuous_id.pow k).mul H.continuous)
    have he : ∀ᶠ z in 𝓝 (0:ℂ),1+z^k*H.eval z≠0 :=
      hv.continuousAt.eventually_ne (by simp [zero_pow hk.ne'])
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with z hz h'
    have hz0 : z≠0 := hz
    have e : F z=z*(1+z^k*H.eval z) := by dsimp [F]; rw [pow_succ]; ring
    exact e.symm ▸ mul_ne_zero hz0 h'
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp (hδ.and hsmall)
  let R := max 1 (‖A‖/r^k)
  refine ⟨R,lt_of_lt_of_le one_pos (le_max_left _ _),fun B hB z hz=>?_⟩
  have hzball : z∈ball 0 r := by
    rw [mem_ball_zero_iff]
    exact petal_norm_lt hk hr (le_max_right _ _) hz
  have he := hr' ⟨hzball,hz.1⟩
  have hdiff : ‖W (F z)-W z-1‖<1/4 := he.1
  have hre := Complex.abs_re_le_norm (W (F z)-W z-1)
  have him := Complex.abs_im_le_norm (W (F z)-W z-1)
  have hre' : (W z).re+3/4 < (W (F z)).re := by
    simp only [Complex.sub_re,Complex.one_re] at hre
    linarith [(abs_lt.mp (hre.trans_lt hdiff)).1]
  have him' : |(W (F z)).im-(W z).im|<1/4 := by
    simpa only [Complex.sub_im,Complex.one_im,sub_zero] using him.trans_lt hdiff
  refine ⟨⟨he.2,by linarith [hz.2.1],?_⟩,by linarith⟩
  have ht := abs_sub_abs_le_abs_sub (W (F z)).im (W z).im
  have hMul : B*(W z).re+1/4 < B*(W (F z)).re := by
    nlinarith [mul_lt_mul_of_pos_left hre' (show 0<B by linarith)]
  linarith [hz.2.2]

/-- Actual orbit of each point in an attracting region stays there
and tends to the parabolic point in centered coordinates. -/
theorem petal_iterate_converges {k : ℕ} (hk : 0<k) {A : ℂ} {R B : ℝ}
    {F : ℂ→ℂ} (_hR : 0<R)
    (hstep : ∀ z∈petalDomain k A R B,F z∈petalDomain k A R B ∧
      (A/z^k).re+1/2≤(A/(F z)^k).re)
    {z : ℂ} (hz : z∈petalDomain k A R B) :
    (∀ j : ℕ,F^[j] z∈petalDomain k A R B) ∧ Tendsto (fun j : ℕ=>F^[j] z) atTop (𝓝 0) := by
  have hmem (j : ℕ) : F^[j] z∈petalDomain k A R B := by
    induction j with
    | zero => exact hz
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (hstep _ ih).1
  have hbound (j : ℕ) : (A/z^k).re+(j:ℝ)/2≤(A/(F^[j] z)^k).re := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      push_cast
      linarith [(hstep _ (hmem j)).2]
  refine ⟨hmem,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have htime : Tendsto (fun j : ℕ=>(A/z^k).re+(j:ℝ)/2) atTop atTop := by
    have h := tendsto_natCast_atTop_atTop.const_mul_atTop (show 0<(1:ℝ)/2 by norm_num)
    simpa only [div_eq_mul_inv,mul_comm,add_comm,one_mul] using tendsto_atTop_add_const_right _ (A/z^k).re h
  filter_upwards [htime.eventually_gt_atTop (‖A‖/ε^k)] with j hj
  have hm := hmem j
  have hf : F^[j] z∈petalDomain k A (‖A‖/ε^k) B :=
    ⟨hm.1,hj.trans_le (hbound j),hm.2.2⟩
  simpa [dist_zero_right] using petal_norm_lt hk hε le_rfl hf


/-- Each high point in the narrower attracting sector has a Euclidean
disk of radius comparable to its distance from the parabolic point,
contained in the wider attracting sector. -/
theorem petal_interior_disk {k : ℕ} (A : ℂ) {R : ℝ} (hR : 0<R) :
    ∃ η>0,η<1 ∧ ∀ z∈petalDomain k A (2*R) (1/2),
      ball z (η*‖z‖)⊆petalDomain k A R 1 := by
  let G : ℂ→ℂ := fun w=>1/w^k
  have hG : ContinuousAt G 1 := continuousAt_const.div
    (continuous_id.continuousAt.pow k) (by simp)
  have hG1 : G 1=1 := by simp [G]
  have hsmall : ∀ᶠ w in 𝓝 (1:ℂ),‖G w-1‖<1/10 := by
    have ht := (hG.tendsto.sub_const (1:ℂ)).norm
    rw [hG1,sub_self,norm_zero] at ht
    exact ht.eventually_lt_const (by norm_num)
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  let η := min ε (1/2)
  have hη : 0<η := lt_min hε (by norm_num)
  have hη' : η<1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨η,hη,hη',fun z hz w hw=>?_⟩
  let W := fun z : ℂ=>A/z^k
  have hz0 := hz.1
  have hzN := norm_pos_iff.mpr hz0
  have hw0 : w≠0 := by
    intro he
    rw [he,mem_ball_iff_norm,zero_sub,norm_neg] at hw
    have h := mul_lt_mul_of_pos_right hη' hzN
    linarith
  let u := w/z
  have hu : u∈ball 1 ε := by
    rw [mem_ball_iff_norm]
    have he : u-1=(w-z)/z := by dsimp [u]; field_simp
    rw [he,norm_div]
    apply (div_lt_iff₀ hzN).mpr
    exact (mem_ball_iff_norm.mp hw).trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hzN.le)
  have hpert : W w-W z=W z*(G u-1) := by
    dsimp [W,G,u]
    rw [div_pow,div_div_eq_mul_div]
    field_simp
  have hre : 0<(W z).re := by linarith [hz.2.1]
  have hn : ‖W z‖≤(3/2)*(W z).re := by
    have hh := Complex.norm_le_abs_re_add_abs_im (W z)
    have hh' : |(W z).im| < (1/2:ℝ)*(W z).re := hz.2.2
    rw [abs_of_pos hre] at hh
    linarith
  have hdiff : ‖W w-W z‖<(3/20)*(W z).re := by
    rw [hpert,norm_mul]
    have hWN : 0<‖W z‖ := hre.trans_le (Complex.re_le_norm _)
    have h := mul_lt_mul_of_pos_left (hε' u hu) hWN
    nlinarith
  have hRe := Complex.abs_re_le_norm (W w-W z)
  have hIm := Complex.abs_im_le_norm (W w-W z)
  simp only [Complex.sub_re,Complex.sub_im] at hRe hIm
  have hRe' := (abs_lt.mp (hRe.trans_lt hdiff)).1
  have hIm' := abs_sub_abs_le_abs_sub (W w).im (W z).im
  refine ⟨hw0,by linarith [hz.2.1],?_⟩
  have hImz : |(W z).im|<(1/2:ℝ)*(W z).re := hz.2.2
  linarith [hIm.trans_lt hdiff,hIm']

/-- High real reciprocal coordinate points exist in every nontrivial
attracting petal system. -/
theorem petal_real_point {k : ℕ} (hk : 0<k) {A : ℂ} (hA : A≠0)
    {T : ℝ} (hT : 0<T) :
    ∃ z : ℂ,z≠0 ∧ A/z^k=T := by
  let a := A/(T:ℂ)
  obtain ⟨z,hz⟩ := criticalIter_surjective k hk (0:ℂ) a
  have hz' : z^k=a := by simpa [criticalIter] using hz
  have hz0 : z≠0 := by
    intro h
    rw [h,zero_pow hk.ne'] at hz'
    exact (div_ne_zero hA (by exact_mod_cast hT.ne')) hz'.symm
  refine ⟨z,hz0,?_⟩
  rw [hz']
  dsimp [a]
  field_simp

/-- Every actual point with bounded return orbit has bounded full
orbit (hence belongs to the actual filled Julia set). -/
theorem mem_filled_of_return_tendsto {d q : ℕ} (hd : 2≤d)
    {c b z : ℂ} (hq : 0<q)
    (hlim : Tendsto (fun j : ℕ=>((criticalIter d c)^[q])^[j] z) atTop (𝓝 b)) :
    z∈filledJuliaSet d c := by
  let G := greenPotential d c z
  have hgreen : Tendsto (fun j : ℕ=>greenPotential d c (((criticalIter d c)^[q])^[j] z))
      atTop (𝓝 (greenPotential d c b)) := by
    have hp : Continuous (fun w : ℂ=>(c,w)) := continuous_const.prodMk continuous_id
    have hc := (continuous_greenPotential d hd).comp hp
    exact (hc.tendsto b).comp hlim
  have he (j : ℕ) : greenPotential d c (((criticalIter d c)^[q])^[j] z)=((d:ℝ)^q)^j*G := by
    rw [← Function.iterate_mul,greenPotential_iterate d hd,pow_mul]
  have hG : 0≤G := greenPotential_nonneg d hd c z
  apply (mem_filledJuliaSet_iff_green hd).mpr
  by_contra hne
  have hpos : 0<G := lt_of_le_of_ne hG (Ne.symm hne)
  have hdq : 1<(d:ℝ)^q := one_lt_pow₀ (by exact_mod_cast (show 1<d by omega)) hq.ne'
  have ht : Tendsto (fun j : ℕ=>((d:ℝ)^q)^j*G) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hdq).atTop_mul_const hpos
  have hlim' := hgreen.congr he
  exact (not_tendsto_atTop_of_tendsto_nhds hlim') ht


/-- An actual parabolic point has an attracting open set of filled
Julia interior, containing the entire forward return orbit of a
nonfixed point together with disks of relative radius η at every
point on that orbit. The first-return displacement divided by
distance to the parabolic point tends to zero. -/
theorem actual_parabolic_petal_disks {d q : ℕ} (hd : 2≤d) {c b : ℂ}
    (hq : 0<q) (hfix : (criticalIter d c)^[q] b=b) (hμ : cycleMultiplier d c b q=1) :
    ∃ (z : ℂ) (η : ℝ) (P : Set ℂ),0<η ∧ z∈P ∧ z≠b ∧ IsOpen P ∧
      P⊆interior (filledJuliaSet d c) ∧
      MapsTo ((criticalIter d c)^[q]) P P ∧
      (∀ w∈P,Tendsto (fun j : ℕ=>((criticalIter d c)^[q])^[j] w) atTop (𝓝 b)) ∧
      ((criticalIter d c)^[q] z≠z) ∧
      (∀ j : ℕ, let y := ((criticalIter d c)^[q])^[j] z
        ; y≠b ∧ ball y (η*‖y-b‖)⊆P) ∧
      (Tendsto (fun j : ℕ=>let y := ((criticalIter d c)^[q])^[j] z
        ; ‖(criticalIter d c)^[q] y-y‖/‖y-b‖) atTop (𝓝 0)) ∧
      (criticalIter d c)^[q] z∈ball z (η*‖z-b‖) := by
  obtain ⟨k,H,hk,hH,hfac⟩ := actual_parabolic_factor hd hq hfix hμ
  let A : ℂ := -1/((k:ℂ)*H.eval 0)
  let F : ℂ→ℂ := fun w=>w+w^(k+1)*H.eval w
  let W : ℂ→ℂ := fun w=>A/w^k
  let F₀ := (criticalIter d c)^[q]
  have hA : A≠0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero (by exact_mod_cast hk.ne') hH)
  obtain ⟨R,hR,hstep⟩ := exists_invariant_petals hk hH
  let Q := petalDomain k A R 1
  let S := petalDomain k A (2*R) (1/2)
  let P := (fun w : ℂ=>w-b)⁻¹' Q
  have hQ : IsOpen Q := petalDomain_open _ _ _ _
  have hP : IsOpen P := hQ.preimage (continuous_id.sub continuous_const)
  have hQstep : ∀ w∈Q,F w∈Q ∧ (W w).re+1/2≤(W (F w)).re := hstep 1 (by norm_num)
  have hSstep : ∀ w∈S,F w∈S ∧ (W w).re+1/2≤(W (F w)).re := by
    intro w hw
    have hrw : w∈petalDomain k A R (1/2) :=
      ⟨hw.1,by linarith [hw.2.1],hw.2.2⟩
    obtain ⟨hm,hbnd⟩ := hstep (1/2) le_rfl w hrw
    exact ⟨⟨hm.1,by linarith [hw.2.1],hm.2.2⟩,hbnd⟩
  have hconj (w : ℂ) : F₀ (b+w)=b+F w := by
    dsimp [F₀,F]; rw [hfac]; ring
  have hiter (j : ℕ) (w : ℂ) : F₀^[j] (b+w)=b+F^[j] w := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,hconj]
  have hPmap : MapsTo F₀ P P := by
    intro w hw
    have h := hQstep (w-b) hw
    change F₀ w-b∈Q
    have e := hconj (w-b)
    rw [show b+(w-b)=w by ring] at e
    rw [e,add_sub_cancel_left]
    exact h.1
  have hPconv : ∀ w∈P,Tendsto (fun j : ℕ=>F₀^[j] w) atTop (𝓝 b) := by
    intro w hw
    have hlim := (petal_iterate_converges hk hR hQstep hw).2
    refine (show Tendsto (fun j : ℕ=>b+F^[j] (w-b)) atTop (𝓝 b) from by
      simpa [zero_add] using hlim.const_add b).congr fun j=>?_
    rw [← hiter,show b+(w-b)=w by ring]
  have hPK : P⊆filledJuliaSet d c := fun w hw=>mem_filled_of_return_tendsto hd hq (hPconv w hw)
  have hPI := interior_maximal hPK hP
  obtain ⟨η,hη,hη',hdisk⟩ := petal_interior_disk (k:=k) A hR
  have hv : Continuous (fun w : ℂ=>w^k*H.eval w) := (continuous_id.pow k).mul H.continuous
  have hsmall : ∀ᶠ w in 𝓝 (0:ℂ),‖w^k*H.eval w‖<η := by
    apply hv.norm.continuousAt.tendsto.eventually_lt_const
    simp [zero_pow hk.ne',hη]
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  let T := max (2*R) (‖A‖/r^k)+1
  have hT : 0<T := by linarith [le_max_left (2*R) (‖A‖/r^k)]
  obtain ⟨w,hw0,hwReal⟩ := petal_real_point hk hA hT
  have hwS : w∈S := by
    change w≠0 ∧ 2*R<(A/w^k).re ∧ |(A/w^k).im|<(1/2:ℝ)*(A/w^k).re
    rw [hwReal,Complex.ofReal_re,Complex.ofReal_im,abs_zero]
    refine ⟨hw0,by linarith [le_max_left (2*R) (‖A‖/r^k)],by positivity⟩
  have hwr : w∈ball 0 r := by
    apply mem_ball_zero_iff.mpr
    have hwR : w∈petalDomain k A (‖A‖/r^k) (1/2) :=
      ⟨hw0,by rw [hwReal,Complex.ofReal_re]; linarith [le_max_right (2*R) (‖A‖/r^k)],hwS.2.2⟩
    exact petal_norm_lt hk hr le_rfl hwR
  have hwQ : w∈Q := ⟨hw0,by linarith [hwS.2.1],by linarith [hwS.2.2,hwS.2.1]⟩
  let z := b+w
  have hzP : z∈P := by change b+w-b∈Q; rwa [add_sub_cancel_left]
  have hz0 : z≠b := by dsimp [z]; exact add_ne_left.mpr hw0
  have hFz : F₀ z≠z := by
    intro he
    have he' : F w=w := by
      have h := hconj w
      rw [← show z=b+w from rfl,he] at h
      exact add_left_cancel h.symm
    have hp := (hSstep w hwS).2
    rw [he'] at hp
    linarith
  have hmem (j : ℕ) : F^[j] w∈S := (petal_iterate_converges hk (by positivity) hSstep hwS).1 j
  have hlim := (petal_iterate_converges hk (by positivity) hSstep hwS).2
  refine ⟨z,η,P,hη,hzP,hz0,hP,hPI,hPmap,hPconv,hFz,?_,?_,?_⟩
  · intro j
    rw [show F₀^[j] z=b+F^[j] w from hiter j w]
    have h := hmem j
    have hN : b+F^[j] w-b=F^[j] w := by ring
    refine ⟨add_ne_left.mpr h.1,fun y hy=>?_⟩
    rw [hN] at hy
    change y-b∈Q
    apply hdisk _ h
    rw [mem_ball_iff_norm] at hy ⊢
    exact (show ‖y-b-F^[j] w‖=‖y-(b+F^[j] w)‖ by congr 1; ring) ▸ hy
  · have ht := (hv.continuousAt.tendsto.comp hlim).norm
    rw [show (0:ℂ)^k*H.eval 0=0 by simp [zero_pow hk.ne'],norm_zero] at ht
    refine ht.congr fun j=>?_
    change ‖(F^[j] w)^k*H.eval (F^[j] w)‖=‖F₀ (F₀^[j] z)-F₀^[j] z‖/‖F₀^[j] z-b‖
    rw [show F₀^[j] z=b+F^[j] w from hiter j w,hconj]
    have he : b+F (F^[j] w)-(b+F^[j] w)=F^[j] w*((F^[j] w)^k*H.eval (F^[j] w)) := by
      dsimp [F]; rw [pow_succ]; ring
    rw [he,add_sub_cancel_left,norm_mul]
    field_simp [norm_ne_zero_iff.mpr (hmem j).1]
    simp only [norm_mul]; ring
  · rw [mem_ball_iff_norm]
    change ‖F₀ (b+w)-(b+w)‖<η*‖b+w-b‖
    rw [hconj,add_sub_cancel_left]
    have he : b+F w-(b+w)=w*(w^k*H.eval w) := by dsimp [F]; rw [pow_succ]; ring
    rw [he,norm_mul,mul_comm]
    exact mul_lt_mul_of_pos_right (hr' w hwr) (norm_pos_iff.mpr hw0)

end GeneralMultibrot.ParabolicPetal
