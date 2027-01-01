/-
Rescaled analytic external-ray profiles at actual parameter-ray
accumulation parameters, for arbitrary unicritical degree d. The method
is inspired by Petersen--Ryd, Convergence of rational rays in parameter
spaces, Proposition 1.1 (IMFUFA 355/98). The profiles here are formed
directly from the fully checked actual global Böttcher chart.
-/
module

public import GeneralMultibrot.PeriodicParameterExclusion
public import GeneralMultibrot.RayNormalFamily
public import GeneralMultibrot.PostcriticalIntegral

noncomputable section
@[expose] public section

open Set Filter Topology Metric Complex Function
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ExteriorCovering
open GeneralMultibrot.PeriodicParameterExclusion GeneralMultibrot.RayNormalFamily

namespace GeneralMultibrot.ParameterRayClassification
set_option maxHeartbeats 750000

/-- Inverse chart holomorphy above the true critical potential, including
escaping parameters. This is not restricted to connected Julia sets. -/
theorem inverse_differentiableOn_round {d : ℕ} (hd : 2≤d)
    {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ) (c : ℂ) :
    DifferentiableOn ℂ (fun w => χ (c,w)) {w : ℂ | Real.exp (greenPotential d c 0) < ‖w‖} := by
  let U := greenSuperlevel d c (greenPotential d c 0)
  have hU : IsOpen U := greenSet_isOpen hd c isOpen_Ioi
  have hmap : ∀ z ∈ U, (c,z) ∈ dynamicalDomain d := fun z hz => hz
  have hφ : DifferentiableOn ℂ (fun z => φ (c,z)) U :=
    C.holo hU (differentiableOn_const c) differentiableOn_id hmap
  have hinj : InjOn (fun z => φ (c,z)) U := by
    intro z hz w hw e
    have he := C.chi_phi (c,z) (hmap z hz)
    have he' := C.chi_phi (c,w) (hmap w hw)
    change φ (c,z) = φ (c,w) at e
    rw [e] at he
    exact he.symm.trans he'
  let V : Set ℂ := {w | Real.exp (greenPotential d c 0) < ‖w‖}
  have hV : IsOpen V := isOpen_lt continuous_const continuous_norm
  have hround : ∀ w∈V, (c,w)∈dynamicalRound d := fun w hw => hw
  have hχ : ContinuousOn (fun w => χ (c,w)) V :=
    C.chi_cont.comp (continuous_const.prodMk continuous_id).continuousOn hround
  intro w hw
  have hz : χ (c,w)∈U := C.chi_maps (c,w) (hround w hw)
  have hder := (hφ.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hne := ProperExterior.deriv_ne_zero_of_injOn hU hφ hinj hz
  have he : ∀ᶠ v in 𝓝 w, φ (c,χ (c,v))=v :=
    (show ∀ᶠ v in 𝓝 w,v∈V from hV.mem_nhds hw).mono fun v hv => C.phi_chi (c,v) (hround v hv)
  exact (HasDerivAt.of_local_left_inverse (hχ.continuousAt (hV.mem_nhds hw))
    hder hne he).differentiableAt.differentiableWithinAt

/-- Common half-plane on which every normalized parameter ray profile
and every forward iterate are above the actual critical height. -/
def profileDomain : Set ℂ := {w | (1:ℝ)/2 < w.re}

theorem isOpen_profileDomain : IsOpen profileDomain :=
  isOpen_lt continuous_const Complex.continuous_re

theorem convex_profileDomain : Convex ℝ profileDomain :=
  (convex_Ioi ((1:ℝ)/2)).linear_preimage Complex.reLm

theorem one_mem_profileDomain : (1:ℂ)∈profileDomain := by
  change (1:ℝ)/2<(1:ℂ).re
  norm_num

theorem powScale_mem_profileDomain {d n : ℕ} (hd : 2≤d) {w : ℂ}
    (hw : w∈profileDomain) :
    ((d:ℂ)^n*w)∈profileDomain := by
  change (1:ℝ)/2<((d:ℂ)^n*w).re
  rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  have h : (1:ℝ)≤(d:ℝ)^n := one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  change (1:ℝ)/2 < w.re at hw
  exact hw.trans_le (le_mul_of_one_le_left (by linarith) h)

/-- Real scale of the actual critical value after n forward iterates. -/
def profileHeight (d : ℕ) (c : ℂ) (n : ℕ) : ℝ :=
  (d:ℝ)^(n+1)*greenPotential d c 0

/-- Actual inverse Böttcher coordinate of the rescaled phase chart. -/
def profile (d : ℕ) (χ : ℂ × ℂ → ℂ) (c u : ℂ) (n : ℕ) (w : ℂ) : ℂ :=
  χ (c,Complex.exp ((profileHeight d c n:ℂ)*w)*u^(d^n))

section Actual
variable {d : ℕ} (hd : 2≤d) {φ χ : ℂ × ℂ → ℂ} (C : GlobalChart d φ χ)
include hd C

omit C in
theorem profile_target {c u : ℂ} (hc : c∉multibrotSet d) (hu : ‖u‖=1)
    (n : ℕ) {w : ℂ} (hw : w∈profileDomain) :
    (c,Complex.exp ((profileHeight d c n:ℂ)*w)*u^(d^n)) ∈ dynamicalRound d := by
  change Real.exp (greenPotential d c 0) <
    ‖Complex.exp ((profileHeight d c n:ℂ)*w)*u^(d^n)‖
  rw [norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_exp,Complex.re_ofReal_mul,Real.exp_lt_exp]
  have hG := greenPotential_pos_of_not_mem hd hc
  have hdR : (2:ℝ)≤d := by exact_mod_cast hd
  have hpow : (2:ℝ)≤(d:ℝ)^(n+1) :=
    hdR.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero n))
  change (1:ℝ)/2 < w.re at hw
  unfold profileHeight
  have hmul : 1<(d:ℝ)^(n+1)*w.re := by
    calc 1<2*w.re := by linarith
         _≤_ := mul_le_mul_of_nonneg_right hpow (by linarith)
  nlinarith [mul_lt_mul_of_pos_right hmul hG]

theorem profile_differentiableOn {c u : ℂ} (hc : c∉multibrotSet d) (hu : ‖u‖=1)
    (n : ℕ) : DifferentiableOn ℂ (profile d χ c u n) profileDomain := by
  refine (inverse_differentiableOn_round hd C c).comp (by fun_prop) ?_
  intro w hw
  exact profile_target hd hc hu n hw

theorem profile_green {c u : ℂ} (hc : c∉multibrotSet d) (hu : ‖u‖=1)
    (n : ℕ) {w : ℂ} (hw : w∈profileDomain) :
    greenPotential d c (profile d χ c u n w)=profileHeight d c n*w.re := by
  have ht := profile_target hd hc hu n hw
  have h := C.phi_norm _ (C.chi_maps _ ht)
  have he := C.phi_chi _ ht
  change ‖φ (c,profile d χ c u n w)‖=Real.exp (greenPotential d c (profile d χ c u n w)) at h
  change φ (c,profile d χ c u n w)=Complex.exp ((profileHeight d c n:ℂ)*w)*u^(d^n) at he
  rw [he,norm_mul,norm_pow,hu,one_pow,mul_one,Complex.norm_exp,Complex.re_ofReal_mul,Real.exp_eq_exp] at h
  exact h.symm

theorem profile_step {c u : ℂ} (hc : c∉multibrotSet d) (hu : ‖u‖=1)
    (n : ℕ) {w : ℂ} (hw : w∈profileDomain) :
    criticalIter d c (profile d χ c u n w)=profile d χ c u (n+1) w := by
  have ht := profile_target hd hc hu n hw
  have hz := C.chi_maps _ ht
  have hz' : (c,criticalIter d c (profile d χ c u n w)) ∈ dynamicalDomain d := by
    change greenPotential d c 0 < greenPotential d c (criticalIter d c (profile d χ c u n w))
    rw [greenPotential_step d hd]
    exact hz.trans_le (le_mul_of_one_le_left (greenPotential_nonneg d hd c _) (by exact_mod_cast (show 1≤d by omega)))
  have he := C.conjugacy _ hz
  have hphi := C.phi_chi _ ht
  change φ (c,criticalIter d c (profile d χ c u n w))=φ (c,profile d χ c u n w)^d at he
  change φ (c,profile d χ c u n w)=Complex.exp ((profileHeight d c n:ℂ)*w)*u^(d^n) at hphi
  rw [hphi,mul_pow,← Complex.exp_nat_mul,← pow_mul,← pow_succ] at he
  have hs : (d:ℂ)*((profileHeight d c n:ℂ)*w)=(profileHeight d c (n+1):ℂ)*w := by
    unfold profileHeight
    push_cast
    rw [pow_succ']
    ring
  rw [hs] at he
  have hi := C.chi_phi _ hz'
  change χ (c,φ (c,criticalIter d c (profile d χ c u n w)))=criticalIter d c (profile d χ c u n w) at hi
  rw [he] at hi
  exact hi.symm

theorem profile_center {c u : ℂ} (hu : ‖u‖=1)
    (hc : c∈phaseParameters d φ u) (n : ℕ) :
    profile d χ c u n 1=(criticalIter d c)^[n] c := by
  induction n with
  | zero =>
    have he := phase_parameter_on_ray hd C hu hc
    simpa [profile,profileHeight,rayPt,Complex.ofReal_exp] using he.symm
  | succ n ih =>
    rw [← profile_step hd C hc.1 hu n one_mem_profileDomain,ih,Function.iterate_succ_apply']

omit hd C in
theorem profile_scale {c u : ℂ} (n k : ℕ)
    (he : u^(d^(n+k))=u^(d^n)) (w : ℂ) :
    profile d χ c u (n+k) w=profile d χ c u n ((d:ℂ)^k*w) := by
  unfold profile
  rw [he]
  have hH : (profileHeight d c (n+k):ℂ) = (profileHeight d c n:ℂ)*(d:ℂ)^k := by
    unfold profileHeight
    push_cast
    rw [show n+k+1=n+1+k by omega,pow_add]
    ring
  rw [hH,mul_assoc]


/-- Genuine holomorphic normal limits of rescaled parameter rays.
The common domains include the critical value at w=1, and every
forward iterate as well as the periodic scaling identity is retained
in the limit. -/
theorem exists_limit_profiles {c₀ u : ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    (hcl : c₀∈closure (phaseParameters d φ u)) :
    ∃ (𝒰 : Ultrafilter ℂ) (g : ℕ → ℂ → ℂ),
      (𝒰 : Filter ℂ) ≤ 𝓝[phaseParameters d φ u] c₀ ∧
      (∀ n, DifferentiableOn ℂ (g n) profileDomain) ∧
      (∀ n, TendstoLocallyUniformlyOn (fun c => profile d χ c u n) (g n) 𝒰 profileDomain) ∧
      (∀ n w, w∈profileDomain → g n w∈filledJuliaSet d c₀) ∧
      (∀ n, g n 1=(criticalIter d c₀)^[n] c₀) ∧
      (∀ n w, w∈profileDomain → g (n+1) w=criticalIter d c₀ (g n w)) ∧
      (∀ n k, u^(d^(n+k))=u^(d^n) → ∀ w∈profileDomain,
        g (n+k) w=g n ((d:ℂ)^k*w)) := by
  let A := phaseParameters d φ u
  let : (𝓝[A] c₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  obtain ⟨𝒰,h𝒰⟩ := Filter.exists_ultrafilter_le (𝓝[A] c₀)
  have hca : ∀ᶠ c : ℂ in (𝒰 : Filter ℂ), c∈A := (show ∀ᶠ c in 𝓝[A] c₀, c∈A from self_mem_nhdsWithin).filter_mono h𝒰
  have hpar : Tendsto (id:ℂ→ℂ) 𝒰 (𝓝 c₀) := h𝒰.trans nhdsWithin_le_nhds
  have hGc : Continuous (fun c : ℂ => greenPotential d c 0) := by
    have hp : Continuous (fun c : ℂ => (c,(0:ℂ))) := continuous_id.prodMk continuous_const
    have h := (continuous_greenPotential d hd).comp hp
    exact h
  have hGlim : Tendsto (fun c : ℂ => greenPotential d c 0) 𝒰 (𝓝 0) := by
    rw [← greenPotential_zero_of_mem hd hc₀]
    exact (hGc.tendsto c₀).comp hpar
  have hHeight (n : ℕ) : Tendsto (fun c => profileHeight d c n) (𝒰 : Filter ℂ) (𝓝 0) := by
    simpa [profileHeight] using hGlim.const_mul ((d:ℝ)^(n+1))
  have hNorm : ∀ᶠ c : ℂ in (𝒰 : Filter ℂ), ‖c‖≤‖c₀‖+1 := by
    have h := hpar.norm.eventually_lt_const (show ‖c₀‖<‖c₀‖+1 by linarith)
    exact h.mono fun c hc => hc.le
  have hGsmall : ∀ᶠ c : ℂ in (𝒰 : Filter ℂ), greenPotential d c 0≤1 :=
    (hGlim.eventually_lt_const (by norm_num : (0:ℝ)<1)).mono fun c hc => hc.le
  have hMontel : ∀ n : ℕ, ∃ f : ℂ→ℂ, DifferentiableOn ℂ f profileDomain ∧
      TendstoLocallyUniformlyOn (fun c => profile d χ c u n) f 𝒰 profileDomain := by
    intro n
    refine montel (𝒰:=𝒰) isOpen_profileDomain ?_
    intro x hx
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp isOpen_profileDomain x hx
    let B := (d:ℝ)^(n+1)*(‖x‖+r)
    let M := Real.exp (B+Real.log (1+(‖c₀‖+1)))
    refine ⟨r,hr,M,?_⟩
    filter_upwards [hca,hNorm,hGsmall] with c hc hnc hGc1
    refine ⟨(profile_differentiableOn hd C hc.1 hu n).mono hsub,fun w hw => ?_⟩
    have hwre : w.re≤‖x‖+r := by
      rw [mem_ball_iff_norm] at hw
      have h := norm_sub_norm_le w x
      linarith [Complex.re_le_norm w]
    have hpos : 0≤w.re := by
      have h := hsub hw
      change (1:ℝ)/2 < w.re at h
      linarith
    have hG : greenPotential d c (profile d χ c u n w) ≤ B := by
      rw [profile_green hd C hc.1 hu n (hsub hw),profileHeight]
      dsimp [B]
      have hGG : greenPotential d c 0*w.re≤‖x‖+r :=
        (mul_le_of_le_one_left hpos hGc1).trans hwre
      rw [mul_assoc]
      gcongr
    have hBall := greenSet_subset_closedBall hd c (I:=Iic B) (t:=B) (fun _ hy=>hy) hG
    have hnorm := mem_closedBall_zero_iff.mp hBall
    refine hnorm.trans ?_
    dsimp [M]
    apply Real.exp_le_exp.mpr
    apply add_le_add_right
    exact Real.log_le_log (by positivity) (by linarith)
  choose g hgd hgl using hMontel
  have hgpoint (n : ℕ) {w : ℂ} (hw : w∈profileDomain) :
      Tendsto (fun c => profile d χ c u n w) 𝒰 (𝓝 (g n w)) :=
    (hgl n).tendsto_at hw
  refine ⟨𝒰,g,h𝒰,hgd,hgl,?_,?_,?_,?_⟩
  · intro n w hw
    have hpair := hpar.prodMk_nhds (hgpoint n hw)
    have hlim := ((continuous_greenPotential d hd).tendsto (c₀,g n w)).comp hpair
    have hzero : Tendsto (fun c => profileHeight d c n*w.re) 𝒰 (𝓝 0) := by
      simpa using (hHeight n).mul_const w.re
    have he : (fun c => profileHeight d c n*w.re) =ᶠ[(𝒰 : Filter ℂ)]
        (fun c => greenPotential d c (profile d χ c u n w)) :=
      hca.mono fun c hc => (profile_green hd C hc.1 hu n hw).symm
    have hz := tendsto_nhds_unique hlim (hzero.congr' he)
    exact (mem_filledJuliaSet_iff_green hd).mpr hz
  · intro n
    have hcont : Continuous (fun c : ℂ => (criticalIter d c)^[n] c) := by
      induction n with
      | zero => exact continuous_id
      | succ n ih =>
        simp only [Function.iterate_succ_apply',criticalIter]
        exact (ih.pow d).add continuous_id
    have h := (hcont.tendsto c₀).comp hpar
    exact tendsto_nhds_unique (hgpoint n one_mem_profileDomain)
      (h.congr' (hca.mono fun c hc => (profile_center hd C hu hc n).symm))
  · intro n w hw
    have hpair := hpar.prodMk_nhds (hgpoint n hw)
    have hf : Continuous (fun p : ℂ × ℂ => criticalIter d p.1 p.2) := by unfold criticalIter; fun_prop
    have h := (hf.tendsto (c₀,g n w)).comp hpair
    exact tendsto_nhds_unique (hgpoint (n+1) hw)
      (h.congr' (hca.mono fun c hc => profile_step hd C hc.1 hu n hw))
  · intro n k he w hw
    exact tendsto_nhds_unique (hgpoint (n+k) hw)
      ((hgpoint n (powScale_mem_profileDomain hd hw)).congr
        (fun c => (profile_scale (d:=d) (χ:=χ) (c:=c) n k he w).symm))


/-- A Julia-boundary accumulation parameter satisfies the full
critical-value preperiodic relation directly from the rescaled
profiles, without assuming a stable repelling landing. -/
theorem critical_relation_of_Julia_boundary {c₀ u : ℂ} (hc₀ : c₀∈multibrotSet d)
    (hu : ‖u‖=1) (hcl : c₀∈closure (phaseParameters d φ u))
    (hJulia : c₀∈frontier (filledJuliaSet d c₀))
    {l q : ℕ} (he : u^(d^(l+q))=u^(d^l)) :
    (criticalIter d c₀)^[l+q] c₀=(criticalIter d c₀)^[l] c₀ := by
  obtain ⟨𝒰,g,h𝒰,hgd,hgl,hK,hcenter,hstep,hscale⟩ := exists_limit_profiles hd C hc₀ hu hcl
  have hconst : ∀ w∈profileDomain, g 0 w=g 0 1 := by
    rcases ((hgd 0).analyticOnNhd isOpen_profileDomain).is_constant_or_isOpen
        convex_profileDomain.isPreconnected with ⟨x,hx⟩ | hopen
    · exact fun w hw => (hx w hw).trans (hx 1 one_mem_profileDomain).symm
    · have hO := hopen profileDomain subset_rfl isOpen_profileDomain
      have hmem : c₀∈g 0 '' profileDomain := ⟨1,one_mem_profileDomain,by simpa using hcenter 0⟩
      have hinter : c₀∈interior (filledJuliaSet d c₀) := mem_interior.mpr
        ⟨g 0 '' profileDomain,by rintro _ ⟨w,hw,rfl⟩; exact hK 0 w hw,hO,hmem⟩
      exact (Set.disjoint_left.mp disjoint_interior_frontier hinter hJulia).elim
  have hconst' (n : ℕ) : ∀ w∈profileDomain, g n w=g n 1 := by
    induction n with
    | zero => exact hconst
    | succ n ih =>
      intro w hw
      rw [hstep n w hw,hstep n 1 one_mem_profileDomain,ih w hw]
  rw [← hcenter (l+q),← hcenter l,hscale l q he 1 one_mem_profileDomain]
  exact hconst' l _ (powScale_mem_profileDomain hd one_mem_profileDomain)


/-- The actual rounded phase coordinates of different iterates remain
uniformly separated on bounded profile sets as the parameter tends to
its boundary limit. -/
theorem different_phase_limit_disjoint {c₀ u : ℂ} (hc₀ : c₀∈multibrotSet d)
    (hu : ‖u‖=1) {𝒰 : Ultrafilter ℂ}
    (h𝒰 : (𝒰 : Filter ℂ)≤𝓝[phaseParameters d φ u] c₀)
    {g : ℕ → ℂ → ℂ}
    (hgd : ∀ n,DifferentiableOn ℂ (g n) profileDomain)
    (hgl : ∀ n,TendstoLocallyUniformlyOn (fun c => profile d χ c u n) (g n) 𝒰 profileDomain)
    {n m : ℕ} (hne : u^(d^n)≠u^(d^m))
    (hm : ¬ ∃ z,∀ w∈profileDomain,g m w=z) :
    Disjoint (g n '' profileDomain) (g m '' profileDomain) := by
  let A := phaseParameters d φ u
  have hca : ∀ᶠ c : ℂ in (𝒰 : Filter ℂ), c∈A :=
    (show ∀ᶠ c in 𝓝[A] c₀,c∈A from self_mem_nhdsWithin).filter_mono h𝒰
  have hpar : Tendsto (id:ℂ→ℂ) 𝒰 (𝓝 c₀) := h𝒰.trans nhdsWithin_le_nhds
  let T := fun (k : ℕ) (p : ℂ × ℂ) => Complex.exp ((profileHeight d p.1 k:ℂ)*p.2)*u^(d^k)
  have hcont (k : ℕ) : Continuous (T k) := by
    have hp : Continuous (fun c : ℂ => (c,(0:ℂ))) := continuous_id.prodMk continuous_const
    have ht := (continuous_greenPotential d hd).comp hp
    have hH : Continuous (fun c => profileHeight d c k) := continuous_const.mul ht
    dsimp [T]
    fun_prop
  have hcenter (k : ℕ) (w : ℂ) : T k (c₀,w)=u^(d^k) := by
    simp [T,profileHeight,greenPotential_zero_of_mem hd hc₀]
  let ε := ‖u^(d^n)-u^(d^m)‖/3
  have hε : 0<ε := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  have hsep : ∀ w, ∀ k : ℕ, ∀ᶠ c in 𝓝 c₀, ‖T k (c,w)-u^(d^k)‖<ε := by
    intro w k
    have hf : Continuous (fun c => T k (c,w)) :=
      (hcont k).comp (continuous_id.prodMk continuous_const)
    have ht := hf.tendsto c₀
    rw [hcenter k w] at ht
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp ht) ε hε
  rw [Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hlimit := (hgl n).tendsto_at hx
  have havoid : ∀ z∈profileDomain,∃ r>0,∀ᶠ c in (𝒰 : Filter ℂ),
    DifferentiableOn ℂ (profile d χ c u m) (ball z r) ∧
      ∀ w∈ball z r, profile d χ c u m w≠profile d χ c u n x := by
    intro z hz
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp isOpen_profileDomain z hz
    have hB : ∀ᶠ c in 𝓝 c₀,∀ w∈closedBall z r,‖T m (c,w)-u^(d^m)‖<ε := by
      apply isCompact_closedBall z r |>.eventually_forall_of_forall_eventually
      intro w _
      have ht : ContinuousAt (fun p : ℂ × ℂ => ‖T m p-u^(d^m)‖) (c₀,w) :=
        ((hcont m).sub continuous_const).norm.continuousAt
      have hh : ‖T m (c₀,w)-u^(d^m)‖<ε := by rw [hcenter,sub_self,norm_zero]; exact hε
      exact ht.eventually (Iio_mem_nhds hh)
    refine ⟨r,hr,?_⟩
    filter_upwards [hca,(hsep x n).filter_mono (h𝒰.trans nhdsWithin_le_nhds),
      hB.filter_mono (h𝒰.trans nhdsWithin_le_nhds)] with c hc hTx hTw
    refine ⟨(profile_differentiableOn hd C hc.1 hu m).mono hsub,fun w hw hEq => ?_⟩
    have he1 := C.phi_chi _ (profile_target hd hc.1 hu m (hsub hw))
    have he2 := C.phi_chi _ (profile_target hd hc.1 hu n hx)
    change φ (c,profile d χ c u m w)=T m (c,w) at he1
    change φ (c,profile d χ c u n x)=T n (c,x) at he2
    rw [hEq] at he1
    have hEq' : T m (c,w)=T n (c,x) := he1.symm.trans he2
    have hw' := hTw w (ball_subset_closedBall hw)
    have h : ‖u^(d^n)-u^(d^m)‖ ≤ ‖T n (c,x)-u^(d^n)‖+‖T m (c,w)-u^(d^m)‖ := by
      calc
        ‖u^(d^n)-u^(d^m)‖ ≤ ‖u^(d^n)-T m (c,w)‖+‖T m (c,w)-u^(d^m)‖ := by
          simpa only [sub_add_sub_cancel] using norm_add_le (u^(d^n)-T m (c,w)) (T m (c,w)-u^(d^m))
        _ = _ := by rw [hEq',norm_sub_rev]
    dsimp [ε] at hTx hw' hε
    linarith
  rcases hurwitz_ne isOpen_profileDomain convex_profileDomain.isPreconnected (hgl m) (hgd m)
    hlimit havoid with h | h
  · exact h y hy he
  · exact hm ⟨_,h⟩


/-- Nonconstant normal profile limits are genuinely univalent. For each
pair of distinct profile arguments, their rounded exponential inputs
are eventually within one logarithm strip; moving-value Hurwitz then
precludes a coincident limit unless the profile is constant. -/
theorem nonconstant_limit_injOn {c₀ u : ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    {𝒰 : Ultrafilter ℂ} (h𝒰 : (𝒰 : Filter ℂ)≤𝓝[phaseParameters d φ u] c₀)
    {n : ℕ} {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g profileDomain)
    (hgl : TendstoLocallyUniformlyOn (fun c => profile d χ c u n) g 𝒰 profileDomain)
    (hnc : ¬ ∃ z,∀ w∈profileDomain,g w=z) :
    InjOn g profileDomain := by
  let A := phaseParameters d φ u
  have hca : ∀ᶠ c : ℂ in (𝒰 : Filter ℂ), c∈A :=
    (show ∀ᶠ c in 𝓝[A] c₀,c∈A from self_mem_nhdsWithin).filter_mono h𝒰
  have hpar : Tendsto (id:ℂ→ℂ) 𝒰 (𝓝 c₀) := h𝒰.trans nhdsWithin_le_nhds
  have hGc : Continuous (fun c : ℂ => greenPotential d c 0) := by
    have hp : Continuous (fun c : ℂ => (c,(0:ℂ))) := continuous_id.prodMk continuous_const
    have h := (continuous_greenPotential d hd).comp hp
    exact h
  have hGlim : Tendsto (fun c : ℂ => greenPotential d c 0) 𝒰 (𝓝 0) := by
    rw [← greenPotential_zero_of_mem hd hc₀]
    exact (hGc.tendsto c₀).comp hpar
  have hHeight : Tendsto (fun c => profileHeight d c n) (𝒰 : Filter ℂ) (𝓝 0) := by
    simpa [profileHeight] using hGlim.const_mul ((d:ℝ)^(n+1))
  intro x hx y hy hEq
  by_contra hne
  obtain ⟨r₀,hr₀,hsub₀⟩ := Metric.isOpen_iff.mp isOpen_profileDomain y hy
  let r := min r₀ (dist x y/2)
  have hr : 0<r := lt_min hr₀ (half_pos (dist_pos.mpr hne))
  have hsub := (ball_subset_ball (min_le_left r₀ (dist x y/2))).trans hsub₀
  let B := ‖x‖+‖y‖+r+1
  have hB : 0<B := by dsimp [B]; positivity
  have hBound : ∀ᶠ c in (𝒰 : Filter ℂ), ∀ w∈ball y r, profile d χ c u n w≠profile d χ c u n x := by
    filter_upwards [hca,hHeight.eventually_lt_const (show 0<Real.pi/B by positivity)] with c hc hsmall
    have hG := greenPotential_pos_of_not_mem hd hc.1
    have hH : 0<profileHeight d c n := by unfold profileHeight; positivity
    have hu0 : u^(d^n)≠0 := by
      apply pow_ne_zero
      exact norm_pos_iff.mp (by rw [hu]; exact one_pos)
    intro w hw he
    have hwb : ‖w‖≤B := by
      have hw' := mem_ball_iff_norm.1 hw
      have h := norm_sub_norm_le w y
      dsimp [B]
      linarith [norm_nonneg x]
    have hxb : ‖x‖≤B := by dsimp [B]; linarith [norm_nonneg y]
    have hIm (v : ℂ) (hv : ‖v‖≤B) :
        -Real.pi < ((profileHeight d c n:ℂ)*v).im ∧ ((profileHeight d c n:ℂ)*v).im≤Real.pi := by
      have hv' : |v.im|≤B := (Complex.abs_im_le_norm v).trans hv
      have hprod : profileHeight d c n*|v.im|<Real.pi :=
        (mul_le_mul_of_nonneg_left hv' hH.le).trans_lt ((lt_div_iff₀ hB).mp hsmall)
      rw [Complex.im_ofReal_mul]
      have h : |profileHeight d c n*v.im|<Real.pi := by
        rw [abs_mul,abs_of_nonneg hH.le]; exact hprod
      obtain ⟨h₁,h₂⟩ := abs_lt.mp h
      constructor
      · exact h₁
      · exact h₂.le
    have ht₁ := C.phi_chi _ (profile_target hd hc.1 hu n (hsub hw))
    have ht₂ := C.phi_chi _ (profile_target hd hc.1 hu n hx)
    change φ (c,profile d χ c u n w)=Complex.exp ((profileHeight d c n:ℂ)*w)*u^(d^n) at ht₁
    change φ (c,profile d χ c u n x)=Complex.exp ((profileHeight d c n:ℂ)*x)*u^(d^n) at ht₂
    rw [he] at ht₁
    have hexp := mul_right_cancel₀ hu0 (ht₁.symm.trans ht₂)
    have heq := Complex.exp_inj_of_neg_pi_lt_of_le_pi (hIm w hwb).1 (hIm w hwb).2
      (hIm x hxb).1 (hIm x hxb).2 hexp
    have hH0 : (profileHeight d c n:ℂ)≠0 := by exact_mod_cast hH.ne'
    have hwx := mul_left_cancel₀ hH0 heq
    subst w
    have h := (mem_ball.1 hw).trans_le (min_le_right r₀ (dist x y/2))
    linarith [dist_nonneg (x:=x) (y:=y)]
  have hlimit := hgl.tendsto_at hx
  have hf₀ : ∀ z∈ball y r,∃ a>0,∀ᶠ c in (𝒰 : Filter ℂ),
      DifferentiableOn ℂ (profile d χ c u n) (ball z a) ∧
        ∀ w∈ball z a,profile d χ c u n w≠profile d χ c u n x := by
    intro z hz
    obtain ⟨a,ha,hs⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
    refine ⟨a,ha,?_⟩
    filter_upwards [hBound,hca] with c hc hcp
    exact ⟨(profile_differentiableOn hd C hcp.1 hu n).mono (hs.trans hsub),
      fun w hw => hc w (hs hw)⟩
  rcases hurwitz_ne isOpen_ball (convex_ball y r).isPreconnected (hgl.mono hsub)
      (hgd.mono hsub) hlimit hf₀ with h | h
  · exact h y (mem_ball_self hr) hEq.symm
  · have hevent : g =ᶠ[𝓝 y] (fun _ => g x) :=
      (show ∀ᶠ z in 𝓝 y,z∈ball y r from ball_mem_nhds y hr).mono h
    have hall := (hgd.analyticOnNhd isOpen_profileDomain).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const convex_profileDomain.isPreconnected hy hevent
    exact hnc ⟨_,hall⟩


/-- At every genuine parabolic parameter phase cluster with an eventually
periodic angle, all rescaled limits are conformal, not constant, and lie
in the actual Fatou interior. Distinct forward phases have disjoint open
images. The nonconstant assertion is unconditional here: finite critical
orbit is excluded purely by algebraic integrality. -/
theorem parabolic_cluster_univalent_profiles {c₀ u z : ℂ} (hc₀ : c₀∈multibrotSet d) (hu : ‖u‖=1)
    (hcl : c₀∈closure (phaseParameters d φ u))
    {N : ℕ} (hN : 0<N) (hfix : orbitPoint d c₀ z N=z)
    (hpara : cycleMultiplier d c₀ z N=1)
    {l q : ℕ} (hq : 0<q) (hper : u^(d^(l+q))=u^(d^l)) :
    ∃ g : ℕ → ℂ → ℂ,
      (∀ n,DifferentiableOn ℂ (g n) profileDomain ∧ InjOn (g n) profileDomain) ∧
      (∀ n, MapsTo (g n) profileDomain (interior (filledJuliaSet d c₀))) ∧
      (∀ n, g n 1=(criticalIter d c₀)^[n] c₀) ∧
      (∀ n w, w∈profileDomain → g (n+1) w=criticalIter d c₀ (g n w)) ∧
      (∀ n k, u^(d^(n+k))=u^(d^n) → ∀ w∈profileDomain,
        g (n+k) w=g n ((d:ℂ)^k*w)) ∧
      (∀ n m, u^(d^n)≠u^(d^m) → Disjoint (g n '' profileDomain) (g m '' profileDomain)) := by
  obtain ⟨𝒰,g,h𝒰,hgd,hgl,hK,hcenter,hstep,hscale⟩ := exists_limit_profiles hd C hc₀ hu hcl
  have hno (n : ℕ) : ¬ ∃ w,∀ a∈profileDomain,g n a=w := by
    rintro ⟨w,hw⟩
    have hc (k : ℕ) : ∀ a∈profileDomain,g (n+k) a=g (n+k) 1 := by
      induction k with
      | zero =>
        intro a ha
        simp only [add_zero]
        exact (hw a ha).trans (hw 1 one_mem_profileDomain).symm
      | succ k ih =>
        intro a ha
        rw [Nat.add_succ,hstep (n+k) a ha,hstep (n+k) 1 one_mem_profileDomain,
          ih a ha]
    have hper' : u^(d^(n+l+q))=u^(d^(n+l)) := by
      have hn₁ : n+l+q=(l+q)+n := by omega
      have hn₂ : n+l=l+n := by omega
      rw [hn₁,hn₂,pow_add,pow_mul,hper,← pow_mul,← pow_add]
    have hs := hscale (n+l) q hper' 1 one_mem_profileDomain
    rw [hc l _ (powScale_mem_profileDomain hd one_mem_profileDomain),hcenter,hcenter] at hs
    exact (PostcriticalIntegral.parabolic_critical_orbit_no_repetition hd hN hfix hpara
      (show n+l<n+l+q by omega)) hs.symm
  have hinj : ∀ n,InjOn (g n) profileDomain := fun n =>
    nonconstant_limit_injOn hd C hc₀ hu h𝒰 (hgd n) (hgl n) (hno n)
  refine ⟨g,fun n => ⟨hgd n,hinj n⟩,?_,hcenter,hstep,hscale,?_⟩
  · intro n w hw
    have ho := ((hgd n).analyticOnNhd isOpen_profileDomain).is_constant_or_isOpen
      convex_profileDomain.isPreconnected
    rcases ho with h | h
    · exact (hno n h).elim
    · exact mem_interior.mpr ⟨g n '' profileDomain,by rintro _ ⟨a,ha,rfl⟩; exact hK n a ha,
        h profileDomain subset_rfl isOpen_profileDomain,⟨w,hw,rfl⟩⟩
  · exact fun n m hne => different_phase_limit_disjoint hd C hc₀ hu h𝒰 hgd hgl hne (hno m)

omit hd C in
/-- The last nonperiodic forward phase before a periodic phase cannot share
a region of injectivity with its later phase profile. This isolates the
critical-sheet obstruction in the parabolic case: disjoint phase images
and exact iterate scaling force a genuinely noninjective step if both
are carried by the same region. -/
theorem different_phase_no_shared_injective_region {c u : ℂ} {g : ℕ → ℂ → ℂ}
    (hd' : 2≤d)
    (hstep : ∀ n w, w∈profileDomain → g (n+1) w=criticalIter d c (g n w))
    (hscale : ∀ n k, u^(d^(n+k))=u^(d^n) → ∀ w∈profileDomain,
        g (n+k) w=g n ((d:ℂ)^k*w))
    (hdisj : ∀ n m, u^(d^n)≠u^(d^m) → Disjoint (g n '' profileDomain) (g m '' profileDomain))
    {n q : ℕ} (hne : u^(d^n)≠u^(d^(n+q)))
    (hnext : u^(d^((n+1)+q))=u^(d^(n+1)))
    {S : Set ℂ} (hS : g n '' profileDomain⊆S) (hS' : g (n+q) '' profileDomain⊆S) :
    ¬ InjOn (criticalIter d c) S := by
  intro hinj
  have hdom : ((d:ℂ)^q*1)∈profileDomain :=
    powScale_mem_profileDomain hd' one_mem_profileDomain
  have he := hscale (n+1) q hnext 1 one_mem_profileDomain
  rw [show n+1+q=n+q+1 by omega,hstep (n+q) 1 one_mem_profileDomain,
    hstep n _ hdom] at he
  have hm : g (n+q) 1 ∈ g (n+q) '' profileDomain := ⟨1,one_mem_profileDomain,rfl⟩
  have hn : g n ((d:ℂ)^q*1) ∈ g n '' profileDomain := ⟨_,hdom,rfl⟩
  have heq := hinj (hS' hm) (hS hn) he
  exact Set.disjoint_left.mp (hdisj n (n+q) hne) hn (heq ▸ hm)

end Actual
end GeneralMultibrot.ParameterRayClassification
