/-
Private GeneralMultibrot research development.
Uniformization of an arbitrary plane domain omitting two points,
via bounded disk-cover exhaustion, omitted-pair normal families,
and true holomorphic disk lifting. Avoids the modular-j dependency.
The Schottky half-disk inequality is an explicit intermediate input
to be discharged by ElementarySchottky.schottky_disk_bound.
-/
module
public import GeneralMultibrot.CanonicalBoundedDomainCover
public import GeneralMultibrot.RayNormalFamily
public import GeneralMultibrot.ElementarySchottky

@[expose] public section
noncomputable section
namespace GeneralMultibrot.UnboundedPlaneCover
open Set Filter Function Topology Metric Complex Bornology
open scoped Real
open GeneralMultibrot.BoundedUniversalCoverCore GeneralMultibrot.PointedBoundedDiskCover
open GeneralMultibrot.RayNormalFamily
set_option maxHeartbeats 2000000

/-- The elementary disk omission estimate actually needed to
upgrade bounded-domain covers to arbitrary plane domains. -/
def OmissionHalfBound : Prop :=
  ∀ K : ℝ,∃ B : ℝ,∀ f : ℂ→ℂ,DifferentiableOn ℂ f (ball 0 1)→
    (∀ z∈ball (0:ℂ) 1,f z≠0 ∧ f z≠1)→‖f 0‖≤K→
    ∀ z : ℂ,‖z‖≤1/2→‖f z‖≤B

def radius (n : ℕ) : ℝ := 1-(1/2:ℝ)^n

theorem radius_nonneg (n : ℕ) : 0≤radius n := by
  unfold radius
  have hh : (1/2:ℝ)^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

theorem radius_lt_one (n : ℕ) : radius n<1 := by
  unfold radius
  have hh : 0<(1/2:ℝ)^n := pow_pos (by norm_num) _
  linarith

theorem radius_succ (n : ℕ) : radius (n+1)=(1+radius n)/2 := by
  unfold radius
  rw [pow_succ]
  ring

/-- Iterating Schottky on overlapping true affine disks gives a
uniform bound for every compact subdisk, not just radius 1/2. -/
theorem omission_compact_radius_bound (hS : OmissionHalfBound) (K : ℝ) {r : ℝ} (hr : r<1) :
    ∃ B : ℝ,∀ f : ℂ→ℂ,DifferentiableOn ℂ f (ball 0 1)→
      (∀ z∈ball (0:ℂ) 1,f z≠0 ∧ f z≠1)→‖f 0‖≤K→
      ∀ z : ℂ,‖z‖≤r→‖f z‖≤B := by
  have hInd : ∀ n : ℕ,∃ B : ℝ,∀ f : ℂ→ℂ,DifferentiableOn ℂ f (ball 0 1)→
      (∀ z∈ball (0:ℂ) 1,f z≠0 ∧ f z≠1)→‖f 0‖≤K→
      ∀ z : ℂ,‖z‖≤radius n→‖f z‖≤B := by
    intro n
    induction n with
    | zero =>
      refine ⟨K,?_⟩
      intro f hf hm h0 z hz
      have hz' : z=0 := norm_eq_zero.1 (le_antisymm (by simpa [radius] using hz) (norm_nonneg _))
      simpa [hz'] using h0
    | succ n ih =>
      obtain ⟨B,hB⟩ := ih
      obtain ⟨B',hB'⟩ := hS B
      refine ⟨B',?_⟩
      intro f hf hm h0 z hz
      let r₀ := radius n
      let r₁ := radius (n+1)
      have hr0 : 0≤r₀ := radius_nonneg n
      have hr01 : r₀ < 1 := radius_lt_one n
      have hr1 : 0 < r₁ := by change 0 < radius (n+1);rw [radius_succ];change 0<(1+r₀)/2;positivity
      have he : r₁=(1+r₀)/2 := radius_succ n
      have hr01' : r₀≤r₁ := by rw [he];linarith
      let a : ℂ := (r₀/r₁:ℝ)*z
      have hA : ‖a‖≤r₀ := by
        unfold a
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hr0 hr1.le)]
        calc
          _≤r₀/r₁*r₁ := by gcongr
          _=_ := by field_simp
      let g := fun u : ℂ=>a+((1-r₀:ℝ):ℂ)*u
      have hg : MapsTo g (ball (0:ℂ) 1) (ball 0 1) := by
        intro u hu
        apply mem_ball_zero_iff.2
        have hu' := mem_ball_zero_iff.1 hu
        unfold g
        refine (norm_add_le _ _).trans_lt ?_
        rw [show ‖((1-r₀:ℝ):ℂ)*u‖=(1-r₀)*‖u‖ by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.2 hr01)]]
        nlinarith
      have hfg : DifferentiableOn ℂ (f∘g) (ball 0 1) := hf.comp (by unfold g;fun_prop) hg
      have hfm : ∀ u∈ball (0:ℂ) 1,(f∘g) u≠0 ∧ (f∘g) u≠1 := fun u hu=>hm _ (hg hu)
      have hga : g 0=a := by simp [g]
      have hfg0 : ‖(f∘g) 0‖≤B := by rw [comp_apply,hga];exact hB f hf hm h0 a hA
      let v := (z-a)/((1-r₀:ℝ):ℂ)
      have hrPos : 0<1-r₀ := sub_pos.2 hr01
      have hv : ‖v‖≤1/2 := by
        unfold v
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hrPos,div_le_iff₀ hrPos]
        have hdiff : z-a=((1-r₀/r₁:ℝ):ℂ)*z := by unfold a;push_cast;ring
        rw [hdiff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 ((div_le_one hr1).2 hr01'))]
        calc
          _≤(1-r₀/r₁)*r₁ := mul_le_mul_of_nonneg_left hz (sub_nonneg.2 ((div_le_one hr1).2 hr01'))
          _=(1-r₀)/2 := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hr1.ne',he];ring
          _=_ := by ring
      have hgv : g v=z := by
        unfold g v
        have hne : ((1-r₀:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.2 hrPos.ne'
        field_simp
        ring
      have hh := hB' (f∘g) hfg hfm hfg0 v hv
      rw [comp_apply,hgv] at hh
      exact hh
  have ht : Tendsto radius atTop (𝓝 (1:ℝ)) := by
    unfold radius
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).const_sub 1
  obtain ⟨n,hn⟩ := (ht.eventually (eventually_gt_nhds hr)).exists
  obtain ⟨B,hB⟩ := hInd n
  exact ⟨B,fun f hf hm h0 z hz=>hB f hf hm h0 z (hz.trans hn.le)⟩

/-- Every actual open bounded domain containing a prescribed point
has a disk cover. Unlike the onto result, this does not require
connectedness of the full domain: the chosen component is
handled by the lifting property itself. -/
theorem bounded_diskcover_any {Y : Set ℂ} (hY : IsOpen Y) (hYb : IsBounded Y)
    {a : ℂ} (ha : a∈Y) :
    ∃ p : ℂ→ℂ,DCov (ball (0:ℂ) 1) p Y ∧ p 0=a := by
  obtain ⟨R,hR⟩ := hYb.exists_norm_le
  let B : ℝ := |R|+1
  have hB : 0<B := by positivity
  have hBc : (B:ℂ)≠0 := Complex.ofReal_ne_zero.2 hB.ne'
  let f : ℂ ≃ₜ ℂ := Homeomorph.mulRight₀ ((B:ℂ)⁻¹) (inv_ne_zero hBc)
  let V := f '' Y
  have f_eq (z : ℂ) : f z=z/(B:ℂ) := rfl
  have f_inv (z : ℂ) : f.symm z=z*B := by
    apply f.injective
    rw [f.apply_symm_apply,f_eq,mul_div_cancel_right₀ _ hBc]
  have hV : IsOpen V := f.isOpenMap _ hY
  have hVb : V⊆ball (0:ℂ) 1 := by
    rintro _ ⟨z,hz,rfl⟩
    rw [f_eq,mem_ball_zero_iff,norm_div,norm_real,Real.norm_of_nonneg hB.le,div_lt_one hB]
    unfold B
    linarith [hR z hz,le_abs_self R]
  obtain ⟨q,hq,C⟩ := exists_dcov_bounded hV hVb (mem_image_of_mem f ha)
  have m1 : MapsTo (fun z : ℂ=>z*B) V Y := by
    rintro _ ⟨z,hz,rfl⟩
    change (f z)*B∈Y
    rw [←f_inv,f.symm_apply_apply]
    exact hz
  have m2 : MapsTo (fun z : ℂ=>z/B) Y V := fun z hz=>⟨z,hz,f_eq z⟩
  have D : DCov V (fun z : ℂ=>z*B) Y := DCov.of_inv hV
    (by fun_prop) (by fun_prop) m1 m2 (fun z _=>by exact mul_div_cancel_right₀ _ hBc)
      (fun z _=>div_mul_cancel₀ _ hBc)
  let p := (fun z : ℂ=>z*B)∘q
  refine ⟨p,D.comp hV isOpen_ball C,?_⟩
  change q 0*B=a
  rw [hq,f_eq,div_mul_cancel₀ _ hBc]

/-- Any genuine disk cover based at a has derivative at zero at
least the radius of a true disk about a in its target. -/
theorem dcov_deriv_lower {Y : Set ℂ} {P : ℂ→ℂ} (hP : DCov (ball (0:ℂ) 1) P Y)
    {a : ℂ} (ha : P 0=a) {δ : ℝ} (hδ : 0<δ) (hDisk : ball a δ⊆Y) :
    δ≤‖deriv P 0‖ := by
  have h01 : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self one_pos
  let f : ℂ→ℂ := fun z=>a+(δ:ℂ)*z
  have hf : MapsTo f (ball 0 1) Y := by
    intro z hz
    apply hDisk
    unfold f
    rw [mem_ball_iff_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hz)
  obtain ⟨F,hF,hFM,hFE,hF0⟩ := hP.lift f (by unfold f;fun_prop) hf 0 h01 0 h01 (by simp [ha,f])
  have hP' : HasDerivAt P (deriv P 0) (F 0) := by
    rw [hF0]
    exact (hP.diff.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hDF := hP'.comp 0 (hF.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hEq : P∘F=ᶠ[𝓝 (0:ℂ)] f := by filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz using hFE z hz
  have hDer := (hDF.congr_of_eventuallyEq hEq.symm).unique
    ((hasDerivAt_id 0).const_mul (δ:ℂ) |>.const_add a)
  simp only [mul_one] at hDer
  have hnorm := congrArg norm hDer
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hδ] at hnorm
  have hF' : ‖deriv F 0‖≤1 := Complex.norm_deriv_le_one_of_mapsTo_ball hF
    (by rw [hF0];exact hFM.mono_right ball_subset_closedBall) one_pos
  rw [←hnorm]
  exact mul_le_of_le_one_right (norm_nonneg _) hF'

/-- Holomorphic disk cover of a domain omitting two distinct
points, conditional only on the elementary half-disk omission
inequality. The proof exhausts true bounded domains. -/
theorem plane_dcov_from_schottky (hS : OmissionHalfBound) {Y : Set ℂ}
    (hY : IsOpen Y) {u v a : ℂ} (hu : u∉Y) (hv : v∉Y) (huv : u≠v)
    (ha : a∈Y) : ∃ P : ℂ→ℂ,DCov (ball (0:ℂ) 1) P Y ∧ P 0=a := by
  classical
  let YN := fun n : ℕ=>Y∩ball a ((n:ℝ)+1)
  have hYN : ∀ n,IsOpen (YN n) := fun n=>hY.inter isOpen_ball
  have hYNb : ∀ n,IsBounded (YN n) := fun n=>isBounded_ball.subset inter_subset_right
  have hYNa : ∀ n,a∈YN n := fun n=>⟨ha,mem_ball_self (by positivity)⟩
  choose P hP hP0 using fun n=>bounded_diskcover_any (hYN n) (hYNb n) (hYNa n)
  -- fixed nonzero derivative anchor, supplied by an actual small physical disk
  obtain ⟨δ',hδ',hsub⟩ := Metric.isOpen_iff.1 hY a ha
  let δ := min δ' (1/2)
  have hδ : 0<δ := lt_min hδ' (by norm_num)
  have hDisk : ∀ n,ball a δ⊆YN n := by
    intro n z hz
    exact ⟨hsub (ball_subset_ball (min_le_left _ _) hz),
      ball_subset_ball ((min_le_right _ _).trans (by linarith [Nat.cast_nonneg (α:=ℝ) n])) hz⟩
  have hDer : ∀ n,δ≤‖deriv (P n) 0‖ := fun n=>dcov_deriv_lower (hP n) (hP0 n) hδ (hDisk n)
  let Q := fun n x=>(P n x-u)/(v-u)
  have hD : v-u≠0 := sub_ne_zero.2 huv.symm
  have hQ : ∀ n,DifferentiableOn ℂ (Q n) (ball 0 1) := fun n=>((hP n).diff.sub_const u).div_const _
  have hQ0 : ∀ n,‖Q n 0‖≤‖(a-u)/(v-u)‖ := by
    intro n
    unfold Q
    rw [hP0 n]
  have hQomit : ∀ n x,x∈ball (0:ℂ) 1→Q n x≠0 ∧ Q n x≠1 := by
    intro n x hx
    have hh := ((hP n).maps hx).1
    constructor
    · intro h
      have he : P n x=u := sub_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hD)
      exact hu (he ▸ hh)
    · intro h
      have he := (div_eq_iff hD).1 h
      have hval : P n x=v := by linear_combination he
      exact hv (hval ▸ hh)
  have hPB : ∀ r<1,∃ B : ℝ,∀ n x,‖x‖≤r→‖P n x‖≤B := by
    intro r hr
    obtain ⟨B,hB⟩ := omission_compact_radius_bound hS ‖(a-u)/(v-u)‖ hr
    refine ⟨B*‖v-u‖+‖u‖,?_⟩
    intro n x hx
    have hQb := hB (Q n) (hQ n) (hQomit n) (hQ0 n) x hx
    have he : P n x=Q n x*(v-u)+u := by unfold Q;field_simp;ring
    rw [he]
    exact (norm_add_le _ _).trans (by rw [norm_mul];gcongr)
  have hLB : TauCeti.IsLocallyBoundedOn P (ball (0:ℂ) 1) := by
    apply TauCeti.isLocallyBoundedOn_def.2
    intro K hKD hK
    by_cases hne : K.Nonempty
    · obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      have hx1 := mem_ball_zero_iff.1 (hKD hx)
      obtain ⟨B,hB⟩ := hPB ‖x‖ hx1
      exact ⟨B,fun n y hy=>hB n y (hmax hy)⟩
    · exact ⟨0,fun _ y hy=>(hne ⟨y,hy⟩).elim⟩
  have hPd : ∀ n,DifferentiableOn ℂ (P n) (ball 0 1) := fun n=>(hP n).diff
  obtain ⟨φ,p,hφ,hp,hlim⟩ := TauCeti.montel isOpen_ball hPd hLB
  have hφ' := hφ.tendsto_atTop
  have h01 : (0:ℂ)∈ball (0:ℂ) 1 := mem_ball_self one_pos
  have hp0 : p 0=a := tendsto_nhds_unique (hlim.tendsto_at h01) (by simp only [hP0];exact tendsto_const_nhds)
  have hlimd := hlim.deriv (Eventually.of_forall fun n=>hPd (φ n)) isOpen_ball
  have hpder : deriv p 0≠0 := norm_pos_iff.1 (hδ.trans_le
    (ge_of_tendsto' (hlimd.tendsto_at h01).norm (fun n=>hDer (φ n))))
  have hnc : ∀ b : ℂ,¬ ∀ z∈ball (0:ℂ) 1,p z=b := by
    intro b hb
    have he : p=ᶠ[𝓝 (0:ℂ)] fun _=>b := by filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz using hb z hz
    apply hpder
    rw [he.deriv_eq,deriv_const]
  have hpY : MapsTo p (ball (0:ℂ) 1) Y := by
    intro x hx
    by_contra h
    have hh := TauCeti.hurwitz_forall_ne isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected
      (Eventually.of_forall fun n=>hPd (φ n)) hlim (v:=p x)
      (Eventually.of_forall (fun n y hy (he : P (φ n) y=p x)=>h (he ▸ ((hP (φ n)).maps hy).1))).frequently
      (hnc _) x hx
    exact hh rfl
  have hpd : ∀ x∈ball (0:ℂ) 1,deriv p x≠0 := by
    intro x hx
    exact TauCeti.hurwitz_forall_ne isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected
      (Eventually.of_forall fun n=>(hPd (φ n)).deriv isOpen_ball) hlimd (v:=0)
      (Eventually.of_forall fun n x hx=>(hP (φ n)).der _ hx).frequently
      (fun he=>hpder (he 0 h01)) x hx
  refine ⟨p,⟨hp,hpY,hpd,?_⟩,hp0⟩
  intro f hf hfm α hα β hβ hMatch
  -- truncate by radii tending to one, with the lift mark retained
  let r := fun k : ℕ=>1-(1-‖α‖)/((k:ℝ)+2)
  have hα1 := mem_ball_zero_iff.1 hα
  have hr : ∀ k,0 < r k ∧ ‖α‖<r k ∧ r k<1 := by
    intro k
    have hgap : 0<1-‖α‖ := by linarith
    have hden : 2≤(k:ℝ)+2 := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hsmall : (1-‖α‖)/((k:ℝ)+2)<1-‖α‖ := (div_lt_self hgap (by linarith))
    have hpositive : 0<(1-‖α‖)/((k:ℝ)+2) := by positivity
    unfold r
    exact ⟨by linarith [norm_nonneg α],by linarith,by linarith⟩
  have hrLim : Tendsto r atTop (𝓝 1) := by
    have ht : Tendsto (fun k : ℕ=>(k:ℝ)+2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hquot : Tendsto (fun k : ℕ=>(1-‖α‖)/((k:ℝ)+2)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
    simpa [r] using hquot.const_sub 1
  let fR := fun k x=>f ((r k:ℂ)*x)
  have hfR : ∀ k,DifferentiableOn ℂ (fR k) (ball 0 1) := fun k=>hf.comp (by fun_prop) (by
    intro x hx
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr k).1]
    exact (mul_lt_of_lt_one_right (hr k).1 (mem_ball_zero_iff.1 hx)).trans (hr k).2.2)
  have hYR : ∀ k,∀ᶠ n in atTop,MapsTo (fR k) (ball 0 1) (YN (φ n)) := by
    intro k
    let K := closedBall (0:ℂ) (r k)
    have hKC : IsCompact K := isCompact_closedBall _ _
    have hKsub : K⊆ball (0:ℂ) 1 := closedBall_subset_ball (hr k).2.2
    have hhK := hKC.image_of_continuousOn (hf.continuousOn.mono hKsub)
    obtain ⟨B,hB⟩ := hhK.isBounded.exists_norm_le
    have hGrow : Tendsto (fun n=>((φ n:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hφ'
    filter_upwards [hGrow.eventually_ge_atTop (B+‖a‖+1)] with n hn x hx
    have hxK : (r k:ℂ)*x∈K := by
      apply mem_closedBall_zero_iff.2
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr k).1]
      exact mul_le_of_le_one_right (hr k).1.le (mem_ball_zero_iff.1 hx).le
    have hbnd := hB (f ((r k:ℂ)*x)) ⟨_,hxK,rfl⟩
    refine ⟨hfm (hKsub hxK),?_⟩
    apply mem_ball_iff_norm.2
    exact (norm_sub_le _ _).trans_lt (by linarith)
  -- find lifts of the fixed marked value f(α), converging to β
  have hβseq : ∀ k : ℕ,∀ᶠ n in atTop,∃ β'∈ball β (1/((k:ℝ)+1)),
      β'∈ball (0:ℂ) 1 ∧ P (φ n) β'=f α := by
    intro k
    filter_upwards [TauCeti.hurwitz_eventually_exists_eq isOpen_ball (convex_ball (0:ℂ) 1).isPreconnected
      (Eventually.of_forall fun n=>hPd (φ n)) hlim hβ hMatch (hnc _) (by positivity : 0<1/((k:ℝ)+1))]
      with n hn
    obtain ⟨β',hβ',hval⟩ := hn
    exact ⟨β',hβ'.2,hβ'.1,hval⟩
  have hBoth : ∀ k : ℕ,∀ᶠ n in atTop,
      ∃ β'∈ball β (1/((k:ℝ)+1)),β'∈ball (0:ℂ) 1 ∧ P (φ n) β'=f α ∧
        MapsTo (fR k) (ball 0 1) (YN (φ n)) := by
    intro k
    filter_upwards [hβseq k,hYR k] with n hn hY'
    obtain ⟨β',hβ',hβD,hval⟩ := hn
    exact ⟨β',hβ',hβD,hval,hY'⟩
  obtain ⟨ψ,hψ,hChoose⟩ := extraction_forall_of_eventually hBoth
  choose βk hβk hβkD hβkP hfRM using hChoose
  have hβLim : Tendsto βk atTop (𝓝 β) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _=>dist_nonneg)
      (fun k=>(mem_ball.1 (hβk k)).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  let αk := fun k=>α/(r k:ℂ)
  have hαk : ∀ k,αk k∈ball (0:ℂ) 1 := fun k=>by
    apply mem_ball_zero_iff.2
    unfold αk
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hr k).1,div_lt_one (hr k).1]
    exact (hr k).2.1
  have hαkLim : Tendsto αk atTop (𝓝 α) := by
    have hrC : Tendsto (fun k=>(r k:ℂ)) atTop (𝓝 (1:ℂ)) := by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hrLim
    simpa [αk, Pi.div_def] using (tendsto_const_nhds (x:=α)).div hrC one_ne_zero
  have hmark : ∀ k,P (φ (ψ k)) (βk k)=fR k (αk k) := by
    intro k
    unfold fR αk
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hr k).1.ne')]
    exact hβkP k
  choose g hg hgM hgP hgA using fun k=>(hP (φ (ψ k))).lift (fR k) (hfR k) (hfRM k)
    (αk k) (hαk k) (βk k) (hβkD k) (hmark k)
  obtain ⟨χ,G,hχ,hG,hGl⟩ := TauCeti.montel isOpen_ball hg (lb_one hgM)
  have hχ' := hχ.tendsto_atTop
  have hGa : G α=β := by
    have h1 := tlu_comp hG hGl (hαkLim.comp hχ') hα
    have h2 : Tendsto (fun n=>g (χ n) (αk (χ n))) atTop (𝓝 β) := by
      simp only [hgA]
      exact hβLim.comp hχ'
    exact tendsto_nhds_unique h1 h2
  have hG1 : ∀ z∈ball (0:ℂ) 1,‖G z‖≤1 := fun z hz=>
    le_of_tendsto' (hGl.tendsto_at hz).norm fun n=>(mem_ball_zero_iff.1 (hgM _ hz)).le
  have hGm : MapsTo G (ball 0 1) (ball 0 1) := fun z hz=>by
    apply mem_ball_zero_iff.2
    refine lt_of_le_of_ne (hG1 z hz) fun he=>?_
    have hh := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0:ℂ) 1).isPreconnected isOpen_ball hG hz
      (fun y hy=>by show ‖G y‖≤‖G z‖;rw [he];exact hG1 y hy) hα
    rw [hGa] at hh
    have hβ1 := mem_ball_zero_iff.1 hβ
    rw [hh,const_apply,he] at hβ1
    exact (lt_irrefl _ hβ1)
  refine ⟨G,hG,hGm,?_,hGa⟩
  intro x hx
  have hPsub : TendstoLocallyUniformlyOn (fun n=>P (φ (ψ (χ n)))) p atTop (ball 0 1) :=
    fun u hu x hx=>by
      obtain ⟨V,hV,hEv⟩ := hlim u hu x hx
      exact ⟨V,hV,(hψ.tendsto_atTop.comp hχ').eventually hEv⟩
  have hB := tlu_comp hp hPsub (hGl.tendsto_at hx) (hGm hx)
  have hRx : Tendsto (fun n=>fR (χ n) x) atTop (𝓝 (f x)) := by
    have hrC : Tendsto (fun n=>(r (χ n):ℂ)) atTop (𝓝 (1:ℂ)) := by
      have := Complex.continuous_ofReal.continuousAt.tendsto.comp (hrLim.comp hχ')
      simpa [Function.comp_def] using this
    have ht : Tendsto (fun n=>(r (χ n):ℂ)*x) atTop (𝓝 x) := by simpa using hrC.mul_const x
    exact (hf.continuousOn x hx).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ht,ht.eventually (isOpen_ball.mem_nhds hx)⟩)
  exact tendsto_nhds_unique hB (hRx.congr fun n=>(hgP (χ n) x hx).symm)

/-- Premise-free holomorphic disk cover of a plane domain
omitting two points. Both the bounded exhaustion and Schottky
estimate are independently checked actual theorems. -/
theorem actual_plane_diskcover {Y : Set ℂ} (hY : IsOpen Y) {u v a : ℂ}
    (hu : u∉Y) (hv : v∉Y) (huv : u≠v) (ha : a∈Y) :
    ∃ P : ℂ→ℂ,DCov (ball (0:ℂ) 1) P Y ∧ P 0=a :=
  plane_dcov_from_schottky GeneralMultibrot.ElementarySchottky.schottky_disk_bound hY hu hv huv ha

end GeneralMultibrot.UnboundedPlaneCover
