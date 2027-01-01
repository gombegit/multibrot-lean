/-
Private GeneralMultibrot research development.
Uniform analytic collar gluing for actual schlicht charts.
Finite subcover and identity theorem; no unproved normality.
-/
module
public import GeneralMultibrot.UnboundedChartDistortion

@[expose] public section
noncomputable section
open Filter Topology Set Function Metric Complex
open scoped BigOperators
namespace GeneralMultibrot.UnboundedChartCollarGlue
open UnboundedChartDistortion

/-- Two open disks centered on the unit circle cannot overlap only
on the outside of the circle. This gives the genuine identity
overlap needed for gluing the local analytic continuations. -/
theorem unit_center_disks_overlap_inside {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (h : (ball x a∩ball y b).Nonempty) :
    ((ball x a∩ball y b)∩ball (0:ℂ) 1).Nonempty := by
  obtain ⟨w,hwx,hwy⟩ := h
  have hab : ‖y-x‖<a+b := by
    have htri := norm_sub_le (y-w) (x-w)
    rw [show y-w-(x-w)=y-x by ring,norm_sub_rev y w,norm_sub_rev x w] at htri
    have h1 := mem_ball_iff_norm.1 hwx
    have h2 := mem_ball_iff_norm.1 hwy
    linarith
  let t := a/(a+b)
  have ht : 0<t := div_pos ha (by linarith)
  have ht1 : t<1 := (div_lt_one (by linarith : 0<a+b)).2 (by linarith)
  let v : ℂ := (1-t) • x+t • y
  have hvx : ‖v-x‖=t*‖y-x‖ := by
    have he : v-x=t • (y-x) := by unfold v; simp only [Complex.real_smul];push_cast;ring
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
  have hvy : ‖v-y‖=(1-t)*‖x-y‖ := by
    have he : v-y=(1-t) • (x-y) := by unfold v; simp only [Complex.real_smul];push_cast;ring
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.2 ht1)]
  have hvx' : v∈ball x a := mem_ball_iff_norm.2 (by
    rw [hvx]
    calc
      _<t*(a+b) := mul_lt_mul_of_pos_left hab ht
      _=a := by unfold t;field_simp)
  have hvy' : v∈ball y b := mem_ball_iff_norm.2 (by
    rw [hvy,norm_sub_rev x y]
    calc
      _<(1-t)*(a+b) := mul_lt_mul_of_pos_left hab (sub_pos.2 ht1)
      _=b := by unfold t;field_simp;ring)
  have hvcl : v∈closedBall (0:ℂ) 1 := by
    unfold v
    exact (convex_closedBall (0:ℂ) 1) (mem_closedBall_zero_iff.2 hx.le) (mem_closedBall_zero_iff.2 hy.le)
      (by linarith : 0≤1-t) ht.le (by ring)
  have hvClose : v∈closure (ball (0:ℂ) 1) := by rw [closure_ball _ (by norm_num : (1:ℝ)≠0)];exact hvcl
  obtain ⟨u,hu,huB⟩ := mem_closure_iff_nhds.1 hvClose _ ((isOpen_ball.inter isOpen_ball).mem_nhds ⟨hvx',hvy'⟩)
  exact ⟨u,hu,huB⟩

/-- Local boundary extensions which match the same interior map
agree analytically on every nonempty overlap. -/
theorem unit_center_disks_extension_agree {x y : ℂ} (hx : ‖x‖=1) (hy : ‖y‖=1)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) {f G H : ℂ→ℂ}
    (hG : AnalyticOnNhd ℂ G (ball x a)) (hH : AnalyticOnNhd ℂ H (ball y b))
    (hGe : EqOn G f (ball x a∩ball 0 1)) (hHe : EqOn H f (ball y b∩ball 0 1)) :
    EqOn G H (ball x a∩ball y b) := by
  intro v hv
  let V := ball x a∩ball y b
  have hV : IsOpen V := isOpen_ball.inter isOpen_ball
  have hVc : IsPreconnected V := ((convex_ball x a).inter (convex_ball y b)).isPreconnected
  obtain ⟨u,huV,huB⟩ := unit_center_disks_overlap_inside hx hy ha hb ⟨v,hv⟩
  have he : G=ᶠ[𝓝 u] H := by
    filter_upwards [(hV.inter isOpen_ball).eventually_mem ⟨huV,huB⟩] with z hz
    exact (hGe ⟨hz.1.1,hz.2⟩).trans (hHe ⟨hz.1.2,hz.2⟩).symm
  exact (hG.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hH.mono inter_subset_right) hVc huV he hv

/-- Distance to the unit circle has an explicit radial witness. -/
theorem radial_unit_distance {w : ℂ} (hw : w≠0) :
    ∃ ζ : ℂ,‖ζ‖=1 ∧ ‖w-ζ‖=|‖w‖-1| := by
  have h : 0<‖w‖ := norm_pos_iff.2 hw
  let ζ := ((‖w‖⁻¹:ℝ):ℂ)*w
  have hζ : ‖ζ‖=1 := by
    unfold ζ
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.2 h),inv_mul_cancel₀ h.ne']
  refine ⟨ζ,hζ,?_⟩
  have he : w-ζ=((1-‖w‖⁻¹:ℝ):ℂ)*w := by unfold ζ;push_cast;ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    _=|(1-‖w‖⁻¹)*‖w‖| := by rw [abs_mul,abs_of_nonneg (norm_nonneg w)]
    _=|‖w‖-1| := by congr 1;field_simp

/-- Uniform collar gluing from local, possibly varying radii and
bounds which are each uniform over all original schlicht maps.
The radius and growth constant are chosen before the map. -/
theorem uniform_schlicht_collar_glue
    (radius bound : {ζ : ℂ // ‖ζ‖=1}→ℝ)
    (hr : ∀ ζ,0<radius ζ) (hK : ∀ ζ,0≤bound ζ) :
    ∃ ε C : ℝ,0<ε ∧ 0<C ∧
      ∀ f : ℂ→ℂ,AnalyticOnNhd ℂ f (ball (0:ℂ) 1) → InjOn f (ball (0:ℂ) 1) →
      (∀ ζ : {ζ : ℂ // ‖ζ‖=1},∃ G : ℂ→ℂ,
        AnalyticOnNhd ℂ G (ball ζ.1 (radius ζ)) ∧
        EqOn G f (ball ζ.1 (radius ζ)∩ball 0 1) ∧
        ∀ w∈ball ζ.1 (radius ζ),‖G w-f 0‖≤bound ζ*‖deriv f 0‖) →
      ∃ F : ℂ→ℂ,AnalyticOnNhd ℂ F (ball (0:ℂ) (1+ε)) ∧ EqOn F f (ball 0 1) ∧
        (∀ w∈ball (0:ℂ) (1+ε),‖F w-f 0‖≤C*‖deriv f 0‖) ∧
        (∀ ζ : {ζ : ℂ // ‖ζ‖=1},∀ G : ℂ→ℂ,
          AnalyticOnNhd ℂ G (ball ζ.1 (radius ζ)) →
          EqOn G f (ball ζ.1 (radius ζ)∩ball 0 1) →
          EqOn F G (ball (0:ℂ) (1+ε)∩ball ζ.1 (radius ζ))) := by
  classical
  let X := {ζ : ℂ // ‖ζ‖=1}
  let S := sphere (0:ℂ) 1
  let U := fun ζ : X=>ball ζ.1 (radius ζ)
  have hS : IsCompact S := isCompact_sphere _ _
  have hCover : S⊆⋃ ζ : X,U ζ := by
    intro z hz
    let x : X:=⟨z,by simpa [S,mem_sphere,dist_zero_right] using hz⟩
    exact mem_iUnion.2 ⟨x,mem_ball_self (hr x)⟩
  obtain ⟨I,hI⟩ := hS.elim_finite_subcover U (fun _=>isOpen_ball) hCover
  let W := ⋃ (ζ : X) (_ : ζ∈I),U ζ
  have hW : IsOpen W := isOpen_iUnion fun _=>isOpen_iUnion fun _=>isOpen_ball
  obtain ⟨e,he,hThick⟩ := hS.exists_thickening_subset_open hW hI
  let ε := min (1/4:ℝ) (e/2)
  have hε : 0<ε := lt_min (by norm_num) (half_pos he)
  have hε4 : ε≤1/4 := min_le_left _ _
  have hεe : ε<e := (min_le_right _ _).trans_lt (by linarith)
  let ρ := 1-ε
  have hρ : 0≤ρ := by unfold ρ;linarith
  have hρ1 : ρ<1 := by unfold ρ;linarith
  let C0 := Real.exp (((1+ρ)/(1-ρ))*(1-Real.log (1/4:ℝ)))
  let C := C0+1+∑ ζ∈I,bound ζ
  have hSum : 0≤∑ ζ∈I,bound ζ := Finset.sum_nonneg fun _ _=>hK _
  have hC0 : 0<C0 := Real.exp_pos _
  have hC : 0<C := by unfold C;linarith
  refine ⟨ε,C,hε,hC,?_⟩
  intro f hf hinj hLocal
  choose G hG hGe hGb using hLocal
  let F := fun w : ℂ=>if w∈ball (0:ℂ) 1 then f w
    else if h : ∃ ζ : X,w∈U ζ then G h.choose w else 0
  have hFe : EqOn F f (ball (0:ℂ) 1) := by intro w hw;unfold F;rw [ite_eq_left hw]
  have hFG : ∀ ζ : X,EqOn F (G ζ) (U ζ) := by
    intro ζ w hw
    by_cases hwb : w∈ball (0:ℂ) 1
    · exact (hFe hwb).trans (hGe ζ ⟨hw,hwb⟩).symm
    · have hex : ∃ y : X,w∈U y := ⟨ζ,hw⟩
      unfold F
      rw [ite_eq_right hwb,dite_eq_left hex]
      exact unit_center_disks_extension_agree hex.choose.2 ζ.2 (hr _) (hr _)
        (hG _) (hG _) (hGe _) (hGe _) ⟨hex.choose_spec,hw⟩
  have hRing : ∀ w : ℂ,ρ<‖w‖→‖w‖<1+ε→w∈W := by
    intro w hw0 hw1
    have hwne : w≠0 := norm_ne_zero_iff.1 (by linarith)
    obtain ⟨ζ,hζ,hdist⟩ := radial_unit_distance hwne
    have hζS : ζ∈S := by simpa [S,mem_sphere,dist_zero_right] using hζ
    apply hThick
    refine mem_thickening_iff.2 ⟨ζ,hζS,?_⟩
    rw [dist_eq_norm,hdist,abs_lt]
    unfold ρ at hw0
    constructor <;> linarith
  have hF : AnalyticOnNhd ℂ F (ball (0:ℂ) (1+ε)) := by
    intro w hw
    by_cases hwb : w∈ball (0:ℂ) 1
    · exact (hf w hwb).congr ((isOpen_ball.eventually_mem hwb).mono (fun v hv=>(hFe hv).symm))
    · have hwn : 1≤‖w‖ := le_of_not_gt (fun h=>hwb (mem_ball_zero_iff.2 h))
      have hwW := hRing w (by unfold ρ;linarith) (mem_ball_zero_iff.1 hw)
      obtain ⟨ζ,hζ⟩ := mem_iUnion.1 hwW
      obtain ⟨hζI,hwZ⟩ := mem_iUnion.1 hζ
      exact (hG ζ w hwZ).congr ((isOpen_ball.eventually_mem hwZ).mono (fun v hv=>(hFG ζ hv).symm))
  have hFbound : ∀ w∈ball (0:ℂ) (1+ε),‖F w-f 0‖≤C*‖deriv f 0‖ := by
    intro w hw
    by_cases h : ‖w‖≤ρ
    · have hwb : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.2 (h.trans_lt hρ1)
      rw [hFe hwb]
      have hh := schlicht_difference_upper hf hinj hρ hρ1 h
      exact hh.trans (by
        calc
          _=C0*‖deriv f 0‖ := mul_comm _ _
          _≤C*‖deriv f 0‖ := mul_le_mul_of_nonneg_right (by unfold C;linarith) (norm_nonneg _))
    · have hwW := hRing w (lt_of_not_ge h) (mem_ball_zero_iff.1 hw)
      obtain ⟨ζ,hζ⟩ := mem_iUnion.1 hwW
      obtain ⟨hζI,hwZ⟩ := mem_iUnion.1 hζ
      rw [hFG ζ hwZ]
      refine (hGb ζ w hwZ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hh : bound ζ≤∑ y∈I,bound y := Finset.single_le_sum (fun i _=>hK i) hζI
      unfold C
      linarith
  refine ⟨F,hF,hFe,hFbound,?_⟩
  intro ζ J hJ hJe w hw
  have he := unit_center_disks_extension_agree ζ.2 ζ.2 (hr ζ) (hr ζ) (hG ζ) hJ (hGe ζ) hJe
    (show w∈ball ζ.1 (radius ζ)∩ball ζ.1 (radius ζ) from ⟨hw.2,hw.2⟩)
  exact (hFG ζ hw.2).trans he

end GeneralMultibrot.UnboundedChartCollarGlue
