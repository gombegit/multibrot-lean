/-
Private general-degree Multibrot. Genuine accessible ordinary marks
whose physical landing avoids any prescribed finite set, including
cut points and fan tips. A.e. radial existence was proved by finite
area and Fubini in CanonicalAccessibleOrdinaryMarks. If all such
limits were in the finite forbidden set, their vanishing polynomial
would have radial limit zero a.e. on the side; its bounded-derivative
primitive extends continuously by Lipschitz control, has constant
boundary trace by dominated convergence, and analytically continues
by zero through the side. Thus the polynomial vanishes identically,
contradicting genuine one-turn injectivity of the AF collar.
-/
module
public import GeneralMultibrot.CanonicalAccessibleOrdinaryMarks
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Removability.Basic
public import GeneralMultibrot.TauCeti.Analysis.Contour.Primitive

@[expose] public section
open Set Filter Topology Function Complex MeasureTheory Metric Bornology
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)

/-- A bounded holomorphic strip function with zero radial limit a.e.
on one open interval vanishes identically. The primitive, rather
than the function itself, is extended continuously through the side. -/
theorem bounded_holo_ae_radial_zero {f : ℂ→ℂ} {h a b : ℝ} (hh : 0<h) (hab : a<b)
    (hd : DifferentiableOn ℂ f (S h)) {C : ℝ≥0} (hC : ∀ z∈S h,‖f z‖≤C)
    (hRad : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
      Tendsto (fun y : ℝ=>f ((x:ℂ)+y*I)) (𝓝[>] 0) (𝓝 0)) :
    EqOn f 0 (S h) := by
  classical
  let z₀ : ℂ := (h/2:ℝ)*I
  have hz₀ : z₀∈S h := by simp [z₀,S,half_pos hh,half_lt_self hh]
  obtain ⟨G,hG⟩ := TauCeti.Contour.isExactOn_of_starConvex (isOpen_S h)
    ((convex_S h).starConvex hz₀) hd
  have hLip : LipschitzOnWith C G (S h) := (convex_S h).lipschitzOnWith_of_nnNorm_deriv_le
    (fun z hz=>(hG z hz).differentiableAt) (fun z hz=>by rw [(hG z hz).deriv];exact_mod_cast hC z hz)
  have hRe : LipschitzOnWith C (Complex.re∘G) (S h) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    calc dist ((G x).re) ((G y).re)=|(G x-G y).re| := by rw [Real.dist_eq,sub_re]
      _≤‖G x-G y‖ := abs_re_le_norm _
      _=dist (G x) (G y) := (dist_eq_norm _ _).symm
      _≤C*dist x y := hLip.dist_le_mul x hx y hy
  have hIm : LipschitzOnWith C (Complex.im∘G) (S h) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    calc dist ((G x).im) ((G y).im)=|(G x-G y).im| := by rw [Real.dist_eq,sub_im]
      _≤‖G x-G y‖ := abs_im_le_norm _
      _=dist (G x) (G y) := (dist_eq_norm _ _).symm
      _≤C*dist x y := hLip.dist_le_mul x hx y hy
  obtain ⟨u,hu,hue⟩ := hRe.extend_real
  obtain ⟨v,hv,hve⟩ := hIm.extend_real
  let F : ℂ→ℂ := fun z=>(u z:ℂ)+v z*I
  have hFc : Continuous F := (continuous_ofReal.comp hu.continuous).add
    ((continuous_ofReal.comp hv.continuous).mul continuous_const)
  have hFG : EqOn F G (S h) := by
    intro z hz
    apply Complex.ext
    · simpa [F] using (hue hz).symm
    · simpa [F] using (hve hz).symm
  have hFlat : ∀ x∈Ioo a b,∀ x'∈Ioo a b,F (x:ℂ)=F (x':ℂ) := by
    intro x hx x' hx'
    wlog hxx : x≤x' generalizing x x'
    · exact (this x' hx' x hx (le_of_not_ge hxx)).symm
    have hxI : uIcc x x'⊆Ioo a b := ordConnected_Ioo.uIcc_subset hx hx'
    have hDom : Ioc x x'⊆Ioo a b := fun t ht=>hxI (by rw [uIcc_of_le hxx];exact ⟨ht.1.le,ht.2⟩)
    let l := 𝓝[>] (0:ℝ)
    have hsmall : ∀ᶠ y in l,y∈Ioo (0:ℝ) h := Ioo_mem_nhdsGT hh
    have hmap (y : ℝ) (hy : y∈Ioo 0 h) (x : ℝ) : (x:ℂ)+y*I∈S h := by simpa [S] using hy
    have hEq (y : ℝ) (hy : y∈Ioo 0 h) :
        (∫ t : ℝ in x..x',f ((t:ℂ)+y*I))=F ((x':ℂ)+y*I)-F ((x:ℂ)+y*I) := by
      have hder (t : ℝ) (_ : t∈uIcc x x') :
          HasDerivAt (fun t : ℝ=>G ((t:ℂ)+y*I)) (f ((t:ℂ)+y*I)) t := by
        -- Shift the complex derivative by the fixed imaginary height.
        have he := (hG _ (hmap y hy t)).comp (t:ℂ) ((hasDerivAt_id (t:ℂ)).add_const ((y:ℂ)*I))
        simpa using he.comp_ofReal
      have hIntegrable : IntervalIntegrable (fun t : ℝ=>f ((t:ℂ)+y*I)) volume x x' :=
        (hd.continuousOn.comp (by fun_prop) (fun t _=>hmap y hy t)).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hIntegrable,hFG (hmap y hy x'),hFG (hmap y hy x)]
    have hInt : Tendsto (fun y : ℝ=>∫ t : ℝ in x..x',f ((t:ℂ)+y*I)) l (𝓝 0) := by
      have hM : IsFiniteMeasure (volume.restrict (Ioc x x')) := ⟨by simp [Real.volume_Ioc]⟩
      have hLim := tendsto_integral_filter_of_dominated_convergence (l:=l)
        (μ:=volume.restrict (Ioc x x'))
        (F:=fun y t : ℝ=>f ((t:ℂ)+y*I)) (f:=fun _=>0) (fun _ : ℝ=>(C:ℝ))
        ?_ ?_ (integrable_const _) ?_
      · simpa [intervalIntegral.integral_of_le hxx] using hLim
      · filter_upwards [hsmall] with y hy
        have hInt : IntervalIntegrable (fun t : ℝ=>f ((t:ℂ)+y*I)) volume x x' :=
          (hd.continuousOn.comp (by fun_prop) (fun t _=>hmap y hy t)).intervalIntegrable
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxx).mp hInt).aestronglyMeasurable
      · filter_upwards [hsmall] with y hy
        exact Eventually.of_forall fun t=>hC _ (hmap y hy t)
      · exact ae_mono (Measure.restrict_mono hDom le_rfl) hRad
    have hRight : Tendsto (fun y : ℝ=>F ((x':ℂ)+y*I)-F ((x:ℂ)+y*I)) l
        (𝓝 (F (x':ℂ)-F (x:ℂ))) := by
      have hl₁ := ((hFc.comp (by fun_prop : Continuous (fun y : ℝ=>(x':ℂ)+y*I))).tendsto (0:ℝ)).mono_left
        (show l≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
      have hl₂ := ((hFc.comp (by fun_prop : Continuous (fun y : ℝ=>(x:ℂ)+y*I))).tendsto (0:ℝ)).mono_left
        (show l≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
      simpa using hl₁.sub hl₂
    have hRight₀ : Tendsto (fun y : ℝ=>F ((x':ℂ)+y*I)-F ((x:ℂ)+y*I)) l (𝓝 0) :=
      hInt.congr' (hsmall.mono hEq)
    exact (sub_eq_zero.mp (tendsto_nhds_unique hRight hRight₀)).symm
  let x₀ : ℝ := (a+b)/2
  have hx₀ : x₀∈Ioo a b := by constructor <;> dsimp [x₀] <;> linarith
  let Ω : Set ℂ := {z|z.re∈Ioo a b∧z.im∈Ioo (-h/2) (h/2)}
  let A : Set ℂ := {z|0≤z.im}
  let H : ℂ→ℂ := A.piecewise (fun z=>F z-F (x₀:ℂ)) 0
  have hΩo : IsOpen Ω := (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have hΩc : Convex ℝ Ω := ((convex_Ioo a b).linear_preimage Complex.reLm).inter
    ((convex_Ioo (-h/2) (h/2)).linear_preimage Complex.imLm)
  have hAc : IsClosed A := isClosed_le continuous_const continuous_im
  have hHc : ContinuousOn H Ω := by
    refine ContinuousOn.piecewise (fun z hz=>?_) ?_ continuousOn_const
    · have h0 : z.im=0 := by rw [show A={w : ℂ|0≤w.im} from rfl,Complex.frontier_setOfPred_le_im] at hz;exact hz.2
      have he : z=(z.re:ℂ) := by apply Complex.ext <;> simp [h0]
      change F z-F (x₀:ℂ)=0
      rw [he,hFlat z.re hz.1.1 x₀ hx₀,sub_self]
    · exact (hFc.sub continuous_const).continuousOn
  have hHd : DifferentiableOn ℂ H (Ω∩{z : ℂ|z.im≠0}) := by
    intro z hz
    rcases lt_or_gt_of_ne hz.2 with hneg|hpos
    · have he : H=ᶠ[𝓝 z] (fun _=>0) := by
        filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds hneg] with w hw
        exact Set.piecewise_eq_of_notMem _ _ _ (not_le_of_gt hw)
      exact ((differentiableAt_const (0:ℂ)).congr_of_eventuallyEq he).differentiableWithinAt
    · have hzS : z∈S h := ⟨hpos,hz.1.2.2.trans (half_lt_self hh)⟩
      have he : H=ᶠ[𝓝 z] (fun w=>G w-F (x₀:ℂ)) := by
        filter_upwards [(isOpen_S h).mem_nhds hzS] with w hw
        change H w=G w-F (x₀:ℂ)
        change A.piecewise (fun z=>F z-F (x₀:ℂ)) 0 w=G w-F (x₀:ℂ)
        rw [Set.piecewise_eq_of_mem _ _ _ hw.1.le,hFG hw]
      exact (((hG z hzS).sub_const _).differentiableAt.congr_of_eventuallyEq he).differentiableWithinAt
  have hHa := (TauCeti.differentiableOn_of_continuousOn_of_differentiableOn_im_ne_zero hΩo hHc hHd).analyticOnNhd hΩo
  let w₀ := (x₀:ℂ)-(h/4:ℝ)*I
  have hw₀ : w₀∈Ω := by
    change w₀.re∈Ioo a b∧w₀.im∈Ioo (-h/2) (h/2)
    constructor
    · simpa [w₀] using hx₀
    · simp [w₀];constructor <;> linarith
  have hW : H=ᶠ[𝓝 w₀] 0 := by
    filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds (show w₀.im<0 by simp [w₀,hh])] with w hw
    exact Set.piecewise_eq_of_notMem _ _ _ (not_le_of_gt hw)
  have hHz : EqOn H 0 Ω := hHa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc.isPreconnected hw₀ hW
  let w₁ := (x₀:ℂ)+(h/4:ℝ)*I
  have hw₁ : w₁∈Ω∩S h := by
    change (w₁.re∈Ioo a b∧w₁.im∈Ioo (-h/2) (h/2)) ∧ (0<w₁.im∧w₁.im<h)
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · simpa [w₁] using hx₀
    · change (-h/2)<w₁.im∧w₁.im<h/2
      simp [w₁];constructor <;> linarith
    · simpa [w₁] using (div_pos hh (by norm_num : (0:ℝ)<4))
    · simp [w₁];linarith
  have hGe : EqOn G (fun _=>F (x₀:ℂ)) (Ω∩S h) := by
    intro w hw
    have he := hHz hw.1
    change A.piecewise (fun z=>F z-F (x₀:ℂ)) 0 w=(0:ℂ) at he
    rw [Set.piecewise_eq_of_mem _ _ _ hw.2.1.le,hFG hw.2] at he
    exact sub_eq_zero.mp he
  have hFe : f=ᶠ[𝓝 w₁] 0 := by
    filter_upwards [(hΩo.inter (isOpen_S h)).mem_nhds hw₁] with w hw
    have he : G=ᶠ[𝓝 w] fun _=>F (x₀:ℂ) := by
      filter_upwards [(hΩo.inter (isOpen_S h)).mem_nhds hw] with w hw
      exact hGe hw
    exact (hG w hw.2).unique ((hasDerivAt_const w (F (x₀:ℂ))).congr_of_eventuallyEq he)
  exact (hd.analyticOnNhd (isOpen_S h)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_S h).isPreconnected hw₁.2 hFe

/-- Every actual open side has an accessible point outside any finite
forbidden set of physical points, not only finite ordinary labels. -/
theorem actual_accessible_avoid_physical_points {Y : Set ℂ} {N : Filter ℂ}
    {P : ℂ→ℂ} {h a b : ℝ} (A : AF Y N P h) (hY : IsBounded Y)
    (hab : a<b) (hb : b≤a+1) {Bad : Set ℂ} (hBad : Bad.Finite) :
    ∃ x∈Ioo a b,∃ l∉Bad,Tendsto (fun y : ℝ=>P ((x:ℂ)+y*I)) (𝓝[>] 0) (𝓝 l) := by
  classical
  by_contra! hn
  let p : ℂ→ℂ := fun z=>∏ w ∈ hBad.toFinset,(z-w)
  let f := p∘P
  have hpd : Differentiable ℂ p := by
    have hall (B : Finset ℂ) : Differentiable ℂ (fun z : ℂ=>∏ w ∈ B,(z-w)) := by
      induction B using Finset.induction_on with
      | empty => simpa using (differentiable_const (1:ℂ))
      | @insert w B hw ih =>
        have he : (fun z : ℂ=>∏ v ∈ insert w B,(z-v)) =
            (fun z : ℂ=>z-w) * (fun z : ℂ=>∏ v ∈ B,(z-v)) := by
          funext z
          simp [Finset.prod_insert hw,Pi.mul_apply]
        rw [he]
        exact (differentiable_id.sub_const w).mul ih
    exact hall hBad.toFinset
  have hd : DifferentiableOn ℂ f (S h) := hpd.comp_differentiableOn A.diff
  have hroot (z : ℂ) : p z=0↔z∈Bad := by simp [p,Finset.prod_eq_zero_iff,sub_eq_zero]
  obtain ⟨M,hM⟩ := ((isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hY.closure⟩).image hpd.continuous).isBounded.exists_norm_le
  let C : ℝ≥0 := ⟨max M 0,le_max_right _ _⟩
  have hC : ∀ z∈S h,‖f z‖≤C := fun z hz=>(hM _ ⟨P z,subset_closure (A.maps hz),rfl⟩).trans (le_max_left _ _)
  obtain ⟨k,hk,hkh,hAE⟩ := actual_low_radial_integrable A hY hab hb
  have hRad : ∀ᵐ x : ℝ ∂volume.restrict (Ioo a b),
      Tendsto (fun y : ℝ=>f ((x:ℂ)+y*I)) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hAE,ae_restrict_mem measurableSet_Ioo] with x hx hx'
    obtain ⟨l,hl⟩ := actual_radial_limit_of_integrable A hk hkh hx
    have hBadl : l∈Bad := by by_contra hOut;exact hn x hx' l hOut hl
    have he : p l=0 := (hroot l).2 hBadl
    have hlim := hpd.continuous.continuousAt.tendsto.comp hl
    simpa [f,Function.comp_def,he] using hlim
  have hz := bounded_holo_ae_radial_zero A.h_pos hab hd hC hRad
  obtain ⟨δ,hδ,hFib⟩ := A.inj
  let y := min δ h/2
  have hy : 0<y := half_pos (lt_min hδ A.h_pos)
  have hyh : y<h := (half_lt_self (lt_min hδ A.h_pos)).trans_le (min_le_right _ _)
  have hyδ : y<δ := (half_lt_self (lt_min hδ A.h_pos)).trans_le (min_le_left _ _)
  let q : ℝ→ℂ := fun x=>P ((x:ℂ)+y*I)
  have hqS (x : ℝ) : (x:ℂ)+y*I∈S h := by simp [S,hy,hyh]
  have hq : MapsTo q (Ioo (0:ℝ) 1) Bad := fun x _=>(hroot _).1 (hz (hqS x))
  have hi : InjOn q (Ioo (0:ℝ) 1) := by
    intro x hx x' hx' he
    obtain ⟨n,hn⟩ := hFib _ (hqS x) _ (hqS x') (by simpa using hyδ) (by simpa using hyδ) he
    have ee := congrArg Complex.re hn
    simp at ee
    have hN : (-1:ℝ)<n∧(n:ℝ)<1 := ⟨by linarith [hx.2,hx'.1],by linarith [hx.1,hx'.2]⟩
    have hN' : (-1:ℤ)<n∧n<1 := by exact_mod_cast hN
    have he : n=0 := by omega
    simpa [he] using ee.symm
  exact (Set.Ioo_infinite (show (0:ℝ)<1 by norm_num)).not_finite
    (Set.Finite.of_injOn hq hi hBad)

end GeneralMultibrot.CanonicalIdeal
