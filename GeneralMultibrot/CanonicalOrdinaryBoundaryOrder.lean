/-
Private general-degree Multibrot.
True order and deck offset of the ordinary circular coordinates on
every low ideal boundary line of the canonical universal annular
cover. The logarithmic marking from actual end construction is
holomorphic; reflect its injective low collar across the ideal line
using the independently verified analytic strip reflection theorem.
No extension of the physical Julia-boundary map is assumed.
-/
module
public import GeneralMultibrot.CanonicalUniversalEndMarking
public import GeneralMultibrot.CanonicalOrdinaryInnerCollar
public import GeneralMultibrot.AnalyticStripBoundaryMarking

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.AnalyticStripBoundaryMarking
open GeneralMultibrot.ExteriorWinding (exterior)

theorem actual_ordinary_ideal_boundary_order {A Y : Set ℂ} {φ θ P : ℂ→ℂ}
    (E : ExteriorPair A φ θ) (hYA : Y⊆Aᶜ) {h : ℝ}
    (U : UniversalEnd Y (𝓝ˢ A) θ P h) :
    ∃ l : ℂ→ℂ, DifferentiableOn ℂ l (S h) ∧
      (∀ z∈S h,exp (l z)=θ (P z)) ∧
      (∀ z∈S h,l (z+1)=l z-2*π*I) ∧
      ∃ b : ℝ→ℝ, Continuous b ∧ StrictAnti b ∧
        (∀ x,b (x+1)=b x-2*π) ∧
        ∀ x : ℝ,Tendsto l (𝓝[S h] (x:ℂ)) (𝓝 ((b x:ℂ)*I)) := by
  obtain ⟨l,hld,hle,hlper⟩ := U.log_mark
  obtain ⟨ε,hε,hPinj⟩ := U.af.inj
  let ρ := min ε h/2
  have hρ : 0<ρ := half_pos (lt_min hε U.af.h_pos)
  have hρε : ρ<ε := (half_lt_self (lt_min hε U.af.h_pos)).trans_le (min_le_left _ _)
  have hρh : ρ<h := (half_lt_self (lt_min hε U.af.h_pos)).trans_le (min_le_right _ _)
  have hm : MapsTo (fun z=>I*z) (verticalStrip ρ) (S h) := by
    intro z hz
    have hr : (I*z).im=z.re := by simp
    exact ⟨hr.symm ▸ hz.1,hr.symm ▸ hz.2.trans hρh⟩
  have hpi : (0:ℝ)<2*π := Real.two_pi_pos
  have hpiz : ((2*π:ℝ):ℂ)≠0 := by exact_mod_cast hpi.ne'
  have hLn : ∀ z∈S h,∀ n:ℤ,l (z+n)=l z-(n:ℂ)*(2*π*I) := by
    intro z hz n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
        have he := hlper (z+n) (CanonicalIdeal.add_mem hz n)
        push_cast at he ih ⊢
        rw [show z+(n+1:ℂ)=(z+n)+1 by ring,he,ih]
        ring
    | pred n ih =>
        have he := hlper (z+(-n-1:ℤ)) (CanonicalIdeal.add_mem hz (-n-1))
        push_cast at he ih ⊢
        rw [show z+(-(n:ℂ)-1)+1=z+(-(n:ℂ)) by ring] at he
        rw [ih] at he
        linear_combination -he
  let f : ℂ→ℂ := fun z=>l (I*z)/((2*π:ℝ):ℂ)
  have hfd : DifferentiableOn ℂ f (verticalStrip ρ) :=
    (hld.comp (by fun_prop) hm).div_const _
  have hfp : ∀ z∈verticalStrip ρ,∀ n:ℤ,f (z+(n:ℂ)*I)=f z+(n:ℂ)*I := by
    intro z hz n
    dsimp [f]
    have he := hLn (I*z) (hm hz) (-n)
    push_cast at he
    rw [show I*(z+(n:ℂ)*I)=I*z+(-(n:ℂ)) by linear_combination (n:ℂ)*I_sq,he]
    field_simp
    push_cast
    ring
  have hlRe (z : ℂ) (hz : z∈S h) : 0<(l z).re := by
    have he : 1<‖θ (P z)‖ := E.theta_maps (hYA (U.af.maps hz))
    rw [←hle _ hz,norm_exp,Real.one_lt_exp_iff] at he
    exact he
  have hfpos : ∀ z∈verticalStrip ρ,0<(f z).re := by
    intro z hz
    dsimp [f]; rw [div_ofReal_re]; exact div_pos (hlRe _ (hm hz)) hpi
  have hflow : ∀ t>0,∃ δ>0,∀ z∈verticalStrip ρ,z.re<δ→(f z).re<t := by
    intro t ht
    let V : Set ℂ := interior {y | y∉A→‖θ y‖<Real.exp (2*π*t)}
    have hR : 1<Real.exp (2*π*t) := Real.one_lt_exp_iff.mpr (mul_pos hpi ht)
    have hAV : A⊆V := fun y hy=>mem_interior_iff_mem_nhds.mpr (E.near hy hR)
    obtain ⟨δ,hδ,hδV⟩ := U.af.low V (isOpen_interior.mem_nhdsSet.mpr hAV)
    refine ⟨δ,hδ,fun z hz hzδ=>?_⟩
    have he := hδV (I*z) (hm hz) (by simpa using hzδ)
    have hθ : ‖θ (P (I*z))‖<Real.exp (2*π*t) := interior_subset he (hYA (U.af.maps (hm hz)))
    rw [←hle _ (hm hz),norm_exp,Real.exp_lt_exp] at hθ
    dsimp [f]; rw [div_ofReal_re,div_lt_iff₀ hpi]
    linarith
  have hfi : InjOn f (verticalStrip ρ) := by
    intro x hx y hy he
    have hxS := hm hx
    have hyS := hm hy
    have hlEq : l (I*x)=l (I*y) := (div_left_inj' hpiz).mp he
    have hpEq : P (I*x)=P (I*y) := by
      rw [←E.right _ (hYA (U.af.maps hxS)),←E.right _ (hYA (U.af.maps hyS)),
        ←hle _ hxS,←hle _ hyS,hlEq]
    obtain ⟨n,hn⟩ := hPinj _ hxS _ hyS (by simp; exact hx.2.trans hρε)
      (by simp; exact hy.2.trans hρε) hpEq
    have he' := hLn (I*x) hxS n
    rw [← hn,hlEq] at he'
    change l (I*y)=l (I*y)-(n:ℂ)*(2*π*I) at he'
    have hn0 : (n:ℂ)*(2*π*I)=0 := by
      calc _ = l (I*y)-(l (I*y)-(n:ℂ)*(2*π*I)) := by ring
        _ = 0 := by rw [← he',sub_self]
    have hpiC : (2*π:ℂ)≠0 := by exact_mod_cast hpi.ne'
    have hn' : (n:ℂ)=0 := (mul_eq_zero.mp hn0).resolve_right (mul_ne_zero hpiC I_ne_zero)
    have hnz : n=0 := by exact_mod_cast hn'
    rw [hnz,Int.cast_zero,add_zero] at hn
    exact mul_left_cancel₀ I_ne_zero hn.symm
  obtain ⟨R,hRc,hRd,hRe,hRi,hRaxis,hRper,hRm,hRder,hRneg⟩ :=
    actual_angular_lift hρ hfd hfp hfpos hflow hfi
  let b : ℝ→ℝ := fun x=>2*π*(R ((-x:ℂ)*I)).im
  have hb : Continuous b := continuous_const.mul (continuous_im.comp (hRc.comp (by fun_prop)))
  have hbAnti : StrictAnti b := by
    intro x y hxy
    apply mul_lt_mul_of_pos_left _ hpi
    simpa only [ofReal_neg] using hRm (show -y< -x by linarith)
  have hbper : ∀ x,b (x+1)=b x-2*π := by
    intro x
    have he := hRper (-(x+1))
    have hx : (-(x+1)+1:ℝ)=-x := by ring
    rw [hx] at he
    have he' := congrArg Complex.im he
    simp only [add_im,I_im] at he'
    dsimp [b]
    push_cast at he' ⊢
    nlinarith
  have hblim : ∀ x : ℝ,Tendsto l (𝓝[S h] (x:ℂ)) (𝓝 ((b x:ℂ)*I)) := by
    intro x
    have h1 : Tendsto (fun z : ℂ=>((2*π:ℝ):ℂ)*R (-I*z)) (𝓝[S h] (x:ℂ))
        (𝓝 (((2*π:ℝ):ℂ)*R (-I*(x:ℂ)))) :=
      ((continuous_const.mul (hRc.comp (by fun_prop))).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have he : l=ᶠ[𝓝[S h] (x:ℂ)] (fun z=>((2*π:ℝ):ℂ)*R (-I*z)) := by
      have hi : ∀ᶠ z : ℂ in 𝓝[S h] (x:ℂ),z.im<ρ/2 :=
        (continuous_im.continuousAt.tendsto.eventually (gt_mem_nhds (by simpa using half_pos hρ))).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin,hi] with z hz hzi
      have hζ : -I*z∈verticalStrip (ρ/2) := by
        change 0<(-I*z).re ∧ (-I*z).re<ρ/2
        simp; exact ⟨hz.1,hzi⟩
      rw [hRe hζ]
      dsimp [f]
      rw [show I*(-I*z)=z by linear_combination -z*I_sq]
      field_simp
    have hlim := h1.congr' he.symm
    have haxis := hRaxis (-x)
    push_cast at haxis
    have heq : -I*(x:ℂ)=(-x:ℂ)*I := by ring
    rw [heq,haxis] at hlim
    have eq : ((2*π:ℝ):ℂ) * ((((R ((-x:ℂ)*I)).im:ℝ):ℂ)*I) = (b x:ℂ)*I := by dsimp [b]; push_cast; ring
    rw [eq] at hlim
    exact hlim
  exact ⟨l,hld,hle,hlper,b,hb,hbAnti,hbper,hblim⟩

end GeneralMultibrot.CanonicalFullContinuum
