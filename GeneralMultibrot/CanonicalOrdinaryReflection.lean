/-
Private general-degree Multibrot. Strong form of CanonicalOrdinaryBoundaryOrder:
actual reflected log chart, injective through the entire lower ideal line,
with marked period and the correct sign on the opposite side. This is a
chart on the ideal boundary, not physical boundary continuity.
-/
module
public import GeneralMultibrot.CanonicalOrdinaryBoundaryOrder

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
open GeneralMultibrot.AnalyticStripReflectionBound (stripBand)
open GeneralMultibrot.ExteriorWinding (exterior)

def idealBand (r : ℝ) : Set ℂ := {z|-r<z.im ∧ z.im<r}
lemma idealBand_open (r : ℝ) : IsOpen (idealBand r) :=
  isOpen_lt continuous_const continuous_im |>.inter (isOpen_lt continuous_im continuous_const)

structure ReflectedOrdinaryEnd (θ P : ℂ→ℂ) (h : ℝ) where
  ρ : ℝ
  ρpos : 0<ρ
  ρlt : ρ<h
  l : ℂ→ℂ
  L : ℂ→ℂ
  b : ℝ→ℝ
  ld : DifferentiableOn ℂ l (S h)
  le : ∀ z∈S h,exp (l z)=θ (P z)
  lp : ∀ z∈S h,l (z+1)=l z-2*π*I
  lpos : ∀ z∈S h,0<(l z).re
  low : ∀ ε>0,∃ δ>0,∀ z∈S h,z.im<δ→(l z).re<ε
  Lc : Continuous L
  Ld : DifferentiableOn ℂ L (idealBand ρ)
  Li : InjOn L (idealBand ρ)
  Le : EqOn L l (S ρ)
  Ln : ∀ z∈idealBand ρ,z.im<0→(L z).re<0
  bc : Continuous b
  ba : StrictAnti b
  bp : ∀ x,b (x+1)=b x-2*π
  ax : ∀ x : ℝ,L (x:ℂ)=(b x:ℂ)*I

theorem actual_ordinary_reflected_log {A Y : Set ℂ} {φ θ P : ℂ→ℂ}
    (E : ExteriorPair A φ θ) (hYA : Y⊆Aᶜ) {h : ℝ}
    (U : UniversalEnd Y (𝓝ˢ A) θ P h) :
    Nonempty (ReflectedOrdinaryEnd θ P h) := by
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
  let τ := ρ/2
  have hτ : 0<τ := half_pos hρ
  let L : ℂ→ℂ := fun z=>((2*π:ℝ):ℂ)*R (-I*z)
  have hmB : MapsTo (fun z : ℂ=>-I*z) (idealBand τ) (stripBand (-ρ/2) (ρ/2)) := by
    intro z hz
    change -ρ/2<(-I*z).re ∧ (-I*z).re<ρ/2
    simp
    exact ⟨by simpa [τ,neg_div] using hz.1,by simpa [τ] using hz.2⟩
  have hLd : DifferentiableOn ℂ L (idealBand τ) :=
    (hRd.comp (by fun_prop) hmB).const_mul _
  have hLi : InjOn L (idealBand τ) := by
    intro z hz w hw he
    have he' : R (-I*z)=R (-I*w) := mul_left_cancel₀ hpiz he
    exact mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) (hRi (hmB hz) (hmB hw) he')
  have hlEq : EqOn L l (S τ) := by
    intro z hz
    have hz' : -I*z∈verticalStrip (ρ/2) := by
      change 0<(-I*z).re ∧ (-I*z).re<ρ/2
      simpa [S,τ] using hz
    dsimp [L]
    rw [hRe hz']
    dsimp [f]
    rw [show I*(-I*z)=z by linear_combination -z*I_sq]
    field_simp
  have hneg : ∀ z∈idealBand τ,z.im<0→(L z).re<0 := by
    intro z hz hn
    have hzs : -I*z∈stripBand (-ρ/2) 0 := by
      change -ρ/2<(-I*z).re ∧ (-I*z).re<0
      simp
      exact ⟨by simpa [τ,neg_div] using hz.1,hn⟩
    dsimp [L]
    rw [Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg hpi (hRneg _ hzs)
  have hax : ∀ x : ℝ,L (x:ℂ)=(b x:ℂ)*I := by
    intro x
    dsimp [L,b]
    rw [show -I*(x:ℂ)=(-x:ℂ)*I by ring]
    have he := hRaxis (-x)
    push_cast at he
    rw [he]
    push_cast
    simp
    ring
  have hlLow : ∀ ε>0,∃ δ>0,∀ z∈S h,z.im<δ→(l z).re<ε := by
    intro ε hε
    let V : Set ℂ := interior {y|y∉A→‖θ y‖<Real.exp ε}
    have hAV : A⊆V := fun y hy=>mem_interior_iff_mem_nhds.mpr (E.near hy (Real.one_lt_exp_iff.mpr hε))
    obtain ⟨δ,hδ,hδV⟩ := U.af.low V (isOpen_interior.mem_nhdsSet.mpr hAV)
    refine ⟨δ,hδ,fun z hz hzi=>?_⟩
    have he := interior_subset (hδV z hz hzi) (hYA (U.af.maps hz))
    rw [←hle z hz,norm_exp,Real.exp_lt_exp] at he
    exact he
  exact ⟨⟨τ,hτ,(half_lt_self hρ).trans hρh,l,L,b,hld,hle,hlper,hlRe,hlLow,
    (continuous_const.mul (hRc.comp (by fun_prop))),hLd,hLi,hlEq,hneg,hb,hbAnti,hbper,hax⟩⟩

end GeneralMultibrot.CanonicalFullContinuum
