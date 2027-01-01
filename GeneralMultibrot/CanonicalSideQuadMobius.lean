/-
Private general-degree Multibrot. Explicit genuine quadrilateral for two
finite marked ideal intervals in the opposite sides of a strip, via a
real Möbius normalization and the checked actual elliptic quadrilateral.
-/
module
public import GeneralMultibrot.CanonicalWideSideCount

@[expose] public section
open Set Filter Topology Complex Metric Function
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism (exp_im)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)

def upperHP : Set ℂ := {z|0<z.im}
def se (h : ℝ) (z : ℂ) : ℂ := exp (π*z/h)
def sl (h : ℝ) (w : ℂ) : ℂ := (h/π:ℝ)*log w

lemma se_diff (h : ℝ) : Differentiable ℂ (se h) := by unfold se; fun_prop
lemma se_maps {h : ℝ} (hh : 0<h) : MapsTo (se h) (S h) upperHP := fun z hz=>(exp_im hh hz).1
lemma sl_maps {h : ℝ} (hh : 0<h) : MapsTo (sl h) upperHP (S h) := by
  intro w hw
  change 0<w.im at hw
  have ha : 0<arg w := by
    apply lt_of_le_of_ne (arg_nonneg_iff.mpr hw.le)
    intro e
    exact hw.ne' (arg_eq_zero_iff.mp e.symm).2
  have hb : arg w<π := by
    refine lt_of_le_of_ne (arg_le_pi _) fun e=>?_
    linarith [(arg_eq_pi_iff.mp e).2]
  change 0<(sl h w).im ∧ (sl h w).im<h
  rw [sl,im_ofReal_mul,log_im]
  refine ⟨by positivity,?_⟩
  have hp := Real.pi_pos
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
  exact mul_lt_mul_of_pos_left hb hh
lemma sl_diff (h : ℝ) : DifferentiableOn ℂ (sl h) upperHP := fun w hw=>by
  have hs : w∈slitPlane := Or.inr (ne_of_gt hw)
  exact ((differentiableAt_log hs).const_mul _).differentiableWithinAt
lemma se_sl {h : ℝ} (hh : 0<h) {w : ℂ} (hw : w∈upperHP) : se h (sl h w)=w := by
  have h0 : w≠0 := fun e=>by rw [e] at hw; change 0<(0:ℂ).im at hw; simp at hw
  rw [se,sl,show (π*(((h/π:ℝ):ℂ)*log w)/h:ℂ)=log w by push_cast; field_simp [show (h:ℂ)≠0 by exact_mod_cast hh.ne'],exp_log h0]
lemma sl_se {h : ℝ} (hh : 0<h) {z : ℂ} (hz : z∈S h) : sl h (se h z)=z := by
  have hb := (exp_im hh hz).2
  rw [sl,se,log_exp (by linarith [hb.1,Real.pi_pos]) hb.2.le]
  push_cast; field_simp [show (h:ℂ)≠0 by exact_mod_cast hh.ne']

lemma sl_pos_limit {h r : ℝ} (hr : 0<r) : Tendsto (sl h) (𝓝 (r:ℂ)) (𝓝 ((h/π*Real.log r:ℝ):ℂ)) := by
  have hc := (continuousAt_clog (x:=(r:ℂ)) (Or.inl (by simpa using hr))).tendsto.const_mul ((h/π:ℝ):ℂ)
  rw [← ofReal_log hr.le] at hc
  exact_mod_cast hc
lemma sl_neg_limit {h r : ℝ} (hh : 0<h) (hr : 0<r) :
    Tendsto (sl h) (𝓝[upperHP] ((-r:ℝ):ℂ)) (𝓝 ((h/π*Real.log r:ℝ)+h*I)) := by
  have hz : ((-r:ℝ):ℂ).re<0 := by simp [hr]
  have he : ((-r:ℝ):ℂ).im=0 := by simp
  have H := (tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hz he).mono_left
    (nhdsWithin_mono _ (fun z hz=>(show 0<z.im from hz).le : upperHP⊆{z:ℂ|0≤z.im}))
  have e := H.const_mul ((h/π:ℝ):ℂ)
  have e' : ((h/π:ℝ):ℂ)*(Real.log ‖((-r:ℝ):ℂ)‖+π*I) = ((h/π*Real.log r:ℝ):ℂ)+h*I := by
    rw [norm_real,Real.norm_of_nonpos (neg_nonpos.mpr hr.le),neg_neg]
    push_cast; field_simp
  rwa [e'] at e

def sm (A B : ℝ) (w : ℂ) : ℂ := (w-A)/(B-w)
def sn (A B : ℝ) (w : ℂ) : ℂ := (B*w+A)/(w+1)
lemma sm_den {B : ℝ} {w : ℂ} (hw : w∈upperHP) : (B:ℂ)-w≠0 := fun e=>by
  have := congrArg im e; simp at this; exact hw.ne' this
lemma sn_den {w : ℂ} (hw : w∈upperHP) : w+1≠0 := fun e=>by
  have := congrArg im e; simp at this; exact hw.ne' this
lemma sm_maps {A B : ℝ} (hAB : A<B) : MapsTo (sm A B) upperHP upperHP := by
  intro w hw
  have hD : 0<normSq ((B:ℂ)-w) := normSq_pos.mpr (sm_den hw)
  change 0<(sm A B w).im
  rw [sm,div_im]
  rw [show (w-(A:ℂ)).im = w.im by simp,show ((B:ℂ)-w).re=B-w.re by simp,
    show (w-(A:ℂ)).re=w.re-A by simp,show ((B:ℂ)-w).im= -w.im by simp]
  rw [← sub_div,show w.im*(B-w.re)-(w.re-A)* -w.im=(B-A)*w.im by ring]
  exact div_pos (mul_pos (sub_pos.mpr hAB) hw) hD
lemma sn_maps {A B : ℝ} (hAB : A<B) : MapsTo (sn A B) upperHP upperHP := by
  intro w hw
  have hD : 0<normSq (w+1) := normSq_pos.mpr (sn_den hw)
  change 0<(sn A B w).im
  rw [sn,div_im]
  simp only [add_re,add_im,ofReal_re,ofReal_im,im_ofReal_mul,re_ofReal_mul,one_re,one_im,add_zero]
  rw [← sub_div,show B*w.im*(w.re+1)-(B*w.re+A)*w.im=(B-A)*w.im by ring]
  exact div_pos (mul_pos (sub_pos.mpr hAB) hw) hD
lemma sm_diff (A B : ℝ) : DifferentiableOn ℂ (sm A B) upperHP := fun w hw=>by
  have hne := sm_den (B:=B) hw
  exact (by fun_prop (disch:=assumption) : DifferentiableAt ℂ (fun z : ℂ=>(z-A)/(B-z)) w).differentiableWithinAt
lemma sn_diff (A B : ℝ) : DifferentiableOn ℂ (sn A B) upperHP := fun w hw=>by
  have hne := sn_den hw
  exact (by fun_prop (disch:=assumption) : DifferentiableAt ℂ (fun z : ℂ=>(B*z+A)/(z+1)) w).differentiableWithinAt
lemma sm_sn {A B : ℝ} (hAB : A<B) {w : ℂ} (hw : w∈upperHP) : sm A B (sn A B w)=w := by
  have hab : (B:ℂ)-A≠0 := by exact_mod_cast (sub_pos.mpr hAB).ne'
  have hden := sn_den hw
  have hden' := sm_den (B:=B) (sn_maps hAB hw)
  rw [sm,div_eq_iff hden']
  dsimp [sn]; field_simp [hden]; ring
lemma sn_sm_general {A B : ℝ} (hAB : A<B) {w : ℂ} (hw : (B:ℂ)-w≠0) : sn A B (sm A B w)=w := by
  have hab : (B:ℂ)-A≠0 := by exact_mod_cast (sub_pos.mpr hAB).ne'
  have he : sm A B w+1=((B:ℂ)-A)/(B-w) := by dsimp [sm]; field_simp [hw]; ring
  have hn : sm A B w+1≠0 := by rw [he]; exact div_ne_zero hab hw
  rw [sn,div_eq_iff hn]
  dsimp [sm]; field_simp [hw]; ring

/-- Coordinate of the opposite top side after the bottom interval is
normalized to the entire lower ideal line of the new strip. -/
def topCoord (h A B : ℝ) (x : ℝ) : ℝ := Real.log ((Real.exp (π*x/h)+A)/(Real.exp (π*x/h)+B))
lemma topCoord_cont {h A B : ℝ} (hA : 0<A) (hAB : A<B) : Continuous (topCoord h A B) := by
  have hB := hA.trans hAB
  have E : Continuous (fun x : ℝ=>Real.exp (π*x/h)) := by fun_prop
  exact ((E.add_const A).div (E.add_const B) (fun x=>(add_pos (Real.exp_pos _) hB).ne')).log
    (fun x=>div_ne_zero (add_pos (Real.exp_pos _) hA).ne' (add_pos (Real.exp_pos _) hB).ne')
lemma topCoord_mono {h A B : ℝ} (hh : 0<h) (hA : 0<A) (hAB : A<B) : StrictMono (topCoord h A B) := by
  intro x y hxy
  have hB := hA.trans hAB
  let X := Real.exp (π*x/h)
  let Y := Real.exp (π*y/h)
  have hXY : X<Y := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy Real.pi_pos) hh)
  have hx : 0<X := Real.exp_pos _
  have hy : 0<Y := Real.exp_pos _
  change Real.log ((X+A)/(X+B))<Real.log ((Y+A)/(Y+B))
  apply Real.log_lt_log (by positivity)
  rw [div_lt_div_iff₀ (by positivity : 0<X+B) (by positivity : 0<Y+B)]
  nlinarith [mul_pos (sub_pos.mpr hXY) (sub_pos.mpr hAB)]
end GeneralMultibrot.CanonicalIdeal
