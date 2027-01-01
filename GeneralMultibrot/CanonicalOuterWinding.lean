/-
Private general-degree Multibrot.
A true universal annular chart around the transformed compact outer end
winds -1 about the image of infinity. Passing back through inversion
and the normalized exterior chart of a marked old inner hole reverses
that winding to +1 about every point of the old hole.
-/
module
public import GeneralMultibrot.CanonicalUniversalEndMarking
public import GeneralMultibrot.CanonicalOuterTurn

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.CanonicalIdeal (AF)

theorem outer_winding_transport {R φ : ℂ→ℂ} {h : ℝ} (hh : 0<h)
    (hd : DifferentiableOn ℂ R (S h)) (hper : ∀ z∈S h,R (z+1)=R z)
    (hRnorm : ∀ z∈S h, ‖R z‖<1 ∧ R z≠0)
    (hwind : ∀ y : ℝ, 0<y → y<h → wind (fun t : ℝ=>R (t+y*I)) 0 = -1)
    {a lam : ℂ} (φd : DifferentiableOn ℂ φ exterior) (φn : ∀ z∈exterior,φ z≠a)
    (hlam : lam≠0) (φinf : Tendsto (fun z=>φ z/z) (cobounded ℂ) (𝓝 lam))
    (y : ℝ) (hy : 0<y) (hyh : y<h) :
    wind (fun t : ℝ=>φ ((R (t+y*I))⁻¹)) a = 1 := by
  obtain ⟨l,ld,le,lp⟩ := log_monodromy_of_wind hh hd hper
    (fun z hz=>(hRnorm z hz).2) hy hyh
  simp only [sub_zero] at le
  have hL (z : ℂ) (hz : z∈S h) : l (z+1)=l z-2*π*I := by
    rw [lp z hz,hwind y hy hyh]
    ring
  obtain ⟨M,Md,Me,Mp⟩ := exterior_log_increment φd φn hlam φinf
  have lm : MapsTo (fun z=>-l z) (S h) half := by
    intro z hz
    have hn := (hRnorm z hz).1
    rw [← le z hz,Complex.norm_exp,Real.exp_lt_one_iff] at hn
    change 0 < (-l z).re
    rw [neg_re]
    linarith
  have hE (z : ℂ) (hz : z∈S h) :
      exp (M (-l z)) = φ ((R z)⁻¹)-a := by
    rw [Me _ (lm hz),exp_neg,le z hz]
  have hP (z : ℂ) (hz : z∈S h) : M (-l (z+1)) = M (-l z)+2*π*I := by
    rw [hL z hz,neg_sub]
    rw [show (2*π*I-l z:ℂ)=-l z+2*π*I by ring,Mp _ (lm hz)]
  have ht (t : ℝ) : (t+y*I:ℂ) ∈ S h := by
    change 0 < (_:ℂ).im ∧ (_:ℂ).im < h
    simp [hy,hyh]
  have h := wind_eq (J:=fun t : ℝ=>φ ((R (t+y*I))⁻¹)) (q:=a)
    (L:=fun t : ℝ=>M (-l (t+y*I)))
    ((Md.continuousOn.comp ld.continuousOn.neg lm).comp (by fun_prop) fun t _=>ht t)
    (fun t _=>hE _ (ht t))
  have e : ((1:ℝ):ℂ)+y*I=((0:ℝ):ℂ)+y*I+1 := by push_cast; ring
  rw [e,hP _ (ht 0)] at h
  apply mul_left_cancel₀ two_pi_I_ne_zero
  linear_combination -h

end GeneralMultibrot.CanonicalDeckStrip
