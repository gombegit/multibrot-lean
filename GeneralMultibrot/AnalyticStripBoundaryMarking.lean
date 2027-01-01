/-
For an injective positively oriented analytic strip collar, the reflected
boundary parametrization is globally one-to-one, periodic with increment
one, and has strictly positive derivative in the angular coordinate.
-/
module
public import GeneralMultibrot.AnalyticStripReflection
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.AnalyticStripReflection
noncomputable section
namespace GeneralMultibrot.AnalyticStripBoundaryMarking
set_option maxHeartbeats 1000000

/-- No two distinct axis points can coincide: any overlapping image
neighborhoods contain a right-side point, contradicting right injectivity. -/
theorem axis_inj_of_reflection {E:ℂ→ℂ} {h:ℝ} (hh:0<h)
    (hEd:DifferentiableOn ℂ E (stripBand (-h) h))
    (hEpos:∀z∈verticalStrip h,0<(E z).re)
    (hEneg:∀z∈stripBand (-h) 0,(E z).re<0)
    (hEzero:∀z:ℂ,z.re=0→(E z).re=0)
    (hi:InjOn E (verticalStrip h)) :
    InjOn E {z|z.re=0} := by
  intro x hx y hy he
  change x.re=0 at hx
  change y.re=0 at hy
  by_contra hne
  let B := stripBand (-h) h
  have hBo : IsOpen B := stripBand_open _ _
  have hxB : x∈B := ⟨by linarith,by linarith⟩
  have hyB : y∈B := ⟨by linarith,by linarith⟩
  have hMap : ∀z:ℂ,z.re=0→𝓝 (E z)≤map E (𝓝 z) := by
    intro z hz
    have hzB : z∈B := ⟨by linarith,by linarith⟩
    apply ((hEd.analyticAt (hBo.mem_nhds hzB)).eventually_constant_or_nhds_le_map_nhds).resolve_left
    intro hloc
    have hfre : ∃ᶠ w in 𝓝 z, w∈verticalStrip h := mem_closure_iff_frequently.mp (axis_mem_closure_strip hh hz)
    obtain ⟨w,hw,hew⟩ := (hfre.and_eventually hloc).exists
    have hpr := hEpos w hw
    rw [hew,hEzero z hz] at hpr
    exact lt_irrefl 0 hpr
  obtain ⟨U,V,hU,hV,hxU,hyV,hdisj⟩ := t2_separation hne
  have hx1 : E '' (U∩B)∈𝓝 (E x) := hMap x hx (image_mem_map ((hU.inter hBo).mem_nhds ⟨hxU,hxB⟩))
  have hy1 : E '' (V∩B)∈𝓝 (E x) := by rw [he]; exact hMap y hy (image_mem_map ((hV.inter hBo).mem_nhds ⟨hyV,hyB⟩))
  have hn : E '' (U∩B) ∩ E '' (V∩B)∈𝓝 (E x) := inter_mem hx1 hy1
  have hp : ∃ᶠ w in 𝓝 (E x),w∈verticalStrip h :=
    mem_closure_iff_frequently.mp (axis_mem_closure_strip hh (hEzero x hx))
  obtain ⟨w,hw,hu,hv⟩ := (hp.and_eventually hn).exists
  obtain ⟨u,huB,heu⟩ := hu
  obtain ⟨v,hvB,hev⟩ := hv
  have hpos : ∀t∈B,E t=w→t∈verticalStrip h := by
    intro t ht htw
    refine ⟨?_,ht.2⟩
    by_contra! hle
    have hnon : (E t).re≤0 := by
      rcases lt_or_eq_of_le hle with hl|he
      · exact (hEneg t ⟨ht.1,hl⟩).le
      · rw [hEzero t he]
    rw [htw] at hnon
    exact (not_le_of_gt hw.1) hnon
  have hu' := hpos u huB.2 heu
  have hv' := hpos v hvB.2 hev
  have uv := hi hu' hv' (heu.trans hev.symm)
  exact Set.disjoint_left.mp hdisj huB.1 (uv.symm ▸ hvB.1)

theorem reflected_injective {f E:ℂ→ℂ} {h:ℝ} (hh:0<h)
    (hEd:DifferentiableOn ℂ E (stripBand (-h) h))
    (hEpos:∀z∈verticalStrip h,0<(E z).re)
    (hEneg:∀z∈stripBand (-h) 0,(E z).re<0)
    (hEzero:∀z:ℂ,z.re=0→(E z).re=0)
    (hposEq:EqOn E f (verticalStrip h))
    (hnegEq:∀z∈stripBand (-h) 0,E z=-conj (f (-conj z)))
    (hfi:InjOn f (verticalStrip h)) :
    InjOn E (stripBand (-h) h) := by
  have hright : InjOn E (verticalStrip h) := hfi.congr hposEq.symm
  have hleft : InjOn E (stripBand (-h) 0) := by
    intro z hz w hw hzw
    have hz' : -conj z∈verticalStrip h := by
      change 0<(-conj z).re ∧ (-conj z).re<h
      simp only [Complex.conj_re,Complex.neg_re]
      constructor <;> linarith [hz.1,hz.2]
    have hw' : -conj w∈verticalStrip h := by
      change 0<(-conj w).re ∧ (-conj w).re<h
      simp only [Complex.conj_re,Complex.neg_re]
      constructor <;> linarith [hw.1,hw.2]
    rw [hnegEq z hz,hnegEq w hw] at hzw
    have he := hfi hz' hw' (star_injective (neg_injective hzw))
    exact star_injective (neg_injective he)
  have haxis := axis_inj_of_reflection hh hEd hEpos hEneg hEzero hright
  intro z hz w hw he
  rcases lt_trichotomy z.re 0 with hzn|hzz|hzp <;>
    rcases lt_trichotomy w.re 0 with hwn|hwz|hwp
  · exact hleft ⟨hz.1,hzn⟩ ⟨hw.1,hwn⟩ he
  · have h1 := hEneg z ⟨hz.1,hzn⟩
    rw [he,hEzero w hwz] at h1
    exact False.elim (lt_irrefl 0 h1)
  · have h1 := hEneg z ⟨hz.1,hzn⟩
    rw [he] at h1
    linarith [hEpos w ⟨hwp,hw.2⟩]
  · have h1 := hEneg w ⟨hw.1,hwn⟩
    rw [←he,hEzero z hzz] at h1
    exact False.elim (lt_irrefl 0 h1)
  · exact haxis hzz hwz he
  · have h1 := hEpos w ⟨hwp,hw.2⟩
    rw [←he,hEzero z hzz] at h1
    exact False.elim (lt_irrefl 0 h1)
  · have h1 := hEneg w ⟨hw.1,hwn⟩
    rw [←he] at h1
    linarith [hEpos z ⟨hzp,hz.2⟩]
  · have h1 := hEpos z ⟨hzp,hz.2⟩
    rw [he,hEzero w hwz] at h1
    exact False.elim (lt_irrefl 0 h1)
  · exact hright ⟨hzp,hz.2⟩ ⟨hwp,hw.2⟩ he

/-- The angular lift after reflection has genuine strictly positive derivative.
This is the boundary input for the annular radial interpolation. -/
theorem actual_angular_lift {f:ℂ→ℂ} {h:ℝ} (hh:0<h)
    (hf:DifferentiableOn ℂ f (verticalStrip h))
    (hp:∀z∈verticalStrip h,∀ n:ℤ,f (z+(n:ℂ)*I)=f z+(n:ℂ)*I)
    (hpos:∀z∈verticalStrip h,0<(f z).re)
    (hlow:∀ε>0,∃δ>0,∀z∈verticalStrip h,z.re<δ→(f z).re<ε)
    (hi:InjOn f (verticalStrip h)) :
    ∃ E:ℂ→ℂ, Continuous E ∧ DifferentiableOn ℂ E (stripBand (-h/2) (h/2)) ∧
      EqOn E f (verticalStrip (h/2)) ∧
      InjOn E (stripBand (-h/2) (h/2)) ∧
      (∀t:ℝ,E ((t:ℂ)*I)=(((E ((t:ℂ)*I)).im:ℝ):ℂ)*I) ∧
      (∀t:ℝ,E (((t+1:ℝ):ℂ)*I)=E ((t:ℂ)*I)+I) ∧
      StrictMono (fun t:ℝ=>(E ((t:ℂ)*I)).im) ∧
      (∀t:ℝ, ∃ A>0, HasDerivAt (fun s:ℝ=>(E ((s:ℂ)*I)).im) A t) ∧
      (∀z∈stripBand (-h/2) 0,(E z).re<0) := by
  have hp' : ∀ z∈verticalStrip h,∀ n:ℤ,(f (z+(n:ℂ)*I)).re=(f z).re := by
    intro z hz n
    rw [hp z hz n]; simp
  obtain ⟨E,hEc,hEd,heq,hzero,hneg,href⟩ := exists_reflected_extension hh hf hp' hpos hlow
  have hh' : 0<h/2 := by linarith
  have hsmall : verticalStrip (h/2)⊆verticalStrip h := fun z hz=>⟨hz.1,by linarith [hz.2]⟩
  have hpos' : ∀z∈verticalStrip (h/2),0<(E z).re := fun z hz=>by rw [heq hz]; exact hpos z (hsmall hz)
  have hEi : InjOn E (stripBand (-h/2) (h/2)) := by
    simpa only [neg_div] using reflected_injective hh' (by simpa only [neg_div] using hEd) hpos'
      (by simpa only [neg_div] using hneg) hzero heq (by simpa only [neg_div] using href) (hi.mono hsmall)
  have hEper : ∀t:ℝ,E (((t+1:ℝ):ℂ)*I)=E ((t:ℂ)*I)+I := by
    intro t
    have hpE : EqOn (fun z=>E (z+I)) (fun z=>E z+I) (verticalStrip (h/2)) := by
      intro z hz
      have hz' : z+I∈verticalStrip (h/2) := by simpa [verticalStrip] using hz
      change E (z+I)=E z+I
      rw [heq hz',heq hz]
      simpa using hp z (hsmall hz) 1
    have hc := hpE.closure (hEc.comp (by fun_prop)) (hEc.add continuous_const)
    have hz := axis_mem_closure_strip hh' (show (((t:ℂ)*I):ℂ).re=0 by simp)
    have he := hc hz
    change E ((t:ℂ)*I+I)=E ((t:ℂ)*I)+I at he
    rw [show (((t+1:ℝ):ℂ)*I)=(t:ℂ)*I+I by push_cast; ring]
    exact he
  let A : ℝ→ℝ := fun t=>(E ((t:ℂ)*I)).im
  have hAc : Continuous A := Complex.continuous_im.comp (hEc.comp (by fun_prop))
  have hAi : Injective A := by
    intro t s ht
    have he : E ((t:ℂ)*I)=E ((s:ℂ)*I) := by
      apply Complex.ext
      · rw [hzero _ (by simp),hzero _ (by simp)]
      · exact ht
    have ht' : ((t:ℂ)*I)∈stripBand (-h/2) (h/2) := by
      change -h/2 < ((t:ℂ)*I).re ∧ ((t:ℂ)*I).re<h/2
      simp; constructor <;> linarith
    have hs' : ((s:ℂ)*I)∈stripBand (-h/2) (h/2) := by
      change -h/2 < ((s:ℂ)*I).re ∧ ((s:ℂ)*I).re<h/2
      simp; constructor <;> linarith
    have hz := congrArg Complex.im (hEi ht' hs' he)
    simpa using hz
  have hAmono : StrictMono A := by
    rcases hAc.strictMono_of_inj hAi with hA|hA
    · exact hA
    · exfalso
      have hp := congrArg Complex.im (hEper 0)
      have hainc : A 1=A 0+1 := by simpa [A] using hp
      have hm := hA (show (0:ℝ)<1 by norm_num)
      linarith
  refine ⟨E,hEc,hEd,heq,hEi,?_,hEper,hAmono,?_,hneg⟩
  · intro t
    apply Complex.ext
    · simpa using hzero ((t:ℂ)*I) (by simp)
    · simp
  · intro t
    let z := (t:ℂ)*I
    have hz : z∈stripBand (-h/2) (h/2) := by
      change -h/2<z.re ∧ z.re<h/2
      simp [z]; constructor <;> linarith
    have hd := (hEd.differentiableAt ((stripBand_open _ _).mem_nhds hz)).hasDerivAt
    have hne := GeneralMultibrot.ProperExterior.deriv_ne_zero_of_injOn (stripBand_open _ _) hEd hEi hz
    have hcomp : HasDerivAt (fun w:ℂ=>E (w*I)) (deriv E z*I) (t:ℂ) :=
      by
      have harg : HasDerivAt (fun w:ℂ=>w*I) I (t:ℂ) := by simpa using ((hasDerivAt_id' (t:ℂ)).mul_const I)
      exact HasDerivAt.comp (h₂ := E) (h := fun w:ℂ=>w*I) (t:ℂ) hd harg
    have hconst : HasDerivAt (fun w:ℝ=>(E ((w:ℂ)*I)).re) 0 t := by
      have he : (fun w:ℝ=>(E ((w:ℂ)*I)).re)=(fun _ => (0:ℝ)) := funext fun w=>hzero _ (by simp)
      rw [he]
      exact hasDerivAt_const t 0
    have hzero' := hcomp.real_of_complex.unique hconst
    have him : (deriv E z).im=0 := by simp [Complex.mul_re] at hzero'; linarith
    have hdA := (hcomp.const_mul (-I)).real_of_complex
    have hdA' : HasDerivAt A (deriv E z).re t := by
      convert hdA using 1
      · ext w
        simp [A,Complex.mul_re]
      · simp [Complex.mul_re,Complex.mul_im]
    have hn := hdA'.nonneg_of_monotone hAmono.monotone
    have hp : 0<(deriv E z).re := lt_of_le_of_ne hn (fun he=>hne (Complex.ext (by simpa using he.symm) (by simpa using him)))
    exact ⟨_,hp,hdA'⟩

end GeneralMultibrot.AnalyticStripBoundaryMarking
