/-
Analytic strip collar extension: periodic real-part maximum principle
and uniform linear vanishing at the boundary. No boundary continuity of
the original complex function is assumed.
-/
module
public import GeneralMultibrot.LocalRealMaximum
public import GeneralMultibrot.AnnularCollarCover
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularMarking
noncomputable section
namespace GeneralMultibrot.AnalyticStripReflectionBound
set_option maxHeartbeats 1000000

def stripBand (a b : ℝ) : Set ℂ := Complex.re ⁻¹' Ioo a b

def closedStripBand (a b : ℝ) : Set ℂ := Complex.re ⁻¹' Icc a b

theorem stripBand_open (a b : ℝ) : IsOpen (stripBand a b) :=
  isOpen_Ioo.preimage Complex.continuous_re

theorem stripBand_convex (a b : ℝ) : Convex ℝ (stripBand a b) :=
  (convex_Ioo a b).linear_preimage Complex.reCLM.toLinearMap

theorem stripBand_subset_closed (a b : ℝ) : stripBand a b ⊆ closedStripBand a b :=
  preimage_mono Ioo_subset_Icc_self

theorem stripBand_closure_subset (a b : ℝ) :
    closure (stripBand a b) ⊆ closedStripBand a b :=
  closure_minimal (stripBand_subset_closed a b) (isClosed_Icc.preimage Complex.continuous_re)

theorem real_boundary_mem_closure {a b : ℝ} (hab : a < b) :
    (a : ℂ) ∈ closure (stripBand a b) := by
  have ha : a ∈ closure (Ioo a b) := by rw [closure_Ioo hab.ne]; exact ⟨le_rfl,hab.le⟩
  have hcont : Continuous (fun t : ℝ => (t : ℂ)) := Complex.continuous_ofReal
  apply closure_mono _ (mem_closure_image hcont.continuousAt ha)
  rintro _ ⟨t,ht,rfl⟩
  simpa [stripBand] using ht

/-- Uniform periodic strip boundary maximum without artificial side edges. -/
theorem periodic_real_max {f : ℂ → ℂ} {h a b B : ℝ}
    (ha : 0 < a) (hab : a < b) (hb : b < h)
    (hf : DifferentiableOn ℂ f (verticalStrip h))
    (hp : ∀ z∈verticalStrip h, ∀ n:ℤ, (f (z+(n:ℂ)*I)).re = (f z).re)
    (hbound : ∀ z:ℂ, z.re=a ∨ z.re=b → (f z).re≤B) :
    ∀ z∈closedStripBand a b, (f z).re≤B := by
  intro z hz
  change a≤z.re ∧ z.re≤b at hz
  by_contra! hzbad
  let Q : Set ℂ := {w | w.re∈Icc a b ∧ w.im∈Icc (0:ℝ) 1}
  have hQ : IsCompact Q := by
    have heq : Q = (fun t : ℝ×ℝ => (t.1:ℂ)+(t.2:ℂ)*I) '' (Icc a b ×ˢ Icc (0:ℝ) 1) := by
      ext w; constructor
      · intro hw
        exact ⟨(w.re,w.im),hw,Complex.re_add_im w⟩
      · rintro ⟨⟨x,y⟩,ht,rfl⟩
        rcases ht with ⟨⟨hx,hy⟩,hx',hy'⟩
        simpa [Q] using And.intro (And.intro hx hy) (And.intro hx' hy')
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hQsub : Q⊆verticalStrip h := by
    intro w hw
    exact ⟨ha.trans_le hw.1.1,hw.1.2.trans_lt hb⟩
  have hreduce : ∀w:ℂ,a≤w.re→w.re≤b→∃w'∈Q,(f w').re=(f w).re := by
    intro w hlo hhi
    let n : ℤ := -⌊w.im⌋
    let w' := w+(n:ℂ)*I
    have hwr : w'.re=w.re := by simp [w']
    have hwi : w'.im=w.im-(⌊w.im⌋:ℝ) := by simp [w',n,sub_eq_add_neg]
    refine ⟨w',⟨⟨by rwa [hwr],by rwa [hwr]⟩,?_⟩,hp w ⟨ha.trans_le hlo,hhi.trans_lt hb⟩ n⟩
    rw [hwi]
    exact ⟨by linarith [Int.floor_le w.im],by linarith [Int.lt_floor_add_one w.im]⟩
  obtain ⟨z',hz',hez⟩ := hreduce z hz.1 hz.2
  have hc : ContinuousOn (fun w => (f w).re) Q :=
    Complex.continuous_re.comp_continuousOn (hf.continuousOn.mono hQsub)
  obtain ⟨x,hx,hmax⟩ := hQ.exists_isMaxOn ⟨z',hz'⟩ hc
  have hxbad : B<(f x).re := by
    have hm := hmax hz'
    change (f z').re≤(f x).re at hm
    linarith
  have hxi : x∈stripBand a b := by
    exact ⟨lt_of_le_of_ne hx.1.1 (fun he => (not_le_of_gt hxbad) (hbound x (Or.inl he.symm))),
      lt_of_le_of_ne hx.1.2 (fun he => (not_le_of_gt hxbad) (hbound x (Or.inr he)))⟩
  let g : ℂ→ℂ := fun w => Complex.exp (f w)
  have hgCl : DiffContOnCl ℂ g (stripBand a b) := by
    have hs : closure (stripBand a b) ⊆ verticalStrip h := by
      intro w hw
      have hi := stripBand_closure_subset a b hw
      exact ⟨ha.trans_le hi.1,hi.2.trans_lt hb⟩
    have hg := Complex.differentiable_exp.comp_differentiableOn hf
    exact ⟨hg.mono ((stripBand_subset_closed a b).trans (fun w hw => ⟨ha.trans_le hw.1,hw.2.trans_lt hb⟩)),
      hg.continuousOn.mono hs⟩
  have hgm : IsMaxOn (norm ∘ g) (stripBand a b) x := by
    intro w hw
    obtain ⟨w',hw',he⟩ := hreduce w hw.1.le hw.2.le
    have hm := hmax hw'
    change (f w').re≤(f x).re at hm
    change ‖Complex.exp (f w)‖≤‖Complex.exp (f x)‖
    rw [Complex.norm_exp,Complex.norm_exp,Real.exp_le_exp,← he]
    exact hm
  have he := Complex.norm_eqOn_closure_of_isPreconnected_of_isMaxOn
    (stripBand_convex a b).isPreconnected (stripBand_open a b) hgCl hxi hgm (real_boundary_mem_closure hab)
  change ‖Complex.exp (f (a:ℂ))‖=‖Complex.exp (f x)‖ at he
  rw [Complex.norm_exp,Complex.norm_exp,Real.exp_eq_exp] at he
  exact (not_le_of_gt hxbad) (he ▸ hbound (a:ℂ) (Or.inl (by simp)))

/-- A positive periodic strip harmonic function vanishing uniformly at
the left end is bounded above linearly in distance to that end. -/
theorem linear_real_part_at_end {f : ℂ→ℂ} {h : ℝ} (hh : 0<h)
    (hf : DifferentiableOn ℂ f (verticalStrip h))
    (hp : ∀ z∈verticalStrip h,∀ n:ℤ,(f (z+(n:ℂ)*I)).re=(f z).re)
    (hpos : ∀z∈verticalStrip h,0<(f z).re)
    (hlow : ∀ ε>0,∃ δ>0,∀ z∈verticalStrip h,z.re<δ→(f z).re<ε) :
    ∃ C>0,∀z∈verticalStrip (h/2),(f z).re≤C*z.re := by
  let b := h/2
  have hb0 : 0<b := by dsimp [b]; linarith
  have hbh : b<h := by dsimp [b]; linarith
  let L : Set ℂ := (fun t:ℝ => (b:ℂ)+(t:ℂ)*I) '' Icc (0:ℝ) 1
  have hLc : IsCompact L := isCompact_Icc.image (by fun_prop)
  have hLsub : L⊆verticalStrip h := by
    rintro _ ⟨t,ht,rfl⟩; simpa [verticalStrip] using And.intro hb0 hbh
  have hLne : L.Nonempty := ⟨(b:ℂ)+((0:ℝ):ℂ)*I,⟨0,by simp,rfl⟩⟩
  obtain ⟨w,hw,hmax⟩ := hLc.exists_isMaxOn hLne
    (Complex.continuous_re.comp_continuousOn (hf.continuousOn.mono hLsub))
  let C := (f w).re / b
  have hC : 0<C := div_pos (hpos w (hLsub hw)) hb0
  have htop : ∀ y:ℂ,y.re=b → (f y).re≤C*b := by
    intro y hy
    let n : ℤ := -⌊y.im⌋
    have hm : y+(n:ℂ)*I∈L := by
      refine ⟨y.im-(⌊y.im⌋:ℝ),⟨by linarith [Int.floor_le y.im],by linarith [Int.lt_floor_add_one y.im]⟩,?_⟩
      apply Complex.ext <;> simp [hy,n,sub_eq_add_neg]
    have he := hp y (by exact ⟨by simpa [hy] using hb0,by simpa [hy] using hbh⟩) n
    have hbnd := hmax hm
    change (f (y+(n:ℂ)*I)).re≤(f w).re at hbnd
    rw [he] at hbnd
    rwa [show C*b=(f w).re by dsimp [C]; field_simp]
  refine ⟨C,hC,?_⟩
  intro z hz
  have hz' : 0<z.re ∧ z.re<b := hz
  by_contra! hbad
  let ε := ((f z).re-C*z.re)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  obtain ⟨δ,hδ,hbelow⟩ := hlow ε hε
  let a := min δ z.re / 2
  have ha : 0<a := div_pos (lt_min hδ hz'.1) (by norm_num)
  have had : a<δ := by dsimp [a]; linarith [min_le_left δ z.re]
  have haz : a<z.re := by dsimp [a]; linarith [min_le_right δ z.re]
  let F : ℂ→ℂ := fun v => f v-(C:ℂ)*v
  have hF : DifferentiableOn ℂ F (verticalStrip h) :=
    hf.sub (differentiableOn_id.const_mul _)
  have hpF : ∀v∈verticalStrip h,∀n:ℤ,(F (v+(n:ℂ)*I)).re=(F v).re := by
    intro v hv n
    simp only [F,Complex.sub_re, hp v hv n, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.add_re,Complex.mul_re,Complex.intCast_im,Complex.I_im,Complex.I_re]
    ring
  have hB : ∀v:ℂ,v.re=a∨v.re=b→(F v).re≤ε := by
    intro v hv
    have he : (F v).re=(f v).re-C*v.re := by simp [F,Complex.mul_re]
    rw [he]
    rcases hv with ha'|hb'
    · have hvS : v∈verticalStrip h := ⟨by simpa [ha'] using ha,by rw [ha']; exact haz.trans (hz'.2.trans hbh)⟩
      have ht := hbelow v hvS (by simpa [ha'] using had)
      rw [ha']
      linarith [mul_pos hC ha]
    · have ht := htop v hb'
      rw [hb']
      linarith
  have hineq := periodic_real_max ha (haz.trans hz'.2) hbh hF hpF hB z ⟨haz.le,hz'.2.le⟩
  simp [F,Complex.mul_re] at hineq
  dsimp [ε] at hineq
  linarith


/-- The right-half-plane Schwarz derivative bound on an actual disk. -/
theorem right_half_plane_deriv_bound {f:ℂ→ℂ} {z:ℂ} {r:ℝ} (hr:0<r)
    (hf : DifferentiableOn ℂ f (ball z r))
    (hpos : ∀w∈ball z r,0<(f w).re) :
    ‖deriv f z‖*r≤2*(f z).re := by
  let a := f z
  have ha : 0<a.re := hpos z (mem_ball_self hr)
  let g := fun w => (f w-a)/(f w+conj a)
  have hden : ∀w∈ball z r,f w+conj a≠0 := by
    intro w hw he
    have h := congrArg Complex.re he
    simp at h
    linarith [hpos w hw]
  have hg : DifferentiableOn ℂ g (ball z r) :=
    (hf.sub_const a).div (hf.add_const (conj a)) hden
  have hgz : g z=0 := by simp [g,a]
  have hmap : MapsTo g (ball z r) (closedBall (g z) 1) := by
    intro w hw
    rw [hgz,mem_closedBall_zero_iff]
    change ‖(f w-a)/(f w+conj a)‖≤1
    rw [norm_div,div_le_one (norm_pos_iff.mpr (hden w hw))]
    have hdiff : ‖f w+conj a‖^2-‖f w-a‖^2=4*(f w).re*a.re := by
      simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
      ring
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by nlinarith [mul_pos (hpos w hw) ha]))
  have hsch := Complex.norm_deriv_le_div_of_mapsTo_ball hg hmap hr
  have hd := (hf.differentiableAt (ball_mem_nhds _ hr)).hasDerivAt
  have hgD := (hd.sub_const a).fun_div (hd.add_const (conj a)) (hden z (mem_ball_self hr))
  have hea : a+conj a=(2*a.re:ℝ) := by apply Complex.ext <;> simp <;> ring
  have hgd : deriv g z=deriv f z/(2*a.re:ℝ) := by
    rw [hgD.deriv]
    change (deriv f z*(a+conj a)-(a-a)*deriv f z)/(a+conj a)^2=_
    rw [hea,sub_self,zero_mul,sub_zero]
    have hn : ((2*a.re:ℝ):ℂ)≠0 := by exact_mod_cast (show (2*a.re:ℝ)≠0 by positivity)
    field_simp
  rw [hgd,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at hsch
  have hh := (div_le_iff₀ (show 0 < 2*a.re by positivity)).mp hsch
  have hmul := mul_le_mul_of_nonneg_right hh hr.le
  convert hmul using 1
  field_simp <;> rfl

/-- Uniform bounded derivative on a narrower left strip, derived from
the linear real-part bound and Schwarz on radius Re(z)/2. -/
theorem bounded_deriv_at_end {f:ℂ→ℂ} {h C:ℝ} (hh:0<h) (hC:0<C)
    (hf:DifferentiableOn ℂ f (verticalStrip h))
    (hpos:∀z∈verticalStrip h,0<(f z).re)
    (hlin:∀z∈verticalStrip (h/2),(f z).re≤C*z.re) :
    ∀z∈verticalStrip (h/2),‖deriv f z‖≤4*C := by
  intro z hz
  have hr : 0<z.re/2 := by linarith [hz.1]
  have hsub : ball z (z.re/2)⊆verticalStrip h := by
    intro w hw
    have hn := mem_ball.mp hw
    rw [dist_eq_norm] at hn
    have hle := Complex.abs_re_le_norm (w-z)
    rw [Complex.sub_re] at hle
    have h' := abs_le.mp hle
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hu := right_half_plane_deriv_bound hr (hf.mono hsub) (fun w hw=>hpos w (hsub hw))
  have hl := hlin z hz
  have hm : ‖deriv f z‖*(z.re/2)≤4*C*(z.re/2) := by linarith
  exact le_of_mul_le_mul_right hm hr

end GeneralMultibrot.AnalyticStripReflectionBound
