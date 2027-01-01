/-
Private general-degree Multibrot. Non-injective holomorphic
rectangle comparison, AL-proof §5.1.2 (Kurik pinned 1927e00ddc59,
Apache-2.0). Cauchy's rectangular integral plus dominated convergence,
with no global boundary regularity or injectivity.
-/
module
public import GeneralMultibrot.BoundedCoverWidth
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped Real

namespace GeneralMultibrot.HolomorphicRectangleWidth

def box (A : ℝ) : Set ℂ := Ioo 0 A ×ℂ Ioo 0 1

theorem bx_mem {A x y : ℝ} (hx : x∈Ioo 0 A) (hy : y∈Ioo 0 1) :
    (x:ℂ)+y*I∈box A := by
  change ((x:ℂ)+y*I).re∈Ioo 0 A ∧ ((x:ℂ)+y*I).im∈Ioo 0 1
  simpa using And.intro hx hy

/-- Horizontal cross-sectional difference from Cauchy–Goursat. -/
theorem section_difference {A : ℝ} {G : ℂ→ℂ} (hG : DifferentiableOn ℂ G (box A))
    {x x' a b : ℝ} (hx : x∈Ioo 0 A) (hx' : x'∈Ioo 0 A)
    (ha : a∈Ioo 0 1) (hb : b∈Ioo 0 1) :
    (∫ y in a..b,(G (x'+y*I)).re)-(∫ y in a..b,(G (x+y*I)).re)=
      (∫ y in x..x',(G (y+b*I)).im)-(∫ y in x..x',(G (y+a*I)).im) := by
  have hxs : uIcc x x'⊆Ioo 0 A := ordConnected_Ioo.uIcc_subset hx hx'
  have hys : uIcc a b⊆Ioo 0 1 := ordConnected_Ioo.uIcc_subset ha hb
  have hrect : uIcc x x' ×ℂ uIcc a b⊆box A := fun z hz=>⟨hxs hz.1,hys hz.2⟩
  have hC := integral_boundary_rect_eq_zero_of_differentiableOn G ((x:ℂ)+a*I)
    ((x':ℂ)+b*I) (by simpa using hG.mono hrect)
  simp only [add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,
    sub_self,add_zero,add_im,mul_im,zero_add] at hC
  have hv (s : ℝ) (hs : s∈Ioo 0 A) :
      IntervalIntegrable (fun y : ℝ=>G (s+y*I)) volume a b :=
    ContinuousOn.intervalIntegrable (hG.continuousOn.comp (by fun_prop) fun y hy=>bx_mem hs (hys hy))
  have hh (s : ℝ) (hs : s∈Ioo 0 1) :
      IntervalIntegrable (fun y : ℝ=>G (y+s*I)) volume x x' :=
    ContinuousOn.intervalIntegrable (hG.continuousOn.comp (by fun_prop) fun y hy=>bx_mem (hxs hy) hs)
  have hr (s : ℝ) (hs : s∈Ioo 0 A) : (∫ y in a..b,(G (s+y*I)).re)=(∫ y in a..b,G (s+y*I)).re :=
    Complex.reCLM.intervalIntegral_comp_comm (hv _ hs)
  have hi (s : ℝ) (hs : s∈Ioo 0 1) : (∫ y in x..x',(G (y+s*I)).im)=(∫ y in x..x',G (y+s*I)).im :=
    Complex.imCLM.intervalIntegral_comp_comm (hh _ hs)
  rw [hr _ hx',hr _ hx,hi _ hb,hi _ ha]
  have h := congrArg Complex.im hC
  simp at h
  linarith

/-- The analytic comparison is valid even if G is not injective,
as needed for the non-univalent inclusions of the satellite surfaces. -/
theorem noninjective_holomorphic_width {A B : ℝ} (hA : 0<A) (hB : 0<B)
    {G : ℂ→ℂ} (hG : DifferentiableOn ℂ G (box A))
    (hm : MapsTo G (box A) (box B))
    (h0 : ∀ x∈Ioo 0 A,Tendsto (fun y : ℝ=>(G (x+y*I)).im) (𝓝[>] 0) (𝓝 0))
    (h1 : ∀ x∈Ioo 0 A,Tendsto (fun y : ℝ=>(G (x+y*I)).im) (𝓝[<] 1) (𝓝 1)) :
    A≤B := by
  have key (x x' : ℝ) (hx : x∈Ioo 0 A) (hx' : x'∈Ioo 0 A) (hxx : x<x') :
      x'-x≤B := by
    let l := 𝓝[>] (0:ℝ)
    have hsmall : ∀ᶠ t in l,t∈Ioo (0:ℝ) (1/2) := by
      have hpos : ∀ᶠ t in l,0<t := self_mem_nhdsWithin
      have hhalf : ∀ᶠ t : ℝ in 𝓝 0,t<1/2 := Iio_mem_nhds (by norm_num)
      filter_upwards [hpos,hhalf.filter_mono (show l≤𝓝 0 from nhdsWithin_le_nhds)] with t ht hlt
      exact ⟨ht,hlt⟩
    have ht_l (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) : t∈Ioo (0:ℝ) 1 := ⟨ht.1,by linarith [ht.2]⟩
    have ht_r (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) : 1-t∈Ioo (0:ℝ) 1 := by constructor <;> linarith [ht.1,ht.2]
    have hxsub : uIcc x x'⊆Ioo 0 A := ordConnected_Ioo.uIcc_subset hx hx'
    let F : ℝ→ℝ→ℝ := fun t y=>(G (y+((1-t:ℝ):ℂ)*I)).im-(G (y+t*I)).im
    have hFi (t : ℝ) (ht : t∈Ioo (0:ℝ) (1/2)) :
        IntervalIntegrable (F t) volume x x' := by
      apply ContinuousOn.intervalIntegrable
      change ContinuousOn (fun y : ℝ=>(G (y+((1-t:ℝ):ℂ)*I)).im-(G (y+t*I)).im) (uIcc x x')
      exact (continuous_im.comp_continuousOn
        (hG.continuousOn.comp (by fun_prop) fun y hy=>bx_mem (hxsub hy) (ht_r t ht))).sub
        (continuous_im.comp_continuousOn
        (hG.continuousOn.comp (by fun_prop) fun y hy=>bx_mem (hxsub hy) (ht_l t ht)))
    have hflip : Tendsto (fun t : ℝ=>1-t) l (𝓝[<] (1:ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
      · simpa using (tendsto_const_nhds.sub (show Tendsto id l (𝓝 0) from nhdsWithin_le_nhds))
      · filter_upwards [hsmall] with t ht
        exact show 1-t<1 by linarith [ht.1]
    have hLim : Tendsto (fun t=>∫ y in Ioc x x',F t y) l (𝓝 (x'-x)) := by
      have hM : IsFiniteMeasure (volume.restrict (Ioc x x')) := ⟨by simp [Real.volume_Ioc]⟩
      have hlim' := tendsto_integral_filter_of_dominated_convergence (l:=l)
        (μ:=volume.restrict (Ioc x x')) (F:=F) (f:=fun _=>1) (fun _ : ℝ=>(1:ℝ)) ?_ ?_
        (integrable_const _) ?_
      · simpa [Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hxx.le),max_eq_left (sub_nonneg.mpr hxx.le)] using hlim'
      · filter_upwards [hsmall] with t ht
        exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxx.le).1 (hFi t ht)).aestronglyMeasurable
      · filter_upwards [hsmall] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hyA : y∈Ioo 0 A := hxsub (by rw [uIcc_of_le hxx.le]; exact ⟨hy.1.le,hy.2⟩)
        have hb := (hm (bx_mem hyA (ht_r t ht))).2
        have ha := (hm (bx_mem hyA (ht_l t ht))).2
        change |(G (y+((1-t:ℝ):ℂ)*I)).im-(G (y+t*I)).im|≤1
        exact abs_le.2 ⟨by linarith [hb.1,ha.2],by linarith [hb.2,ha.1]⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
        have hyA : y∈Ioo 0 A := hxsub (by rw [uIcc_of_le hxx.le]; exact ⟨hy.1.le,hy.2⟩)
        have h := ((h1 y hyA).comp hflip).sub (h0 y hyA)
        simpa [F,Function.comp_def] using h
    have hbnd : ∀ᶠ t in l,(∫ y in Ioc x x',F t y)≤B := by
      filter_upwards [hsmall] with t ht
      have htlt : t≤1-t := by linarith [ht.2]
      have hva (a : ℝ) (ha : a∈Ioo 0 A) :
          0≤∫ y in t..1-t,(G (a+y*I)).re ∧
          (∫ y in t..1-t,(G (a+y*I)).re)≤B*(1-2*t) := by
        have hys : uIcc t (1-t)⊆Ioo 0 1 := ordConnected_Ioo.uIcc_subset (ht_l t ht) (ht_r t ht)
        have hi : IntervalIntegrable (fun y : ℝ=>(G (a+y*I)).re) volume t (1-t) :=
          ContinuousOn.intervalIntegrable (continuous_re.comp_continuousOn
            (hG.continuousOn.comp (by fun_prop) fun y hy=>bx_mem ha (hys hy)))
        have hh (y : ℝ) (hy : y∈uIcc t (1-t)) : (G (a+y*I)).re∈Ioo 0 B :=
          (hm (bx_mem ha (hys hy))).1
        constructor
        · simpa using intervalIntegral.integral_mono_on htlt (intervalIntegrable_const (c:=(0:ℝ))) hi
            (fun y hy=>(hh y (by rwa [uIcc_of_le htlt])).1.le)
        · have he := intervalIntegral.integral_mono_on htlt hi (intervalIntegrable_const (c:=B))
            (fun y hy=>(hh y (by rwa [uIcc_of_le htlt])).2.le)
          simp only [intervalIntegral.integral_const,smul_eq_mul] at he
          linarith
      have hdiff := section_difference hG hx hx' (ht_l t ht) (ht_r t ht)
      have hh (s : ℝ) (hs : s∈Ioo 0 1) :
          IntervalIntegrable (fun y : ℝ=>(G (y+s*I)).im) volume x x' :=
        ContinuousOn.intervalIntegrable (continuous_im.comp_continuousOn
          (hG.continuousOn.comp (by fun_prop) fun y hy=>bx_mem (hxsub hy) hs))
      rw [←intervalIntegral.integral_of_le hxx.le]
      change (∫ y in x..x', (G (y+((1-t:ℝ):ℂ)*I)).im-(G (y+t*I)).im)≤B
      rw [intervalIntegral.integral_sub (hh _ (ht_r t ht)) (hh _ (ht_l t ht)),←hdiff]
      linarith [(hva x hx).1,(hva x' hx').2,mul_nonneg hB.le ht.1.le]
    exact le_of_tendsto hLim hbnd
  by_contra! h
  let x := (A-B)/4
  let x' := A-x
  have hx : x∈Ioo 0 A := by dsimp [x];constructor <;> linarith
  have hx' : x'∈Ioo 0 A := by dsimp [x',x];constructor <;> linarith
  have hxx : x<x' := by dsimp [x',x];linarith
  have hkey := key x x' hx hx' hxx
  dsimp [x',x] at hkey
  linarith

end GeneralMultibrot.HolomorphicRectangleWidth
