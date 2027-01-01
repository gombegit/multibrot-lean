/-
Exact real Jacobian and complex distortion of the radial/angular strip
interpolation. Uniform distortion follows from the compact fundamental
rectangle and strictly positive boundary derivatives.
-/
module
public import GeneralMultibrot.AnalyticRingInterpolation
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.AnalyticRingInterpolation
open GeneralMultibrot.RigidityBeltrami
noncomputable section
namespace GeneralMultibrot.AnalyticRingInterpolationQC
set_option maxHeartbeats 1000000

/-- The actual complex Wirtinger coefficients for the strip
interpolation in logarithmic coordinates. -/
theorem mixStrip_wirtinger {b h:ℝ} {A B:ℝ→ℝ} {z:ℂ}
    {α β:ℝ} (hA:HasDerivAt A α z.im) (hB:HasDerivAt B β z.im) :
    let x := z.re/b
    let C := (1-x)*α+x*β
    let D := (B z.im-A z.im)/b
    DifferentiableAt ℝ (mixStrip b h A B) z ∧
      dz (mixStrip b h A B) z=(((h/b+C:ℝ):ℂ)+(D:ℂ)*I)/2 ∧
      dzbar (mixStrip b h A B) z=(((h/b-C:ℝ):ℂ)+(D:ℂ)*I)/2 := by
  dsimp only
  let H := mixStrip b h A B
  let x := z.re/b
  let C := (1-x)*α+x*β
  let D := (B z.im-A z.im)/b
  have hX : DifferentiableAt ℝ (fun w:ℂ=>w.re/b) z := by
    have hre : DifferentiableAt ℝ (fun w:ℂ=>w.re) z := Complex.reCLM.differentiableAt
    simpa only [div_eq_mul_inv] using hre.mul_const b⁻¹
  have hI : DifferentiableAt ℝ (fun w:ℂ=>((1-w.re/b)*A w.im+(w.re/b)*B w.im)) z :=
    (hX.const_sub 1).mul (hA.differentiableAt.comp z Complex.imCLM.differentiableAt) |>.add
      (hX.mul (hB.differentiableAt.comp z Complex.imCLM.differentiableAt))
  have hHd : DifferentiableAt ℝ H z :=
    (Complex.ofRealCLM.differentiableAt.comp z (hX.const_mul h)).add
      ((Complex.ofRealCLM.differentiableAt.comp z hI).mul_const I)
  have hLine : HasDerivAt (fun t:ℝ=>z+(t:ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=(0:ℝ))).const_add z
  have hLineI : HasDerivAt (fun t:ℝ=>z+(t:ℂ)*I) I 0 := by
    simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=(0:ℝ))).mul_const I).const_add z
  have hhoriz : HasDerivAt (fun t:ℝ=>H (z+(t:ℂ))) (((h/b:ℝ):ℂ)+(D:ℂ)*I) 0 := by
    have he : (fun t:ℝ=>H (z+(t:ℂ)))=
      (fun t:ℝ=>H z+((t:ℂ)*(((h/b:ℝ):ℂ)+(D:ℂ)*I))) := by
      ext t
      apply Complex.ext <;>
        simp [H,mixAngle,D,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im] <;> ring
    rw [he]
    simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x:=(0:ℝ))).mul_const
      (((h/b:ℝ):ℂ)+(D:ℂ)*I)).const_add (H z)
  have hθ : HasDerivAt (fun t:ℝ=>z.im+t) 1 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_add z.im
  have hA' : HasDerivAt (fun t:ℝ=>A (z.im+t)) α 0 := by
    simpa [Function.comp_def] using HasDerivAt.comp (h₂ := A) (h := fun t:ℝ=>z.im+t) (0:ℝ)
      (by simpa using hA) hθ
  have hB' : HasDerivAt (fun t:ℝ=>B (z.im+t)) β 0 := by
    simpa [Function.comp_def] using HasDerivAt.comp (h₂ := B) (h := fun t:ℝ=>z.im+t) (0:ℝ)
      (by simpa using hB) hθ
  have hmix : HasDerivAt (fun t:ℝ=>mixAngle A B x (z.im+t)) C 0 :=
    (hA'.const_mul (1-x)).add (hB'.const_mul x)
  have hvert : HasDerivAt (fun t:ℝ=>H (z+(t:ℂ)*I)) ((C:ℂ)*I) 0 := by
    have he : (fun t:ℝ=>H (z+(t:ℂ)*I)) =
      (fun t:ℝ=>((h*x:ℝ):ℂ)+(mixAngle A B x (z.im+t):ℂ)*I) := by
      ext t
      simp [H,mixStrip,x]
    rw [he]
    simpa [Function.comp_def] using ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hmix).mul_const I).const_add ((h*x:ℝ):ℂ)
  have hD1 : fderiv ℝ H z 1 = (((h/b:ℝ):ℂ)+(D:ℂ)*I) := by
    have hd := hHd.hasFDerivAt
    have hd' : HasFDerivAt H (fderiv ℝ H z) (z+(0:ℝ)) := by simpa using hd
    have hd'' : HasDerivAt (fun t:ℝ=>H (z+(t:ℂ))) (fderiv ℝ H z 1) 0 :=
      HasFDerivAt.comp_hasDerivAt (l:=H) (f:=fun t:ℝ=>z+(t:ℂ)) (0:ℝ) hd' hLine
    exact hd''.unique hhoriz
  have hDI : fderiv ℝ H z I = (C:ℂ)*I := by
    have hd := hHd.hasFDerivAt
    have hd' : HasFDerivAt H (fderiv ℝ H z) (z+(0:ℝ)*I) := by simpa using hd
    have hd'' : HasDerivAt (fun t:ℝ=>H (z+(t:ℂ)*I)) (fderiv ℝ H z I) 0 :=
      HasFDerivAt.comp_hasDerivAt (l:=H) (f:=fun t:ℝ=>z+(t:ℂ)*I) (0:ℝ) hd' hLineI
    exact hd''.unique hvert
  refine ⟨hHd,?_,?_⟩
  · change (1/2:ℂ)*(fderiv ℝ H z 1-I*fderiv ℝ H z I)=(((h/b+C:ℝ):ℂ)+(D:ℂ)*I)/2
    rw [hD1,hDI]
    apply Complex.ext <;> simp [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,C,D,x] <;> ring
  · change (1/2:ℂ)*(fderiv ℝ H z 1+I*fderiv ℝ H z I)=(((h/b-C:ℝ):ℂ)+(D:ℂ)*I)/2
    rw [hD1,hDI]
    apply Complex.ext <;> simp [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,C,D,x] <;> ring

/-- Strict positivity of the actual real Jacobian, including the
closed strip boundaries. -/
theorem mixStrip_distortion_positive {b h:ℝ} (hb:0<b) (hh:0<h)
    {A B:ℝ→ℝ} {z:ℂ} (hz:z∈closedStripBand 0 b)
    {α β:ℝ} (hα:0<α) (hβ:0<β)
    (hA:HasDerivAt A α z.im) (hB:HasDerivAt B β z.im) :
    ‖dzbar (mixStrip b h A B) z‖ < ‖dz (mixStrip b h A B) z‖ := by
  obtain ⟨_,hd,hdbar⟩ := mixStrip_wirtinger hA hB (b:=b) (h:=h)
  let x := z.re/b
  let C := (1-x)*α+x*β
  let D := (B z.im-A z.im)/b
  have hx : x∈Icc (0:ℝ) 1 := ⟨div_nonneg hz.1 hb.le,(div_le_one hb).mpr hz.2⟩
  have hC : 0<C := by
    by_cases hx0:x=0
    · simpa [C,hx0] using hα
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith [hx.2]) hα.le)
        (mul_pos (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hβ)
  have hdiff : ‖dz (mixStrip b h A B) z‖^2-‖dzbar (mixStrip b h A B) z‖^2=(h/b)*C := by
    rw [hd,hdbar]
    simp only [norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,div_pow,
      Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    simp [x,C,D]
    ring
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by nlinarith [mul_pos (div_pos hh hb) hC])


/-- Smooth globally periodic differential of the strip interpolation. -/
theorem mixStrip_smooth {b h:ℝ} {A B:ℝ→ℝ} (hA:ContDiff ℝ 1 A) (hB:ContDiff ℝ 1 B) :
    ContDiff ℝ 1 (mixStrip b h A B) := by
  have hX : ContDiff ℝ 1 (fun z:ℂ=>z.re/b) := by
    have hr : ContDiff ℝ 1 (fun z:ℂ=>z.re) := Complex.reCLM.contDiff
    simpa only [div_eq_mul_inv] using hr.mul contDiff_const
  have hI : ContDiff ℝ 1 (fun z:ℂ=>(1-z.re/b)*A z.im+(z.re/b)*B z.im) :=
    (contDiff_const.sub hX).mul (hA.comp Complex.imCLM.contDiff) |>.add
      (hX.mul (hB.comp Complex.imCLM.contDiff))
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hX)).add
    ((Complex.ofRealCLM.contDiff.comp hI).mul contDiff_const)

theorem mixStrip_fderiv_period {b h:ℝ} {A B:ℝ→ℝ}
    (hA:ContDiff ℝ 1 A) (hB:ContDiff ℝ 1 B)
    (hAp:∀t:ℝ,A (t+1)=A t+1) (hBp:∀t:ℝ,B (t+1)=B t+1) (z:ℂ) :
    fderiv ℝ (mixStrip b h A B) (z+I)=fderiv ℝ (mixStrip b h A B) z := by
  let H := mixStrip b h A B
  have hd := (mixStrip_smooth (b:=b) (h:=h) hA hB).differentiable (by norm_num)
  have h₁ := ((hd (z+I)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜:=ℝ) z).add_const I)).fderiv
  have h₂ := ((hd z).hasFDerivAt.add_const I).fderiv
  have he : (H ∘ fun w=>w+I)=(fun w=>H w+I) := funext (mixStrip_period hAp hBp)
  change fderiv ℝ (fun w=>H w+I) z = fderiv ℝ H z at h₂
  change fderiv ℝ (H ∘ fun w=>w+I) z =
    (fderiv ℝ H (z+I)).comp (ContinuousLinearMap.id ℝ ℂ) at h₁
  rwa [he,h₂,ContinuousLinearMap.comp_id,eq_comm] at h₁

/-- The exact annular interpolation has one uniform strictly subunit
Beltrami ratio, rather than a separate constant for each radial level. -/
theorem mixStrip_uniform_distortion {b h:ℝ} (hb:0<b) (hh:0<h)
    {A B:ℝ→ℝ} (hA:ContDiff ℝ 1 A) (hB:ContDiff ℝ 1 B)
    (hAp:∀t:ℝ,A (t+1)=A t+1) (hBp:∀t:ℝ,B (t+1)=B t+1)
    (hAd:∀t:ℝ,∃a>0,HasDerivAt A a t) (hBd:∀t:ℝ,∃a>0,HasDerivAt B a t) :
    ∃ k∈Ico (0:ℝ) 1,∀z∈closedStripBand 0 b,
      dz (mixStrip b h A B) z≠0 ∧
      ‖dzbar (mixStrip b h A B) z‖≤k*‖dz (mixStrip b h A B) z‖ := by
  let H := mixStrip b h A B
  have hs := mixStrip_smooth (b:=b) (h:=h) hA hB
  have hpos : ∀z∈closedStripBand 0 b,‖dzbar H z‖<‖dz H z‖ := by
    intro z hz
    obtain ⟨a,ha,hda⟩ := hAd z.im
    obtain ⟨b',hb',hdb⟩ := hBd z.im
    exact mixStrip_distortion_positive hb hh hz ha hb' hda hdb
  have hn : ∀z∈closedStripBand 0 b,dz H z≠0 := by
    intro z hz
    exact norm_pos_iff.mp ((norm_nonneg _).trans_lt (hpos z hz))
  let Q : Set ℂ := (fun t:ℝ×ℝ=>(t.1:ℂ)+(t.2:ℂ)*I) '' (Icc (0:ℝ) b×ˢIcc (0:ℝ) 1)
  have hQc : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hQn : Q.Nonempty := ⟨_,⟨(0,0),⟨⟨le_rfl,hb.le⟩,by simp⟩,rfl⟩⟩
  have hQs : Q⊆closedStripBand 0 b := by
    rintro _ ⟨⟨u,v⟩,ht,rfl⟩
    change 0≤((u:ℂ)+(v:ℂ)*I).re ∧ ((u:ℂ)+(v:ℂ)*I).re≤b
    simpa using ht.1
  let D : ℂ→ℝ := fun z=>‖dzbar H z‖/‖dz H z‖
  have hD0 : Continuous (dz H) := by
    unfold dz
    have hh := hs.continuous_fderiv (by norm_num)
    fun_prop
  have hDb : Continuous (dzbar H) := by
    unfold dzbar
    have hh := hs.continuous_fderiv (by norm_num)
    fun_prop
  have hDc : ContinuousOn D Q := hDb.norm.continuousOn.div hD0.norm.continuousOn
    (fun z hz=>norm_ne_zero_iff.mpr (hn z (hQs hz)))
  obtain ⟨x,hx,hmax⟩ := hQc.exists_isMaxOn hQn hDc
  have hDx : D x<1 := (div_lt_one (norm_pos_iff.mpr (hn x (hQs hx)))).mpr (hpos x (hQs hx))
  have hDper : ∀z∈closedStripBand 0 b,D (z+I)=D z := by
    intro z _
    unfold D dz dzbar H
    rw [mixStrip_fderiv_period hA hB hAp hBp]
  have hDint : ∀z∈closedStripBand 0 b,∀n:ℤ,D (z+(n:ℂ)*I)=D z := by
    intro z hz n
    have hnat : ∀ {w:ℂ},w∈closedStripBand 0 b→∀j:ℕ,D (w+(j:ℂ)*I)=D w := by
      intro w hw j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show w+((j+1:ℕ):ℂ)*I=(w+(j:ℂ)*I)+I by push_cast; ring,
          hDper _ (by change 0≤(w+(j:ℂ)*I).re ∧ (w+(j:ℂ)*I).re≤b; simpa [closedStripBand] using hw),ih]
    cases n with
    | ofNat j => simpa using hnat hz j
    | negSucc j =>
      have hz' : z+(Int.negSucc j:ℂ)*I∈closedStripBand 0 b := by
        change 0≤(z+(Int.negSucc j:ℂ)*I).re ∧ (z+(Int.negSucc j:ℂ)*I).re≤b
        simpa [closedStripBand] using hz
      have he := hnat hz' (j+1)
      rw [show z+(Int.negSucc j:ℂ)*I+((j+1:ℕ):ℂ)*I=z by push_cast; ring] at he
      exact he.symm
  refine ⟨D x,⟨by dsimp [D]; positivity,hDx⟩,?_⟩
  intro z hz
  let n : ℤ := -⌊z.im⌋
  have hzQ : z+(n:ℂ)*I∈Q := by
    refine ⟨(z.re,z.im-(⌊z.im⌋:ℝ)),⟨⟨hz.1,hz.2⟩,?_⟩,?_⟩
    · exact ⟨by linarith [Int.floor_le z.im],by linarith [Int.lt_floor_add_one z.im]⟩
    · apply Complex.ext <;> simp [n,sub_eq_add_neg]
  have hm := hmax hzQ
  change D (z+(n:ℂ)*I)≤D x at hm
  rw [hDint z hz n] at hm
  exact ⟨hn z hz,(div_le_iff₀ (norm_pos_iff.mpr (hn z hz))).mp hm⟩

end GeneralMultibrot.AnalyticRingInterpolationQC
