/-
True inner boundary transition from a physical analytic contour
obtained as an interior level of another actual canonical ring.
The physical collar and uniform limit are derived, not postulated.
Reflection then gives exact positive angular parametrization.
-/
module
public import GeneralMultibrot.ActualAnalyticRingBand
public import GeneralMultibrot.ActualAnnularAnalyticLift
public import GeneralMultibrot.ActualJordanAnnularUpperEnd

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.BoundedLocalBranches
open GeneralMultibrot.AnnularMarking GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.ActualAnnularAnalyticLift GeneralMultibrot.AnalyticStripBoundaryMarking
open GeneralMultibrot.AnalyticStripReflectionBound
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualAnalyticRingLevel
open GeneralMultibrot.ActualPhysicalAnnularWidth GeneralMultibrot.ActualAnnularMarkedInclusion
namespace GeneralMultibrot.ActualLevelInnerReflected
set_option maxHeartbeats 6000000

/-- Uniform radial approach for an actual continuous periodic
function, by reduction to a compact fundamental rectangle. -/
theorem uniform_periodic_axis_limit {Y:Type*} [PseudoMetricSpace Y]
    {b:ℝ} (hb:0<b) {F:ℂ→Y} {v:Y}
    (hc:ContinuousOn F (stripBand (-b) b))
    (hp:∀z∈stripBand (-b) b,∀n:ℤ,F (z+(n:ℂ)*I)=F z)
    (h0:∀t:ℝ,F ((t:ℂ)*I)=v):
    ∀ε>0,∃δ>0,∀z∈verticalStrip b,z.re<δ→dist (F z) v<ε:=by
  intro ε hε
  let Q: Set ℂ := (fun t:ℝ×ℝ=>(t.1:ℂ)+(t.2:ℂ)*I) '' (Icc (0:ℝ) (b/2)×ˢIcc (0:ℝ) 1)
  have hQc:IsCompact Q:=(isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hQB:Q⊆stripBand (-b) b:=by
    rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    change -b<((x:ℂ)+(y:ℂ)*I).re∧((x:ℂ)+(y:ℂ)*I).re<b
    simpa using And.intro (show -b<x by linarith [hx.1]) (show x<b by linarith [hx.2])
  obtain ⟨δ,hδ,hδu⟩:=Metric.uniformContinuousOn_iff.1 (hQc.uniformContinuousOn_of_continuous (hc.mono hQB)) ε hε
  refine ⟨min δ (b/2),lt_min hδ (by positivity),?_⟩
  intro z hz hzt
  let t:=z.im-(⌊z.im⌋:ℝ)
  let n:ℤ:= -⌊z.im⌋
  have ht:t∈Icc (0:ℝ) 1:=by
    change 0≤z.im-(⌊z.im⌋:ℝ)∧z.im-(⌊z.im⌋:ℝ)≤1
    constructor <;> linarith [Int.floor_le z.im,Int.lt_floor_add_one z.im]
  have h0z:z.re∈Icc (0:ℝ) (b/2):=⟨hz.1.le,(hzt.trans_le (min_le_right _ _)).le⟩
  let w:ℂ:=(z.re:ℂ)+(t:ℂ)*I
  let w0:ℂ:=(t:ℂ)*I
  have hw: w∈Q:=⟨(z.re,t),⟨h0z,ht⟩,rfl⟩
  have hw0:w0∈Q:=⟨(0,t),⟨⟨le_rfl,by positivity⟩,ht⟩,by simp [w0]⟩
  have he:w=z+(n:ℂ)*I:=by apply Complex.ext <;> simp [w,n,t,sub_eq_add_neg]
  have hd:dist w w0<δ:=by
    rw [dist_eq_norm,show w-w0=(z.re:ℂ) by simp [w,w0]]
    simpa [Real.norm_eq_abs,abs_of_pos hz.1] using hzt.trans_le (min_le_left _ _)
  have hzB:z∈stripBand (-b) b:=⟨by linarith [hz.1],hz.2⟩
  simpa [he,hp z hzB n,show F w0=v from h0 t] using hδu w hw w0 hw0 hd

/-- True reflected transition at an analytic level hole. The target
annulus is arbitrary; the inner hole is physically an interior
level of a second actual ring. No boundary extension of the target
chart itself was assumed. -/
theorem actual_inner_level_reflection {U K U0 K0:Set ℂ} (hU:IsOpen U)
    (hK:IsCompact K) (C:RingCoordinates U K) (M:MarkedRingHeight C)
    (hU0:IsOpen U0) (hK0:IsCompact K0) (hKn:K0.Nonempty)
    (D:RingCoordinates U0 K0) (N:MarkedRingHeight D) {s:ℝ}
    (hs:0<s) (hs1:s<1) (hExact:K={z:ℂ|N.u z≤s}) :
    let R:ℂ→ℂ:=fun z=>C.P (I*z)
    let E:ℂ→ℂ:=fun z=>D.P (I*(z+((s*D.h:ℝ):ℂ)))
    ∃b>0,∃T:ℂ→ℂ,Continuous T∧DifferentiableOn ℂ T (stripBand (-b) b)∧
      InjOn T (stripBand (-b) b)∧DifferentiableOn ℂ E (stripBand (-b) b)∧
      MapsTo T (verticalStrip b) (verticalStrip C.h)∧
      (∀z∈verticalStrip b,R (T z)=E z)∧
      (∀t:ℝ,T ((t:ℂ)*I)=(((T ((t:ℂ)*I)).im:ℝ):ℂ)*I)∧
      (∀t:ℝ,T (((t+1:ℝ):ℂ)*I)=T ((t:ℂ)*I)+I)∧
      StrictMono (fun t:ℝ=>(T ((t:ℂ)*I)).im)∧
      (∀t:ℝ,∃a>0,HasDerivAt (fun v:ℝ=>(T ((v:ℂ)*I)).im) a t)∧
      (∀z∈stripBand (-b) 0,(T z).re<0):=by
  let R:ℂ→ℂ:=fun z=>C.P (I*z)
  let D0:ℂ→ℂ:=fun z=>D.P (I*z)
  let Sh:ℂ→ℂ:=fun z=>z+((s*D.h:ℝ):ℂ)
  let E:ℂ→ℂ:=D0∘Sh
  let h:=D.h
  have hh:0<h:=D.chart.af.h_pos
  let b0:ℝ:=min (s*h/2) ((1-s)*h/2)
  have hb0:0<b0:=lt_min (by positivity) (by positivity)
  have hSh:MapsTo Sh (stripBand (-b0) b0) (verticalStrip h):=by
    intro z hz
    change 0<z.re+s*h∧z.re+s*h<h
    have h1:=min_le_left (s*h/2) ((1-s)*h/2)
    have h2:=min_le_right (s*h/2) ((1-s)*h/2)
    constructor <;> nlinarith [hz.1,hz.2,mul_pos hs hh,mul_pos (sub_pos.mpr hs1) hh]
  obtain ⟨A,hAf⟩:=canonical_vertical_chart C hU hK
  obtain ⟨B,hBf⟩:=canonical_vertical_chart D hU0 hK0
  have hEd:DifferentiableOn ℂ E (stripBand (-b0) b0):=B.holo.comp (by dsimp [Sh];fun_prop) hSh
  have hEp(z:ℂ)(hz:z∈stripBand (-b0) b0)(n:ℤ):E (z+(n:ℂ)*I)=E z:=by
    change D0 (Sh (z+(n:ℂ)*I))=D0 (Sh z)
    rw [show Sh (z+(n:ℂ)*I)=Sh z+(n:ℂ)*I by dsimp [Sh];ring]
    exact GeneralMultibrot.AnnularCollarCover.strip_period_int B.period (hSh hz) n
  have hEn(z:ℂ)(hz:z∈stripBand (-b0) b0):N.u (E z)=(z.re+s*h)/h:=by
    change N.u (D.P (I*Sh z))=_
    rw [N.strip _ (rotate_to_horizontal (hSh hz))]
    simp [Sh,h,mul_im]
  have hE0(t:ℝ):M.u (E ((t:ℂ)*I))=0:=by
    apply M.low
    rw [hExact]
    change N.u (E ((t:ℂ)*I))≤s
    rw [hEn _ (show (t:ℂ)*I∈stripBand (-b0) b0 from ⟨by simp;linarith,by simp;linarith⟩)]
    simpa [hh.ne']
  have hUni:=uniform_periodic_axis_limit hb0 (M.cont.continuousOn.comp hEd.continuousOn (mapsTo_univ _ _))
    (fun z hz n=>by rw [Function.comp_apply,Function.comp_apply,hEp z hz n]) hE0
  obtain ⟨δ,hδ,hNear⟩:=hUni 1 one_pos
  let b:ℝ:=min (b0/2) (δ/2)
  have hb:0<b:=lt_min (by positivity) (by positivity)
  have hbb:b≤b0:= (min_le_left _ _).trans (by linarith)
  have hBsub:verticalStrip b⊆stripBand (-b0) b0:=fun z hz=>⟨by linarith [hz.1],hz.2.trans_le hbb⟩
  have hVs:verticalStrip b⊆verticalStrip b0:=fun z hz=>⟨hz.1,hz.2.trans_le hbb⟩
  have hEm:MapsTo E (verticalStrip b) (U\K):=by
    intro z hz
    refine ⟨?_,?_⟩
    · by_contra hzOut
      have he:=hNear _ (hVs hz) (hz.2.trans_le ((min_le_right _ _).trans (by linarith)))
      change dist (M.u (E z)) 0<1 at he
      rw [M.high _ hzOut] at he
      norm_num at he
    · intro hzK
      rw [hExact] at hzK
      change N.u (E z)≤s at hzK
      rw [hEn _ (hBsub hz)] at hzK
      have hle: z.re+s*h≤s*h:=(div_le_iff₀ hh).1 hzK
      linarith [hz.1]
  have hEf(z:ℂ)(hz:z∈verticalStrip b)(w:ℂ)(hw:w∈verticalStrip b)(he:E z=E w):∃n:ℤ,w=z+(n:ℂ)*I:=by
    obtain ⟨n,hn⟩:=hBf (Sh z) (hSh (hBsub hz)) (Sh w) (hSh (hBsub hw)) he
    refine ⟨n,?_⟩;dsimp [Sh] at hn;linear_combination hn
  have hRs:∀y∈U\K,∃z∈verticalStrip C.h,R z=y:=by
    intro y hy
    obtain ⟨z,hz,he⟩:=C.chart.af.surj y hy
    refine ⟨-I*z,rotate_to_vertical hz,?_⟩
    change C.P (I*(-I*z))=y
    rw [show I*(-I*z)=z by linear_combination (-z)*I_sq,he]
  obtain ⟨q,hq⟩:=hKn
  have hqK:q∈K:=by rw [hExact];change N.u q≤s;rw [N.low _ hq];exact hs.le
  have hRq(z:ℂ)(hz:z∈verticalStrip C.h):R z≠q:=by
    intro he
    have hn:R z∉K:=(A.maps hz).2
    exact hn (he.symm ▸ hqK)
  let z0:ℂ:=((b/2:ℝ):ℂ)
  have hz0:z0∈verticalStrip b:=by change 0<b/2∧b/2<b;constructor <;> linarith
  obtain ⟨L,hL⟩:=explicit_canonical_vertical_winding D hq (hSh (hBsub hz0))
  have hLW:WindingWitness (fun t:ℝ=>E (z0+(t:ℂ)*I)) q 1 L:=by
    have he:(fun t:ℝ=>E (z0+(t:ℂ)*I))=(fun t:ℝ=>D0 (Sh z0+(t:ℂ)*I)):=by funext t;dsimp [E,Sh];congr 1;ring
    rw [he];exact hL
  obtain ⟨T,hTd,hTi,hTm,hTE,hTp⟩:=actual_marked_annular_lift A hRs hAf hRq
    (fun z hz=>explicit_canonical_vertical_winding C hqK hz) (hEd.mono hBsub) hEm
    (fun z hz=>by simpa using hEp z (hBsub hz) 1) hEf hz0 hLW
  have hTc(z:ℂ)(hz:z∈verticalStrip b):M.u (E z)=(T z).re/C.h:=by
    rw [←hTE z hz]
    change M.u (C.P (I*T z))=_
    rw [M.strip _ (rotate_to_horizontal (hTm hz))]
    simp [mul_im]
  have hTlow:∀ε>0,∃δ>0,∀z∈verticalStrip b,z.re<δ→(T z).re<ε:=by
    intro ε hε
    have hhC:=C.chart.af.h_pos
    obtain ⟨δ,hδ,hU⟩:=hUni (ε/C.h) (div_pos hε hhC)
    refine ⟨δ,hδ,fun z hz hzt=>?_⟩
    have hu:=hU z (hVs hz) hzt
    change dist (M.u (E z)) 0<ε/C.h at hu
    rw [hTc z hz,Real.dist_eq,sub_zero,abs_of_pos (div_pos (hTm hz).1 hhC)] at hu
    exact (div_lt_div_iff_of_pos_right hhC).1 hu
  obtain ⟨F,hFc,hFd,hFT,hFi,hF0,hFp,hFm,hFder,hFneg⟩:=actual_angular_lift hb hTd hTp
    (fun z hz=>(hTm hz).1) hTlow hTi
  have hsmall:verticalStrip (b/2)⊆verticalStrip b:=fun z hz=>⟨hz.1,hz.2.trans_le (by linarith)⟩
  refine ⟨b/2,by positivity,F,hFc,?_,?_,?_,?_,?_,hF0,hFp,hFm,hFder,?_⟩
  · simpa [neg_div] using hFd
  · simpa [neg_div] using hFi
  · apply hEd.mono
    intro z hz
    exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  · intro z hz;rw [hFT hz];exact hTm (hsmall hz)
  · intro z hz;rw [hFT hz];exact hTE z (hsmall hz)
  · simpa [neg_div] using hFneg

end GeneralMultibrot.ActualLevelInnerReflected
