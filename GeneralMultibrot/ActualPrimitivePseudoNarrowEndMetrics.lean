/- Narrow exact original ideal-width and compact selected-gap metric
proofs. Original postulated source-class stack is not required here. -/
module
public import GeneralMultibrot.CanonicalIntrinsicWidth
public import GeneralMultibrot.CanonicalRectangleCrossing
public import GeneralMultibrot.CanonicalAreaF
public import GeneralMultibrot.CanonicalActualGapMetric
public import GeneralMultibrot.CanonicalActualSelectedGapIntervals
public import GeneralMultibrot.PrimitiveQuantitative
public import GeneralMultibrot.PrimitiveActualEndMetric
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.CanonicalPeriodicGapArea GeneralMultibrot.CanonicalActualGapMetric
open GeneralMultibrot.PrimitiveActualEndMetric
namespace GeneralMultibrot.ActualPrimitivePseudoNarrowIdealWidthUpper
set_option maxHeartbeats 4000000

/-- The full conformal rectangle of the true interval pair has width
at most its normalized ordinary interval length plus two. -/
theorem actual_ideal_rectangle_width_upper {h a b W:ℝ}{Φ Ψ:ℂ→ℂ}
    (q:QU h a b W Φ Ψ)(hh:0<h)(hab:a<b):W≤(b-a)/h+2:=by
  classical
  let D:=Bx W
  let G:ℂ→ℂ:=fun z=>Φ z/(h:ℂ)
  let C:Set ℝ:=Icc (a/h) (b/h)
  have hC:C.Nonempty:=nonempty_Icc.2 (div_le_div_of_nonneg_right hab.le hh.le)
  have hGd:DifferentiableOn ℂ G D:=q.d.div_const _
  have hGi:InjOn G D:=by
    intro z hz w hw he
    have hhC:(h:ℂ)≠0:=by exact_mod_cast hh.ne'
    have he':Φ z=Φ w:=(div_left_inj₀ hhC).1 he
    rw [←q.l z hz,he',q.l w hw]
  have hGm:MapsTo G D (S 1):=by
    intro z hz
    change (Φ z/(h:ℂ)).im∈Ioo 0 1
    rw [Complex.div_ofReal_im]
    exact ⟨div_pos (q.m hz).1 hh,(div_lt_one hh).2 (q.m hz).2⟩
  let E:=D∩{z|infDist (G z).re C≤1}
  have hF:ContinuousOn (fun z=>infDist (G z).re C) D:=
    (continuous_infDist_pt C).comp_continuousOn (continuous_re.comp_continuousOn hGd.continuousOn)
  have hFM:Measurable (D.piecewise (fun z=>infDist (G z).re C) (fun _=>0)):=
    hF.measurable_piecewise continuous_const.continuousOn (isOpen_Bx W).measurableSet
  have hE:MeasurableSet E:=by
    convert (isOpen_Bx W).measurableSet.inter (hFM measurableSet_Iic) using 1
    ext z
    constructor
    · rintro ⟨hz,hw⟩;exact ⟨hz,by simpa [piecewise_eq_of_mem D _ _ hz] using hw⟩
    · rintro ⟨hz,hw⟩;exact ⟨hz,by simpa [piecewise_eq_of_mem D _ _ hz] using hw⟩
  have hEd:E⊆D:=inter_subset_left
  have hLine(s:ℝ)(hs:s∈Ioo 0 W):1≤∫⁻t:ℝ,E.indicator (fun z=>ENNReal.ofReal ‖deriv G z‖) ((s:ℂ)+t*I):=by
    let f:ℝ→ℂ:=fun t=>G ((s:ℂ)+t*I)
    let v:ℝ→ℂ:=fun t=>deriv G ((s:ℂ)+t*I)*I
    let x:ℝ→ℝ:=fun t=>(f t).re
    let y:ℝ→ℝ:=fun t=>(f t).im
    let x':ℝ→ℝ:=fun t=>(v t).re
    let y':ℝ→ℝ:=fun t=>(v t).im
    have hf(t:ℝ)(ht:t∈Ioo 0 1):HasDerivAt f (v t) t:=leaf_deriv (hGd.differentiableAt ((isOpen_Bx W).mem_nhds (CanonicalIdeal.bx_pt hs ht)))
    have hx(t:ℝ)(ht:t∈Ioo 0 1):HasDerivAt x (x' t) t:=reCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht)
    have hy(t:ℝ)(ht:t∈Ioo 0 1):HasDerivAt y (y' t) t:=imCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht)
    have hv:ContinuousOn v (Ioo 0 1):=((hGd.analyticOnNhd (isOpen_Bx W)).deriv.continuousOn.comp (by fun_prop)
      (fun t ht=>CanonicalIdeal.bx_pt hs ht)).mul continuousOn_const
    have hxc:ContinuousOn x' (Ioo 0 1):=continuous_re.comp_continuousOn hv
    have hyc:ContinuousOn y' (Ioo 0 1):=continuous_im.comp_continuousOn hv
    obtain ⟨u,hu⟩:=q.start s hs
    obtain ⟨z,hz,hLim⟩:=q.fin s hs
    have h0:Tendsto y (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa [y,f,G,Complex.div_ofReal_im,Function.comp_def] using (continuous_im.continuousAt.tendsto.comp hu).div_const h
    have h1:Tendsto y (𝓝[<] (1:ℝ)) (𝓝 1):=by
      simpa [y,f,G,Complex.div_ofReal_im,Function.comp_def,hh.ne'] using (continuous_im.continuousAt.tendsto.comp hLim).div_const h
    have hx1:Tendsto x (𝓝[<] (1:ℝ)) (𝓝 (z/h)):=by
      simpa [x,f,G,Complex.div_ofReal_re,Function.comp_def] using (continuous_re.continuousAt.tendsto.comp hLim).div_const h
    have hzC:z/h∈C:=⟨div_le_div_of_nonneg_right hz.1.le hh.le,div_le_div_of_nonneg_right hz.2.le hh.le⟩
    have h2:Tendsto (fun t=>infDist (x t) C) (𝓝[<] (1:ℝ)) (𝓝 0):=by
      simpa [Function.comp_def,infDist_zero_of_mem hzC] using (continuous_infDist_pt C).continuousAt.tendsto.comp hx1
    let A:Set ℝ:=Ioo 0 1∩{t|infDist (x t) C≤1}
    have hA:A=(fun t:ℝ=>(s:ℂ)+t*I) ⁻¹' E:=by
      ext t
      change ((t∈Ioo 0 1)∧infDist (x t) C≤1)↔(((s:ℂ)+t*I)∈D∧infDist (G ((s:ℂ)+t*I)).re C≤1)
      have hB:((s:ℂ)+t*I)∈D↔t∈Ioo 0 1:=by
        change (s:ℂ)+t*I∈Ioo 0 W ×ℂ Ioo 0 1↔t∈Ioo 0 1
        change (((s:ℂ)+t*I).re∈Ioo 0 W∧((s:ℂ)+t*I).im∈Ioo 0 1)↔t∈Ioo 0 1
        simp [hs]
      rw [hB]
    have hAm:MeasurableSet A:=by rw [hA];exact hE.preimage (by fun_prop)
    have hPt(t:ℝ)(ht:t∈A):ENNReal.ofReal (Real.sqrt (x' t^2+y' t^2))=
      E.indicator (fun w=>ENNReal.ofReal ‖deriv G w‖) ((s:ℂ)+t*I):=by
      have hMem:((s:ℂ)+t*I)∈E:=by have ht':t∈(fun t:ℝ=>(s:ℂ)+t*I) ⁻¹' E:=hA ▸ ht;exact ht'
      rw [indicator_of_mem hMem]
      congr 1
      have hNorm:Real.sqrt (x' t^2+y' t^2)=‖v t‖:=by
        rw [Complex.norm_def,Complex.normSq_apply]
        simp [x',y',pow_two]
      rw [hNorm,norm_mul,norm_I,mul_one]
    calc 1≤∫⁻t in A,ENNReal.ofReal (Real.sqrt (x' t^2+y' t^2)):=
        end_length hx hy hxc hyc h0 h1 h2
      _=∫⁻t in A,E.indicator (fun w=>ENNReal.ofReal ‖deriv G w‖) ((s:ℂ)+t*I):=setLIntegral_congr_fun hAm hPt
      _≤_:=setLIntegral_le_lintegral _ _
  have hW:ENNReal.ofReal W≤∫⁻z in E,ENNReal.ofReal ‖deriv G z‖:=by
    rw [←lintegral_indicator hE,lint_prod ((measurable_deriv G).norm.ennreal_ofReal.indicator hE)]
    calc ENNReal.ofReal W=∫⁻s in Ioo 0 W,(1:ℝ≥0∞):=by rw [lintegral_const,one_mul,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]
      _≤∫⁻s in Ioo 0 W,∫⁻t:ℝ,E.indicator (fun z=>ENNReal.ofReal ‖deriv G z‖) ((s:ℂ)+t*I):=
        setLIntegral_mono' measurableSet_Ioo hLine
      _≤_:=setLIntegral_le_lintegral _ _
  have hAreaE:volume E≤ENNReal.ofReal W:=(measure_mono hEd).trans_eq (by change volume (Ioo 0 W ×ℂ Ioo 0 1)=ENNReal.ofReal W;rw [vol_Bx'];simp)
  have hCbound(x:ℝ)(hx:infDist x C≤1):x∈Icc (a/h-1) (b/h+1):=by
    constructor
    · by_contra! hn
      have hl:a/h-x≤ infDist x C:=(le_infDist hC).2 (fun z hz=>by rw [Real.dist_eq,abs_of_nonpos (by linarith [hz.1])];linarith [hz.1])
      linarith
    · by_contra! hn
      have hr:x-b/h≤ infDist x C:=(le_infDist hC).2 (fun z hz=>by rw [Real.dist_eq,abs_of_nonneg (by linarith [hz.2])];linarith [hz.2])
      linarith
  have hAreaG:volume (G '' E)≤ENNReal.ofReal ((b-a)/h+2):=by
    refine (measure_mono (t:=Icc (a/h-1) (b/h+1) ×ℂ Ioo 0 1) (by
      rintro _ ⟨z,hz,rfl⟩;exact ⟨hCbound _ hz.2,hGm hz.1⟩)).trans_eq ?_
    rw [strip_vol measurableSet_Icc,Real.volume_Icc,ENNReal.ofReal_one,mul_one]
    congr 1;ring
  have hFinal:(ENNReal.ofReal W)^2≤ENNReal.ofReal W*ENNReal.ofReal ((b-a)/h+2):=
    (pow_le_pow_left' hW 2).trans ((LA (isOpen_Bx W) hGd hGi hE hEd).trans (mul_le_mul' hAreaE hAreaG))
  have hPos:0≤W*((b-a)/h+2):=mul_nonneg q.pos.le (by linarith [div_pos (sub_pos.2 hab) hh])
  rw [←ENNReal.ofReal_pow q.pos.le,←ENNReal.ofReal_mul q.pos.le,ENNReal.ofReal_le_ofReal_iff hPos] at hFinal
  exact le_of_mul_le_mul_left (by simpa [pow_two] using hFinal) q.pos

/-- Exact canonical trimmed weight upper bound by the true ideal J
length, now available for every actual oriented selected class. -/
theorem actual_canonical_weight_le_ideal {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h)(R:Rec a):a.wid-2≤a.ell:=by
  have h:=actual_ideal_rectangle_width_upper R.q (H.pos _) R.lt
  rw [R.wid] ; rw [Arc.ell,R.J_eq,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.2 R.lt.le)]
  linarith

end GeneralMultibrot.ActualPrimitivePseudoNarrowIdealWidthUpper
namespace GeneralMultibrot.ActualPrimitivePseudoNarrowCompactGapIntervals
set_option maxHeartbeats 2400000

/-- Compact interval choices can spend at most one unit of
NORMALIZED peripheral width. Their reflected translates remain
exactly disjoint, and the true annular residual density retains
its correctly scaled area bound. -/
theorem actual_compact_gap_metric {κ:Type}[Fintype κ]{lo hi X:κ→ℝ}{k:ℝ}(hk:0<k)
    (hlt:∀i,lo i<hi i)(hWeight:∀i,X i≤(hi i-lo i)/k)
    (hDis:∀i j,∀n:ℤ,(i≠j∨n≠0)→Disjoint (Ioo (lo i) (hi i)) (Ioo (lo j+n) (hi j+n))):
    ∃l r:κ→ℝ,(∀i,lo i<l i∧l i<r i∧r i<hi i)∧
      let C:=(·/k) '' Cm (fun i=> -r i) (fun i=> -l i)
      (∀x:ℝ,∀n:ℤ,infDist (x+(1/k)*(n:ℝ)) C≤1↔infDist x C≤1)∧
      (∫⁻w,(density (1/k) {x|infDist x C≤1} w)^2)≤
        ENNReal.ofReal (1/k-(∑i,X i)+2*Fintype.card κ+1):=by
  let m:ℝ:=Fintype.card κ
  have hm:0≤m:=by dsimp [m];positivity
  let b:=k/(4*(m+1))
  have hb:0<b:=div_pos hk (by positivity)
  let δ:κ→ℝ:=fun i=>min ((hi i-lo i)/4) b
  have hδ(i:κ):0<δ i:=lt_min (div_pos (sub_pos.2 (hlt i)) (by norm_num)) hb
  let l:κ→ℝ:=fun i=>lo i+δ i
  let r:κ→ℝ:=fun i=>hi i-δ i
  have hLR(i:κ):lo i<l i∧l i<r i∧r i<hi i:=by
    have h1:=hδ i
    have h2:δ i≤(hi i-lo i)/4:=min_le_left _ _
    have h3:=hlt i
    dsimp [l,r]
    constructor
    · linarith
    constructor <;> linarith
  have hShLaw:∀i j,∀n:ℤ,(i≠j∨n≠0)→Disjoint (Ioo (-r i) (-l i)) (Ioo (-r j+n) (-l j+n)):=by
    intro i j n hDiff
    apply disjoint_left.2
    intro x hx hy
    have hDiff':i≠j∨-n≠0:=hDiff.imp_right (fun h=>neg_ne_zero.2 h)
    have hXi:-x∈Ioo (lo i) (hi i):=⟨by linarith [hx.2,(hLR i).1],by linarith [hx.1,(hLR i).2.2]⟩
    have hXj:-x∈Ioo (lo j+(-n:ℤ)) (hi j+(-n:ℤ)):=by
      push_cast;exact ⟨by linarith [hy.2,(hLR j).1],by linarith [hy.1,(hLR j).2.2]⟩
    exact disjoint_left.1 (hDis i j (-n) hDiff') hXi hXj
  have hDsum:(∑i,δ i)≤m*b:=by
    calc
      (∑i,δ i)≤∑_i:κ,b:=Finset.sum_le_sum (fun i _=>min_le_right _ _)
      _=m*b:=by simp [m,nsmul_eq_mul]
  have hLost:2*(∑i,δ i)≤k:=by
    have h1:2*m*b≤k:=by dsimp [b];rw [←mul_div_assoc,div_le_iff₀ (by positivity)];nlinarith [mul_nonneg hk.le hm]
    linarith
  have hSum:∑i,X i≤(∑i,((-l i)-(-r i)))/k+1:=by
    calc
      ∑i,X i≤∑i,(hi i-lo i)/k:=Finset.sum_le_sum (fun i _=>hWeight i)
      _=(∑i,((-l i)-(-r i)))/k+(2*(∑i,δ i))/k:=by
        rw [←Finset.sum_div,←add_div]
        congr 1
        rw [Finset.mul_sum,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi'
        dsimp [l,r];ring
      _≤_:=add_le_add_right ((div_le_one hk).2 hLost) _
  have hData:=actual_gap_metric_energy (lo:=fun i=> -r i) (hi:=fun i=> -l i)
    (fun i=>neg_lt_neg (hLR i).2.1) hShLaw hk
  refine ⟨l,r,hLR,hData.2.1,hData.2.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  linarith

end GeneralMultibrot.ActualPrimitivePseudoNarrowCompactGapIntervals
