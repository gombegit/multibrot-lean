/- Actual marked topological end transfer after hybrid conjugacy.
The complete ordinary exterior logarithm pins one common real
axis coordinate; the low physical covering lift then extends to
every finite lower mark, preserving exact real turn and order.
The lift is continuous, not asserted holomorphic: analytic widths
stay on the original sewn surface. -/
module
public import GeneralMultibrot.ActualALLogAxisOrder
public import GeneralMultibrot.ActualALLowEndTopologicalLift
public import GeneralMultibrot.CanonicalPeripheralInverseEnd
public import GeneralMultibrot.CanonicalOrdinaryCircleIntervals
public import GeneralMultibrot.CanonicalActualCoarsePrefixMark
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph

@[expose] public section
open Set Filter Topology Complex Function
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualALHybridCircleExtension GeneralMultibrot.ActualALLogAxisOrder
open GeneralMultibrot.ActualALLowEndTopologicalLift GeneralMultibrot.CanonicalWinding
noncomputable section
namespace GeneralMultibrot.ActualALTopologicalEndTransport
set_option maxHeartbeats 3300000

structure TopologicalEndTransport (P Q J:ℂ→ℂ)(h k:ℝ) where
  T:ℂ→ℂ
  b:ℝ→ℝ
  cont:ContinuousOn T (S h)
  maps:MapsTo T (S h) (S k)
  phys:∀z∈S h,Q (T z)=J (P z)
  period:∀z∈S h,T (z+1)=T z+1
  bc:Continuous b
  bm:StrictMono b
  bs:Surjective b
  bp:∀x,b (x+1)=b x+1
  low:∀x:ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ))

theorem actual_reflected_ordinary_log_limit {θ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd θ P h)(x:ℝ):
    Tendsto R.l (𝓝[S h] (x:ℂ)) (𝓝 ((R.b x:ℂ)*I)):=by
  rw[←R.ax x]
  apply (R.Lc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((isOpen_lt continuous_im continuous_const).mem_nhds (by simpa using R.ρpos))] with z hz hzρ
  exact R.Le ⟨hz.1,hzρ⟩

theorem actual_marked_topological_end_transport {X Y:Set ℂ}{N N':Filter ℂ}
    {θ ξ P Q F G G':ℂ→ℂ}{h k:ℝ}(hY:IsOpen Y)
    (A:UniversalEnd X N θ P h)(B:UniversalEnd Y N' ξ Q k)
    (R:ReflectedOrdinaryEnd θ P h)(S₀:ReflectedOrdinaryEnd ξ Q k)
    (Fc:ContinuousOn F X)(Fm:MapsTo F X Y)
    (hEnd:∀O∈N',∃δ>0,∀z∈S h,z.im<δ→F (P z)∈O)
    (hOrd:∀z∈S h,ξ (F (P z))=G (θ (P z)))
    (C:OrdinaryCircleTransport G G')
    {L:ℂ→ℂ}(hL:Continuous L)
    (hGz:∀z:ℂ,0<z.re→exp (L z)=G (exp z))
    (hAxis:∀y:ℝ,exp (L ((y:ℂ)*I))=C.b (exp ((y:ℂ)*I))∧(L ((y:ℂ)*I)).re=0)
    (hPer:∀z:ℂ,L (z+2*Real.pi*I)=L z+2*Real.pi*I):
    ∃T:TopologicalEndTransport P Q F h k,∀x:ℝ,
      S₀.axisPhase (T.b x)=C.b (R.axisPhase x):=by
  obtain ⟨e,T,Tc,Tm,Te,Tp,Tlow⟩:=actual_low_end_topological_lift A B hY Fc Fm hEnd
  let z₀:ℂ:=(h/2:ℝ)*I
  have hz₀:z₀∈S h:=by simp[z₀,S,A.af.h_pos]
  have hExp(z:ℂ)(hz:z∈S h):exp (S₀.l (T z))=exp (L (R.l z)):=by
    rw[S₀.le _ (Tm hz),Te z hz,hOrd z hz,hGz _ (R.lpos z hz),R.le z hz]
  let c:=S₀.l (T z₀)-L (R.l z₀)
  have hcE:exp c=1:=by rw[show exp c=exp (S₀.l (T z₀))/exp (L (R.l z₀)) by unfold c;rw[exp_sub],hExp z₀ hz₀,div_self (exp_ne_zero _)]
  have hcR:c.re=0:=by rw[←Real.exp_eq_one_iff,←norm_exp,hcE,norm_one]
  have hLog(z:ℂ)(hz:z∈S h):S₀.l (T z)=L (R.l z)+c:=by
    have he:=log_unique (S:=S h) (GeneralMultibrot.CanonicalStripAutomorphism.convex_S h).isPreconnected
      (S₀.ld.continuousOn.comp Tc Tm) (hL.comp_continuousOn R.ld.continuousOn) hExp hz₀ hz
    change S₀.l (T z)-S₀.l (T z₀)=L (R.l z)-L (R.l z₀) at he
    dsimp[c];linear_combination he
  let f:ℝ→ℝ:=fun x=>(L ((x:ℂ)*I)+c).im
  obtain ⟨hfc,hfm,hfp⟩:=actual_log_axis_order C hL hAxis hPer hcR hcE
  have hReal(x:ℝ):(L ((x:ℂ)*I)+c).re=0:=by simp[(hAxis x).2,hcR]
  let a:ℝ→ℝ:=fun x=>-S₀.b x/(2*Real.pi)
  have hac:Continuous a:=S₀.bc.neg.div_const _
  have ham:StrictMono a:=fun x y hxy=>div_lt_div_of_pos_right (neg_lt_neg (S₀.ba hxy)) (by positivity)
  have hap:∀x,a (x+1)=a x+1:=by
    intro x;dsimp[a];rw[S₀.bp];field_simp [Real.pi_ne_zero];ring
  have has:=actual_periodic_real_cover_surjective (e:=1) (by norm_num) hac (by simpa using hap)
  have hNegS:Surjective (fun x=>-S₀.b x):=by
    intro t
    obtain ⟨x,hx⟩:=has (t/(2*Real.pi))
    refine ⟨x,?_⟩
    change -S₀.b x=t
    exact (div_left_inj' (by positivity:2*Real.pi≠0)).mp hx
  let bIso:ℝ≃oℝ:=OrderIso.ofBijective (fun x=>-S₀.b x) ⟨fun x y he=>S₀.ba.injective (neg_injective he),hNegS⟩
    (fun x y=>((show StrictMono (fun x=>-S₀.b x) from fun x y hx=>neg_lt_neg (S₀.ba hx)).le_iff_le))
  let b:ℝ→ℝ:=fun x=>bIso.symm (-f (R.b x))
  have hbc:Continuous b:=bIso.symm.continuous.comp ((hfc.comp R.bc).neg)
  have hbm:StrictMono b:=fun x y hxy=>bIso.symm.strictMono (neg_lt_neg (hfm (R.ba hxy)))
  have hbEq(x:ℝ):S₀.b (b x)=f (R.b x):=by
    have he:bIso (b x)=-f (R.b x):=bIso.apply_symm_apply _
    change -S₀.b (b x)=-f (R.b x) at he;linarith
  have hbp:∀x,b (x+1)=b x+1:=by
    intro x
    have he:=hfp (R.b x-2*Real.pi)
    rw[show R.b x-2*Real.pi+2*Real.pi=R.b x by ring] at he
    apply S₀.ba.injective
    rw[hbEq,S₀.bp,hbEq,R.bp];linarith
  have hbs:Surjective b:=actual_periodic_real_cover_surjective (e:=1) (by norm_num) hbc (by simpa using hbp)
  have hRadOrd(x:ℝ):Tendsto (S₀.l∘T) (𝓝[S h] (x:ℂ)) (𝓝 ((S₀.b (b x):ℂ)*I)):=by
    have hM:Tendsto (fun z=>L (R.l z)+c) (𝓝[S h] (x:ℂ)) (𝓝 (L ((R.b x:ℂ)*I)+c)):=
      ((hL.continuousAt.tendsto.comp (actual_reflected_ordinary_log_limit R x))).add tendsto_const_nhds
    have hEq:L ((R.b x:ℂ)*I)+c=(S₀.b (b x):ℂ)*I:=by
      apply Complex.ext
      · simpa using hReal (R.b x)
      · rw[mul_im,ofReal_re,I_im,ofReal_im,zero_mul,add_zero,mul_one,hbEq]
    rw[hEq] at hM
    exact hM.congr' ((show ∀ᶠ z in 𝓝[S h] (x:ℂ),z∈S h from self_mem_nhdsWithin).mono fun z hz=> (hLog z hz).symm)
  let U:=idealBand S₀.ρ
  have hU:IsOpen U:=idealBand_open _
  let C₀:=DifferentiableOn.toOpenPartialHomeomorph S₀.Ld hU S₀.Li
  have heC(z:ℂ):C₀ z=S₀.L z:=DifferentiableOn.toOpenPartialHomeomorph_apply S₀.Ld hU S₀.Li z
  have hbU(x:ℝ):(b x:ℂ)∈U:=by simp [U,idealBand,S₀.ρpos]
  have hLow(x:ℝ):Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ)):=by
    have he:=hRadOrd x
    rw[←S₀.ax] at he
    have hEv:∀ᶠ z in 𝓝[S h] (x:ℂ),T z∈S S₀.ρ:=by
      obtain ⟨δ,hδ,hD⟩:=Tlow _ S₀.ρpos
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((isOpen_lt continuous_im continuous_const).mem_nhds (by simpa using hδ))] with z hz hzδ
      exact ⟨(Tm hz).1,hD z hz hzδ⟩
    have ht:Tendsto (S₀.L∘T) (𝓝[S h] (x:ℂ)) (𝓝 (S₀.L (b x))):=
      he.congr' (hEv.mono fun z hz=>(S₀.Le hz).symm)
    have hbC:(b x:ℂ)∈C₀.source:=by simpa[C₀] using hbU x
    have hBC:S₀.L (b x)∈C₀.target:=by rw[←heC];exact C₀.map_source hbC
    have hInv:Tendsto C₀.symm (𝓝 (S₀.L (b x))) (𝓝 (b x:ℂ)):=by
      have hEq:C₀.symm (S₀.L (b x))=(b x:ℂ):=by rw[←heC];exact C₀.left_inv hbC
      have he: Tendsto C₀.symm (𝓝 (S₀.L (b x))) (𝓝 (C₀.symm (S₀.L (b x)))):=
        (C₀.continuousOn_symm.continuousAt (C₀.open_target.mem_nhds hBC)).tendsto
      rwa[hEq] at he
    apply (hInv.comp ht).congr'
    filter_upwards [hEv] with z hz
    have htC:T z∈C₀.source:=by
      have htU:T z∈U:=⟨(neg_neg_of_pos S₀.ρpos).trans hz.1,hz.2⟩
      simpa[C₀] using htU
    change C₀.symm (S₀.L (T z))=T z
    rw[←heC];exact C₀.left_inv htC
  have he:e=1:=by
    have h0:= (hLow 0).comp (actual_lower_strip_radial_tendsto A.af.h_pos 0)
    have h1:= (hLow 1).comp (actual_lower_strip_radial_tendsto A.af.h_pos 1)
    have h2:Tendsto (fun t:ℝ=>T ((0:ℂ)+t*I+1)) (𝓝[>] (0:ℝ)) (𝓝 ((b (0:ℝ):ℂ)+(e:ℂ))):=by
      apply (h0.add tendsto_const_nhds).congr'
      filter_upwards [Ioo_mem_nhdsGT A.af.h_pos] with t ht
      exact (Tp _ (by simp[S,ht.1,ht.2])).symm
    have hEq:Tendsto (fun t:ℝ=>T ((0:ℂ)+t*I+1)) (𝓝[>] (0:ℝ)) (𝓝 (b 1:ℂ)):=by
      simpa [Function.comp_def, add_comm,add_left_comm,add_assoc] using h1
    have hReal:=congrArg Complex.re (tendsto_nhds_unique h2 hEq)
    have hb01 : b 1 = b 0 + 1 := by simpa only [zero_add] using hbp 0
    rw[show ((b (0:ℝ):ℂ)+(e:ℂ)).re=b 0+(e:ℝ) by simp,ofReal_re,hb01] at hReal
    exact_mod_cast (show (e:ℝ)=1 by linarith)
  refine ⟨⟨T,b,Tc,Tm,Te,fun z hz=>by rw[Tp z hz,he,Int.cast_one],hbc,hbm,hbs,hbp,hLow⟩,?_⟩
  intro x
  change exp ((S₀.b (b x):ℂ)*I)=C.b (exp ((R.b x:ℂ)*I))
  have hEq:L ((R.b x:ℂ)*I)+c=(S₀.b (b x):ℂ)*I:=by
    apply Complex.ext
    · simpa using hReal (R.b x)
    · rw[mul_im,ofReal_re,I_im,ofReal_im,zero_mul,add_zero,mul_one,hbEq]
  rw[←hEq,exp_add,hcE,mul_one,(hAxis (R.b x)).1]

end GeneralMultibrot.ActualALTopologicalEndTransport
