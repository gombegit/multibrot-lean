/- Exact finite deck shift of a returned internal radial channel.
Both endpoint lifts are literal lifts of the same full sector;
the true degree of the physical return bounds the discrepancy. -/
module
public import GeneralMultibrot.ActualOrdinaryUniformLowReturn
public import GeneralMultibrot.ActualOrdinaryAccessSectorLift
public import GeneralMultibrot.TauCeti.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualOrdinaryAccessCommonLog
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_ring_same_projection_limit_shift {U K:Set ℂ}
    (A:RingCoordinates U K)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {ι:Type*}{l:Filter ι}[NeBot l]{u v:ι→ℂ}{x y:ℝ}
    (hu:Tendsto u l (𝓝[S A.h] (x:ℂ)))(hv:Tendsto v l (𝓝[S A.h] (y:ℂ)))
    (hP:∀ᶠ t in l,A.P (v t)=A.P (u t)):
    ∃m:ℤ,y=x+m∧∀ᶠ t in l,v t=u t+m:=by
  have he:R.axisPhase x=R.axisPhase y:=tendsto_nhds_unique
    ((actual_reflected_general_phase R x).comp hu)
    (((actual_reflected_general_phase R y).comp hv).congr' (hP.mono fun _ ht=>congrArg A.theta ht))
  obtain ⟨m,hm⟩:=R.axisPhase_fibers.1 he
  have hT:Tendsto (fun t=>v t-u t) l (𝓝 ((y:ℂ)-x)):=
    (hv.mono_right nhdsWithin_le_nhds).sub (hu.mono_right nhdsWithin_le_nhds)
  have hM:Tendsto (fun t=>v t-u t) l (𝓝 (m:ℂ)):=by convert hT using 1;rw[hm];push_cast;ring
  have hClose:=hM.eventually (ball_mem_nhds (m:ℂ) one_pos)
  refine ⟨m,hm,?_⟩
  filter_upwards[hu.eventually self_mem_nhdsWithin,hv.eventually self_mem_nhdsWithin,hP,hClose] with t ht htv htP hD
  obtain ⟨k,hk⟩:=A.fibers _ ht _ htv htP.symm
  rw[hk,add_sub_cancel_left] at hD
  have heq:k=m:=TauCeti.eq_of_dist_intCast_lt_one hD
  rw[hk,heq]

theorem actual_ordinary_return_endpoint_shift {d:ℕ}{U K:Set ℂ}
    (A:RingCoordinates U K)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    {ε:ℝ}(hε:0<ε)(hεh:ε≤A.h)
    {g:ℝ→ℝ}(hgm:StrictMono g)(hgp:∀x,g (x+1)=g x+(d:ℝ))
    {T F:ℂ→ℂ}(hTd:DifferentiableOn ℂ T (S ε))(hTm:MapsTo T (S ε) (S A.h))
    (hTe:∀z∈S ε,A.P (T z)=F (A.P z))
    (hTp:∀z∈S ε,T (z+1)=T z+(d:ℂ))
    (hLim:∀x:ℝ,Tendsto T (𝓝[S A.h] (x:ℂ)) (𝓝[S A.h] (g x:ℂ)))
    {x y:ℝ}(hyx:y≤x)(hxy:x≤y+1)
    {γ δ γ':ℝ→ℂ}
    (hγ:Tendsto γ (𝓝[>]0) (𝓝[S A.h] (x:ℂ)))
    (hδ:Tendsto δ (𝓝[>]0) (𝓝[S A.h] (y:ℂ)))
    (hγ':Tendsto γ' (𝓝[>]0) (𝓝[S A.h] (x:ℂ)))
    (hFγ:∀ᶠ t in 𝓝[>]0,F (A.P (γ t))=A.P (γ' t))
    (hFδ:∀ᶠ t in 𝓝[>]0,F (A.P (δ t))=A.P (γ' t)):
    ∃j:ℤ,-(d:ℤ)≤j∧j≤0∧∃T₀:ℂ→ℂ,
      DifferentiableOn ℂ T₀ (S ε)∧MapsTo T₀ (S ε) (S A.h)∧
      (∀z∈S ε,A.P (T₀ z)=F (A.P z))∧
      (∀z∈S ε,T₀ (z+1)=T₀ z+(d:ℂ))∧
      (∀ᶠ t in 𝓝[>]0,T₀ (γ t)=γ' t)∧
      ∀ᶠ t in 𝓝[>]0,T₀ (δ t)=γ' t+j:=by
  have hS {v:ℝ→ℂ}{z:ℝ}(hv:Tendsto v (𝓝[>]0) (𝓝[S A.h] (z:ℂ))):
      ∀ᶠ t in 𝓝[>]0,v t∈S ε:=by
    have hi:Tendsto (fun t=>(v t).im) (𝓝[>]0) (𝓝 0):=by
      simpa [Function.comp_def] using continuous_im.continuousAt.tendsto.comp (hv.mono_right nhdsWithin_le_nhds)
    filter_upwards[hv.eventually self_mem_nhdsWithin,hi.eventually (Iio_mem_nhds hε)] with t ht hi
    exact ⟨ht.1,hi⟩
  have hγT:∀ᶠ t in 𝓝[>]0,A.P (T (γ t))=A.P (γ' t):=by
    filter_upwards[hS hγ,hFγ] with t ht hF
    rw[hTe _ ht,hF]
  have hδT:∀ᶠ t in 𝓝[>]0,A.P (T (δ t))=A.P (γ' t):=by
    filter_upwards[hS hδ,hFδ] with t ht hF
    rw[hTe _ ht,hF]
  obtain ⟨m,hm,hmE⟩:=actual_ring_same_projection_limit_shift A R hγ' ((hLim x).comp hγ) hγT
  obtain ⟨n,hn,hnE⟩:=actual_ring_same_projection_limit_shift A R hγ' ((hLim y).comp hδ) hδT
  let j:=n-m
  have hjLo:-(d:ℤ)≤j:=by
    have H:=hgm.monotone hxy
    rw[hgp,hm,hn] at H
    have H':-(d:ℝ)≤(n:ℝ)-m:=by linarith
    change -(d:ℤ)≤n-m
    exact_mod_cast H'
  have hjHi:j≤0:=by
    have H:=hgm.monotone hyx
    rw[hm,hn] at H
    have H':(n:ℝ)-m≤0:=by linarith
    change n-m≤0
    exact_mod_cast H'
  let T₀:ℂ→ℂ:=fun z=>T z-(m:ℂ)
  refine ⟨j,hjLo,hjHi,T₀,hTd.sub_const _,fun z hz=>?_,?_,?_,?_,?_⟩
  · simpa[T₀,sub_eq_add_neg] using add_mem (hTm hz) (-m)
  · intro z hz
    change A.P (T z-(m:ℂ))=F (A.P z)
    rw[sub_eq_add_neg,show -(m:ℂ)=((-m:ℤ):ℂ) by simp,A.chart.af.per (hTm hz) (-m),hTe _ hz]
  · intro z hz
    dsimp[T₀];rw[hTp _ hz];ring
  · exact hmE.mono (fun t ht=>by change T (γ t)=γ' t+m at ht;dsimp[T₀];rw[ht];ring)
  · exact hnE.mono (fun t ht=>by change T (δ t)=γ' t+n at ht;dsimp[T₀,j];rw[ht];push_cast;ring)

end GeneralMultibrot.ActualNormalizedFilledEnd
