/- Literal whole-channel lift calibration. The finite degree deck
correction at one true returned boundary ray extends to every
point of the same connected angular rectangle. No branch is chosen
from circular arguments independently of the physical sheet. -/
module
public import GeneralMultibrot.ActualInternalChannelBasedInverse
public import GeneralMultibrot.ActualDLNestedRingLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2300000

theorem actual_internal_channel_whole_sheet_calibration {U K:Set ℂ}
    (A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {d:ℕ}{ε:ℝ}(hε:0<ε)(hεh:ε≤A.h)
    {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    {J R F G T:ℂ→ℂ}
    (hJd:DifferentiableOn ℂ J (S A.h))(hJm:MapsTo J (S A.h) (S h))
    (hJp:∀z∈S A.h,J (z+1)=J z+1)
    (hJP:∀z∈S A.h,R (L.T' (J z))=A.P z)
    (hRd:DifferentiableOn ℂ R (ball 0 1))(hRreg:∀z∈ball (0:ℂ) 1,deriv R z≠0)
    (hFd:Differentiable ℂ F)(hGd:DifferentiableOn ℂ G (ball 0 1))
    (hGm:MapsTo G (ball 0 1) (ball 0 1))(hG0:G 0=0)
    (hBack:∀z∈ball (0:ℂ) 1,F (R (G z))=R z)
    (hTd:DifferentiableOn ℂ T (S ε))(hTm:MapsTo T (S ε) (S A.h))
    (hTe:∀z∈S ε,A.P (T z)=F (A.P z))
    (hTp:∀z∈S ε,T (z+1)=T z+(d:ℂ))
    {g:ℝ→ℝ}(hgm:StrictMono g)(hgp:∀x,g (x+1)=g x+(d:ℝ))
    (hLim:∀x:ℝ,Tendsto T (𝓝[S A.h] (x:ℂ)) (𝓝[S A.h] (g x:ℂ)))
    {x y:ℝ}(hyx:y≤x)(hxy:x≤y+1)
    {γ δ γ':ℝ→ℂ}
    (hγ:Tendsto γ (𝓝[>]0) (𝓝[S A.h] (x:ℂ)))
    (hδ:Tendsto δ (𝓝[>]0) (𝓝[S A.h] (y:ℂ)))
    (hγ':Tendsto γ' (𝓝[>]0) (𝓝[S A.h] (x:ℂ)))
    (hFγ:∀ᶠ t in 𝓝[>]0,F (A.P (γ t))=A.P (γ' t))
    (hFδ:∀ᶠ t in 𝓝[>]0,F (A.P (δ t))=A.P (γ' t))
    (hγ0:Tendsto (fun t=>L.T' (J (γ t))) (𝓝[>]0) (𝓝 0))
    (hγ'0:Tendsto (fun t=>L.T' (J (γ' t))) (𝓝[>]0) (𝓝 0))
    {E:Type*}[TopologicalSpace E]{C:Set E}(hC:IsPreconnected C)
    {u v:E→ℂ}(huc:ContinuousOn u C)(hvc:ContinuousOn v C)
    (hum:MapsTo u C (S A.h))(hvm:MapsTo v C (S A.h))
    (hUV:∀z∈C,F (A.P (u z))=A.P (v z))
    {η:ℝ→E}(hη:∀ᶠ t in 𝓝[>]0,η t∈C∧u (η t)=δ t∧v (η t)=γ' t):
    ∃j:ℤ,-(d:ℤ)≤j∧j≤0∧
      ∀z∈C,G (L.T' (J (v z)+j))=L.T' (J (u z)):=by
  obtain ⟨j,hj,hj0,T₀,Td,Tm,Te,Tp,hTγ,hTδ⟩:=
    actual_ordinary_return_endpoint_shift A RA hε hεh hgm hgp hTd hTm hTe hTp hLim hyx hxy hγ hδ hγ' hFγ hFδ
  let σ:=L.T'∘J
  have hσd:DifferentiableOn ℂ σ (S A.h):=L.diff'.comp hJd hJm
  have hσm:MapsTo σ (S A.h) (ball 0 1):=L.maps'.comp hJm
  have hγS:∀ᶠ t in 𝓝[>]0,γ t∈S ε:=by
    have hi:Tendsto (fun t=>(γ t).im) (𝓝[>]0) (𝓝 0):=by
      simpa[Function.comp_def] using continuous_im.continuousAt.tendsto.comp (hγ.mono_right nhdsWithin_le_nhds)
    filter_upwards[hγ.eventually self_mem_nhdsWithin,hi.eventually (Iio_mem_nhds hε)] with t ht ht'
    exact ⟨ht.1,ht'⟩
  have hδS:∀ᶠ t in 𝓝[>]0,δ t∈S ε:=by
    have hi:Tendsto (fun t=>(δ t).im) (𝓝[>]0) (𝓝 0):=by
      simpa[Function.comp_def] using continuous_im.continuousAt.tendsto.comp (hδ.mono_right nhdsWithin_le_nhds)
    filter_upwards[hδ.eventually self_mem_nhdsWithin,hi.eventually (Iio_mem_nhds hε)] with t ht ht'
    exact ⟨ht.1,ht'⟩
  have hInv:=actual_based_inverse_on_uniform_low_strip A hε hεh hσd hσm hJP
    hRd hRreg hFd hGd hGm hG0 hBack Td Tm Te hγS hγ0 hγ'0 hTγ
  have hJint:=actual_nested_lift_period_int hJp
  have hPin:∀ᶠ t in 𝓝[>]0,G (L.T' (J (γ' t)+j))=σ (δ t):=by
    filter_upwards[hδS,hTδ,hγ'.eventually self_mem_nhdsWithin] with t ht hT ht'
    have H:=hInv _ ht
    rw[hT] at H
    simpa only[σ,Function.comp_apply,hJint _ ht' j] using H
  let P₀:=F∘R
  have hP₀d:DifferentiableOn ℂ P₀ (ball 0 1):=hFd.differentiableOn.comp hRd (mapsTo_univ _ _)
  have hReg:∀z∈ball (0:ℂ) 1,deriv P₀ (G z)≠0:=by
    intro z hz
    have H:=((hP₀d.differentiableAt (isOpen_ball.mem_nhds (hGm hz))).hasDerivAt.comp z
      ((hGd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)).deriv
    have he:(P₀∘G)=ᶠ[𝓝 z]R:=Filter.mem_of_superset (isOpen_ball.mem_nhds hz) hBack
    rw[he.deriv_eq] at H
    intro h;rw[h,zero_mul] at H;exact hRreg _ hz H
  let f:=fun z:E=>L.T' (J (v z)+(j:ℂ))
  have hFmap:MapsTo f C (ball 0 1):=fun z hz=>L.maps' (add_mem (hJm (hvm hz)) j)
  have hFc:ContinuousOn f C:=L.diff'.continuousOn.comp
    ((hJd.continuousOn.comp hvc hvm).add continuousOn_const) (fun z hz=>add_mem (hJm (hvm hz)) j)
  have hPhysical:∀z∈C,P₀ (G (f z))=P₀ (σ (u z)):=by
    intro z hz
    have hShift:v z+j∈S A.h:=add_mem (hvm hz) j
    change F (R (G (L.T' (J (v z)+j))))=F (R (L.T' (J (u z))))
    rw[hBack _ (hFmap hz)]
    change R (L.T' (J (v z)+j))=F (R (L.T' (J (u z))))
    rw[←hJint _ (hvm hz) j,hJP _ hShift,A.chart.af.per (hvm hz) j,
      hJP _ (hum hz),hUV _ hz]
  obtain ⟨t,ht,htP⟩:=(hη.and hPin).exists
  have hSeed:G (f (η t))=σ (u (η t)):=by
    dsimp[f];rw[ht.2.2,ht.2.1];exact htP
  refine ⟨j,hj,hj0,local_lift_eq hC (hGd.continuousOn.comp hFc hFmap)
    (hσd.continuousOn.comp huc hum) (q:=P₀) (fun z hz=>?_) hPhysical ht.1 hSeed⟩
  have hS:HasStrictDerivAt P₀ (deriv P₀ (G (f z))) (G (f z)):=
    (hP₀d.analyticAt (isOpen_ball.mem_nhds (hGm (hFmap hz)))).hasStrictDerivAt
  have H:=hS.hasStrictFDerivAt_equiv (hReg _ (hFmap hz))
  exact ⟨_,(H.toOpenPartialHomeomorph P₀).open_source,H.mem_toOpenPartialHomeomorph_source,
    (H.toOpenPartialHomeomorph P₀).injOn⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
