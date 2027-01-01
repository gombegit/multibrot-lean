/- Literal whole-channel lift calibration. The finite degree deck
correction at one true returned boundary ray extends to every
point of the same connected angular rectangle. No branch is chosen
from circular arguments independently of the physical sheet. -/
module
public import GeneralMultibrot.ActualInternalChannelBasedInverse
public import GeneralMultibrot.ActualB13RawBandDeckUniqueness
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

structure ActualRankOrdinaryInverseWitness {p P:ℂ→ℂ}{h:ℝ}
    (L:ActualLiftedEnd p P h)(G:ℂ→ℂ)(d:ℕ) where
  r:ℝ
  ε:ℝ
  epsPos:0<ε
  epsLe:ε≤r
  σ:ℂ→ℂ
  U:ℂ→ℂ
  σMaps:MapsTo σ (S r) (ball 0 1)
  UMaps:MapsTo U (S ε) (S r)
  σPeriod:∀z∈S r,∀k:ℤ,σ (z+k)=actual_deck_translate L k (σ z)
  UPeriod:∀z∈S ε,∀k:ℤ,U (z+k)=U z+((d:ℤ)*k:ℤ)
  inverse:∀z∈S ε,G (σ (U z))=σ z

theorem actual_internal_channel_ordinary_inverse_witness {U K:Set ℂ}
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
    Nonempty (ActualRankOrdinaryInverseWitness L G d):=by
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
  have hσp:∀z∈S A.h,∀k:ℤ,σ (z+k)=actual_deck_translate L k (σ z):=by
    intro z hz k
    change L.T' (J (z+k))=L.T' (L.T (L.T' (J z))+k)
    rw[hJint _ hz k,L.right _ (hJm hz)]
  have hTpInt:∀z∈S ε,∀k:ℤ,T₀ (z+k)=T₀ z+((d:ℤ)*k:ℤ):=by
    intro z hz k
    induction k using Int.induction_on with
    | zero=>simp
    | succ k ih=>
      have h:=Tp _ (add_mem hz k)
      rw[show z+((k+1:ℤ):ℂ)=(z+((k:ℤ):ℂ))+1 by push_cast;ring,h,ih]
      push_cast;ring
    | pred k ih=>
      have h:=Tp _ (add_mem hz (-(k:ℤ)-1))
      have he:z+((-(k:ℤ)-1:ℤ):ℂ)+1=z+((-(k:ℤ):ℤ):ℂ):=by push_cast;ring
      rw[he,ih] at h
      push_cast at h ⊢
      linear_combination -h
  exact ⟨⟨A.h,ε,hε,hεh,σ,T₀,hσm,Tm,hσp,hTpInt,hInv⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
