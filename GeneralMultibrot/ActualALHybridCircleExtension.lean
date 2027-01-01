/- Genuine ordinary circle homeomorphism of two non-LC compact
exteriors under actual QC hybrid chart. Both inverse boundary
directions follow from separate MRMT corrections and the uniqueness
of limits in the true exterior. No collapse is inferred merely from
the existence of an exterior map. -/
module
public import GeneralMultibrot.ActualALHybridExteriorQCGerms
public import GeneralMultibrot.ActualALQCRoundCollarBoundary
public import Mathlib.Topology.ExtendFrom

@[expose] public section
open Set Filter Topology Complex Function Metric MeasureTheory
open scoped Real
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.ActualALHybridExteriorQCGerms GeneralMultibrot.ActualALQCRoundCollarBoundary
noncomputable section
namespace GeneralMultibrot.ActualALHybridCircleExtension
set_option maxHeartbeats 2200000

lemma circle_in_closure_exterior {z:ℂ}(hz:‖z‖=1):z∈closure exterior:=by
  rw[Metric.mem_closure_iff]
  intro ε hε
  let w:ℂ:=((1+ε/2:ℝ):ℂ)*z
  refine ⟨w,?_,?_⟩
  · change 1<‖w‖
    rw[show ‖w‖=1+ε/2 from by
      change ‖((1+ε/2:ℝ):ℂ)*z‖=1+ε/2
      rw[norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity:0<1+ε/2),hz,mul_one]]
    linarith
  · rw[dist_eq_norm,show z-w=-((ε/2:ℝ):ℂ)*z by dsimp[w];push_cast;ring]
    rw[norm_mul,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hε),hz,mul_one]
    exact half_lt_self hε

structure OrdinaryCircleTransport (G G':ℂ→ℂ) where
  b:ℂ→ℂ
  b':ℂ→ℂ
  cont:ContinuousOn b (sphere (0:ℂ) 1)
  cont':ContinuousOn b' (sphere (0:ℂ) 1)
  maps:MapsTo b (sphere (0:ℂ) 1) (sphere (0:ℂ) 1)
  maps':MapsTo b' (sphere (0:ℂ) 1) (sphere (0:ℂ) 1)
  inv:InvOn b b' (sphere (0:ℂ) 1) (sphere (0:ℂ) 1)
  lim:∀q:ℂ,‖q‖=1→Tendsto G (𝓝[exterior] q) (𝓝 (b q))
  lim':∀q:ℂ,‖q‖=1→Tendsto G' (𝓝[exterior] q) (𝓝 (b' q))

theorem actual_ordinary_circle_inverse_extension {G G':ℂ→ℂ}
    (hG:MapsTo G exterior exterior)(hG':MapsTo G' exterior exterior)
    (hInv:InvOn G G' exterior exterior)
    (hLim:∀q:ℂ,‖q‖=1→∃v:ℂ,‖v‖=1∧Tendsto G (𝓝[exterior] q) (𝓝 v))
    (hLim':∀q:ℂ,‖q‖=1→∃v:ℂ,‖v‖=1∧Tendsto G' (𝓝[exterior] q) (𝓝 v)):
    Nonempty (OrdinaryCircleTransport G G'):=by
  let C:=sphere (0:ℂ) 1
  let b:=extendFrom exterior G
  let b':=extendFrom exterior G'
  have hCl:C⊆closure exterior:=fun z hz=>circle_in_closure_exterior (mem_sphere_zero_iff_norm.mp hz)
  have hCont:ContinuousOn b C:=continuousOn_extendFrom hCl fun q hq=>by
    obtain ⟨v,_,hT⟩:=hLim q (mem_sphere_zero_iff_norm.mp hq);exact ⟨v,hT⟩
  have hCont':ContinuousOn b' C:=continuousOn_extendFrom hCl fun q hq=>by
    obtain ⟨v,_,hT⟩:=hLim' q (mem_sphere_zero_iff_norm.mp hq);exact ⟨v,hT⟩
  have hT(q:ℂ)(hq:‖q‖=1):‖b q‖=1∧Tendsto G (𝓝[exterior] q) (𝓝 (b q)):=by
    obtain ⟨v,hv,he⟩:=hLim q hq
    have hEq:b q=v:=extendFrom_eq (circle_in_closure_exterior hq) he
    rw[hEq];exact ⟨hv,he⟩
  have hT'(q:ℂ)(hq:‖q‖=1):‖b' q‖=1∧Tendsto G' (𝓝[exterior] q) (𝓝 (b' q)):=by
    obtain ⟨v,hv,he⟩:=hLim' q hq
    have hEq:b' q=v:=extendFrom_eq (circle_in_closure_exterior hq) he
    rw[hEq];exact ⟨hv,he⟩
  have hReflect(q:ℂ)(hq:‖q‖=1):b' (b q)=q:=by
    haveI:NeBot (𝓝[exterior] q):=mem_closure_iff_nhdsWithin_neBot.mp (circle_in_closure_exterior hq)
    have ha:Tendsto G (𝓝[exterior] q) (𝓝[exterior] (b q)):=
      tendsto_nhdsWithin_iff.mpr ⟨(hT q hq).2,(show ∀ᶠ z in 𝓝[exterior] q,z∈exterior from self_mem_nhdsWithin).mono hG⟩
    have he:Tendsto id (𝓝[exterior] q) (𝓝 (b' (b q))):=by
      apply ((hT' _ (hT q hq).1).2.comp ha).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz;exact hInv.2 hz
    exact tendsto_nhds_unique he (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hReflect'(q:ℂ)(hq:‖q‖=1):b (b' q)=q:=by
    haveI:NeBot (𝓝[exterior] q):=mem_closure_iff_nhdsWithin_neBot.mp (circle_in_closure_exterior hq)
    have ha:Tendsto G' (𝓝[exterior] q) (𝓝[exterior] (b' q)):=
      tendsto_nhdsWithin_iff.mpr ⟨(hT' q hq).2,(show ∀ᶠ z in 𝓝[exterior] q,z∈exterior from self_mem_nhdsWithin).mono hG'⟩
    have he:Tendsto id (𝓝[exterior] q) (𝓝 (b (b' q))):=by
      apply ((hT _ (hT' q hq).1).2.comp ha).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz;exact hInv.1 hz
    exact tendsto_nhds_unique he (tendsto_id.mono_left nhdsWithin_le_nhds)
  exact ⟨⟨b,b',hCont,hCont',fun z hz=>mem_sphere_zero_iff_norm.mpr (hT z (mem_sphere_zero_iff_norm.mp hz)).1,
    fun z hz=>mem_sphere_zero_iff_norm.mpr (hT' z (mem_sphere_zero_iff_norm.mp hz)).1,
    ⟨fun _ hz=>hReflect' _ (mem_sphere_zero_iff_norm.mp hz),fun _ hz=>hReflect _ (mem_sphere_zero_iff_norm.mp hz)⟩,
    fun q hq=>(hT q hq).2,fun q hq=>(hT' q hq).2⟩⟩

theorem actual_hybrid_ordinary_circle_extension {K L:Set ℂ}{φ θ ψ ξ:ℂ→ℂ}
    (A:ExteriorPair K φ θ)(B:ExteriorPair L ψ ξ)(hK:IsCompact K)(hL:IsCompact L)
    {J:ℂ≃ₜℂ}{b:NoWanderingDomains.BeltramiCoeff}
    (hJ:NoWanderingDomains.IsQCAnalytic J b)(hImg:J '' K=L):
    Nonempty (OrdinaryCircleTransport (ξ∘J∘φ) (θ∘J.symm∘ψ)):=by
  obtain ⟨hG,hLow,hRat,hLoc⟩:=actual_hybrid_exterior_QC_data A B hK hL hJ hImg
  have he:hJ.1.1.homeomorph (⇑J)=J:=by ext z;exact IsHomeomorph.homeomorph_apply _ _ _
  obtain ⟨b',hJ'⟩:=hJ.inverse_isQCAnalytic
  rw[he] at hJ'
  have hImg':J.symm '' L=K:=by rw[←hImg,←image_comp,J.symm_comp_self,image_id]
  obtain ⟨hG',hLow',hRat',hLoc'⟩:=actual_hybrid_exterior_QC_data B A hL hK hJ' hImg'
  have hκ:(b.K-1)/(b.K+1)<1:=(div_lt_one (by linarith [b.one_le_K])).mpr (by linarith)
  have hκ0:0≤(b.K-1)/(b.K+1):=div_nonneg (by linarith[b.one_le_K]) (by linarith[b.one_le_K])
  have hκ':(b'.K-1)/(b'.K+1)<1:=(div_lt_one (by linarith [b'.one_le_K])).mpr (by linarith)
  have hκ0':0≤(b'.K-1)/(b'.K+1):=div_nonneg (by linarith[b'.one_le_K]) (by linarith[b'.one_le_K])
  have hA:MapsTo (J∘φ) exterior Lᶜ:=fun z hz he=>by
    obtain ⟨w,hw,h⟩:=hImg.symm ▸ he;exact A.phi_maps hz (J.injective h ▸ hw)
  have hB:MapsTo (J.symm∘ψ) exterior Kᶜ:=fun z hz he=>by
    obtain ⟨w,hw,h⟩:=hImg'.symm ▸ he;exact B.phi_maps hz (J.symm.injective h ▸ hw)
  have hInv:InvOn (ξ∘J∘φ) (θ∘J.symm∘ψ) exterior exterior:=by
    constructor
    · intro z hz
      change ξ (J (φ (θ (J.symm (ψ z)))))=z
      have hzK:J.symm (ψ z)∈Kᶜ:=hB hz
      rw[A.right _ hzK,J.apply_symm_apply,B.left _ hz]
    · intro z hz
      change θ (J.symm (ψ (ξ (J (φ z)))))=z
      have hzL:J (φ z)∈Lᶜ:=hA hz
      rw[B.right _ hzL,J.symm_apply_apply,A.left _ hz]
  exact actual_ordinary_circle_inverse_extension hG hG' hInv
    (actual_QC_round_collar_boundary hG hLow hκ hκ0 hRat hLoc)
    (actual_QC_round_collar_boundary hG' hLow' hκ' hκ0' hRat' hLoc')

end GeneralMultibrot.ActualALHybridCircleExtension
