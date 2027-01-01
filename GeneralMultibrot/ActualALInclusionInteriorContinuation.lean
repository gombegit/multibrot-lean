/- When the true fine Green cap lies strictly INSIDE the
coarse physical surface, the actual chosen inclusion lift has
a single interior endpoint at that fine ordinary point. Pin
it by the continued rank path and one genuine local inverse
of the coarse cover. The resulting full boundary limit is
valid for the paired geometric path as well.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALPinVerticalFar
public import GeneralMultibrot.CanonicalActualGapOrdinaryLift

@[expose] public section
open Set Filter Topology Complex Function Metric unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.CanonicalActualALClassType
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3300000

/-- Continue a genuine given lift from the shrunken cap into
the actual larger strip at the SAME interior endpoint. -/
theorem actual_AL_inclusion_full_interior_limit {Y:Set ℂ}{M:Filter ℂ}{P Q U:ℂ→ℂ}{h k:ℝ}
    (B:AF Y M Q k)(hY:IsOpen Y)
    (Ud:DifferentiableOn ℂ U (S h))(Um:MapsTo U (S h) (S k))
    (hUP:∀z∈S h,Q (U z)=P z)
    {J K:Set ℝ}(α:ProperIdealPath h 0 h J K)
    {p q:ℂ}(γ:Path p q)(hq:q∈Y)
    (hγ:∀t∈Ioo (0:I) 1,γ t=P (α.path t))
    (hP:Tendsto P (𝓝[S h] (α.path 1)) (𝓝 q)):
    ∃w∈S k,Q w=q∧Tendsto U (𝓝[S h] (α.path 1)) (𝓝 w):=by
  let a:ℝ→ℝ:=fun t=>2*t
  let γ₀:=γ.extend∘a
  have γc:Continuous γ₀:=γ.continuous_extend.comp (continuous_const.mul continuous_id)
  have γm:MapsTo γ₀ (Ioo 0 1) Y:=by
    intro t ht
    by_cases he:a t<1
    · have hA:0<a t:=by dsimp[a];positivity [ht.1]
      change γ.extend (a t)∈Y
      rw [Path.extend_apply _ ⟨hA.le,he.le⟩,hγ _ ⟨hA,he⟩,←hUP _ (α.interior _ ⟨hA,he⟩)]
      exact B.maps (Um (α.interior _ ⟨hA,he⟩))
    · change γ.extend (a t)∈Y
      rw [Path.extend_of_one_le _ (not_lt.mp he)]
      exact hq
  let t₀:ℝ:=1/4
  have ht₀:t₀∈Ioo (0:ℝ) 1:=by constructor <;> norm_num[t₀]
  let t₁:I:=⟨1/2,by norm_num,by norm_num⟩
  have ht₁:t₁∈Ioo (0:I) 1:=by change (0:ℝ)<1/2 ∧ (1:ℝ)/2<1; norm_num
  have hAt:Q (U (α.path t₁))=γ₀ t₀:=by
    rw [hUP _ (α.interior _ ht₁)]
    change P (α.path t₁)=γ.extend (a t₀)
    rw [show a t₀=(t₁:ℝ) by norm_num[a,t₀,t₁],Path.extend_apply _ t₁.2,hγ _ ht₁]
  obtain ⟨v,vc,vm,vP,v0⟩:=actual_AF_open_access_lift_at hY B γc.continuousOn γm ht₀ (Um (α.interior _ ht₁)) hAt
  let ζ:ℝ→ℂ:=(actualProperPath α).extend
  let b:ℝ→ℝ:=fun t=>t/2
  have bc:Continuous b:=continuous_id.div_const _
  have bm:MapsTo b (Ioo 0 1) (Ioo 0 1):=fun t ht=>⟨by dsimp[b];positivity [ht.1],by dsimp[b];linarith[ht.2]⟩
  have ζm:MapsTo ζ (Ioo 0 1) (S h):=by
    intro t ht;dsimp[ζ];rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact α.interior _ ht
  have ζc:Continuous ζ:=(actualProperPath α).continuous_extend
  have hEq:∀t∈Ioo (0:ℝ) 1,U (ζ t)=v (b t):=by
    refine B.uniq isPreconnected_Ioo (Ud.continuousOn.comp ζc.continuousOn ζm) (vc.comp bc.continuousOn bm)
      (Um.comp ζm) ?_ (show (t₁:ℝ)∈Ioo (0:ℝ) 1 from ht₁) ?_
    · intro t ht
      change Q (U (ζ t)) = Q (v (b t))
      rw [hUP _ (ζm ht),vP _ (bm ht)]
      change P ((actualProperPath α).extend t)=γ.extend (a (b t))
      rw [show a (b t)=t by dsimp[a,b];ring,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,
        Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact (hγ ⟨t,ht.1.le,ht.2.le⟩ ht).symm
    · change U ((actualProperPath α).extend (t₁:ℝ))=v (b (t₁:ℝ))
      rw [Path.extend_apply _ t₁.2,show b (t₁:ℝ)=t₀ by norm_num[b,t₁,t₀],v0]
      rfl
  let w:=v (1/2)
  have hw:w∈S k:=vm (by constructor <;> norm_num)
  have hwQ:Q w=q:=by rw [vP _ (by constructor <;> norm_num)];simp [γ₀,a]
  have hRank:Tendsto (U∘ζ) (𝓝[<] (1:ℝ)) (𝓝 w):=by
    have hbc:Tendsto b (𝓝[<] (1:ℝ)) (𝓝 (1/2:ℝ)):=by
      simpa [b] using bc.continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    have hvc:=vc.continuousAt (isOpen_Ioo.mem_nhds (show (1/2:ℝ)∈Ioo 0 1 by constructor <;> norm_num))
    refine (hvc.tendsto.comp hbc).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    exact (hEq t ht).symm
  have hζ:Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝[S h] (α.path 1)):=actual_AL_terminal_strip_limit α
  -- One honest local analytic inverse of the actual coarse immersion.
  have hD:=((B.diff.analyticAt ((isOpen_S k).mem_nhds hw)).hasStrictDerivAt).hasStrictFDerivAt_equiv (B.deriv_ne _ hw)
  let W:=(hD.toOpenPartialHomeomorph Q).source∩S k
  have hW:IsOpen W:=(hD.toOpenPartialHomeomorph Q).open_source.inter (isOpen_S _)
  have hwW:w∈W:=⟨hD.mem_toOpenPartialHomeomorph_source,hw⟩
  have hWi:InjOn Q W:=(hD.toOpenPartialHomeomorph Q).injOn.mono inter_subset_left
  let V:=Q '' W
  have hV:IsOpen V:=TauCeti.isOpen_image_of_differentiableOn_of_injOn hW (B.diff.mono inter_subset_right) hWi
  have hqV:q∈V:=⟨w,hwW,hwQ⟩
  let R:=invFunOn Q W
  obtain ⟨hR,Rd⟩:=GeneralMultibrot.CanonicalQuadCore.inv_holo hW (B.diff.mono inter_subset_right) hWi
  have hRw:R q=w:=by rw [←hwQ];exact hWi.leftInvOn_invFunOn hwW
  have hPV:∀ᶠ z in 𝓝[S h] (α.path 1),P z∈V:=hP.eventually (hV.mem_nhds hqV)
  obtain ⟨O,hO,hOb⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hPV
  obtain ⟨r,hr,hrO⟩:=Metric.mem_nhds_iff.mp hO
  let D:=ball (α.path 1) r∩S h
  have hDconn:IsPreconnected D:=((convex_ball _ _).inter (convex_S _)).isPreconnected
  have hPV':MapsTo P D V:=fun z hz=>hOb ⟨hrO hz.1,hz.2⟩
  -- P itself is holomorphic on the source via the exact relation.
  have hPd:ContinuousOn P D:=((B.diff.continuousOn.comp Ud.continuousOn Um).congr
    (fun z hz=>(hUP z hz).symm)).mono inter_subset_right
  have hRU:ContinuousOn (R∘P) D:=Rd.continuousOn.comp hPd hPV'
  have hRm:MapsTo (R∘P) D (S k):=fun z hz=>(hR _ (hPV' hz)).1.2
  have hDom:∀ᶠ t in 𝓝[<] (1:ℝ),ζ t∈D:=by
    filter_upwards [(hζ.mono_right nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr),
      hζ.eventually self_mem_nhdsWithin] with t ht ht'
    exact ⟨ht,ht'⟩
  obtain ⟨t,ht,hU⟩:=(hDom.and (hRank.eventually (hW.mem_nhds hwW))).exists
  have hPin:(R∘P) (ζ t)=U (ζ t):=by
    change R (P (ζ t))=U (ζ t)
    rw [←hUP _ ht.2]
    exact hWi.leftInvOn_invFunOn hU
  have hAll:=B.uniq hDconn hRU (Ud.continuousOn.mono inter_subset_right)
    hRm
    (fun z hz=>(hR _ (hPV' hz)).2.trans (hUP _ hz.2).symm) ht hPin
  have hRlim:Tendsto (R∘P) (𝓝[S h] (α.path 1)) (𝓝 w):=by
    rw [←hRw]
    exact (Rd.continuousOn.continuousAt (hV.mem_nhds hqV)).tendsto.comp hP
  refine ⟨w,hw,hwQ,hRlim.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,(show ∀ᶠ z in 𝓝[S h] (α.path 1),z∈ball (α.path 1) r from
    (Filter.eventually_mem_set.mpr (ball_mem_nhds (α.path 1) hr)).filter_mono nhdsWithin_le_nhds)] with z hz hzr
  exact hAll z ⟨hzr,hz⟩

end GeneralMultibrot.ActualALMeasuredSelection
