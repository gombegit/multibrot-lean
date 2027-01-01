/- Pin the already GIVEN proper vertical in the same global
source strip to its true physical cap ordinary lift. This
is the precise far comparison for rank/geometry; no independent
re-choice of the existing near lift or shift is allowed.
Recovered source awaiting fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALCompletedPhysicalVertical
public import GeneralMultibrot.CanonicalActualALClassType

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALClassType
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2700000

theorem actual_AL_pin_completed_vertical_far {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {H₀:ℝ}(hH₀:0<H₀){Y:Set ℂ}(hY:IsOpen Y)(hYU:Y⊆{z:ℂ|greenPotential d c z<H₀})
    {ι:Type*}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h){i out:ι}(he:i≠out)
    (O:OuterGreenMark hd c H₀ (P out) (h out))
    {J K:Set ℝ}(β:ProperIdealPath (h i) 0 (h i) J K)
    {p q:ℂ}(γ:Path p q)(hq:greenPotential d c q=H₀)
    (hγ:∀t∈Ioo (0:I) 1,γ t=P i (β.path t)):
    ∃T T',∃L:Lift (P i) (P out) (h i) (h out) T T',
      ∃y:ℝ,Tendsto T (𝓝[S (h i)] (β.path 1)) (𝓝[S (h out)] (y:ℂ))∧
      physicalStrip hd c (H₀,O.b y)=q:=by
  have hInside:∀t∈Ioo (0:I) 1,γ t∈Y:=by intro t ht;rw [hγ t ht];exact (H.af i).maps (β.interior t ht)
  have hm:MapsTo γ.extend (Ioo 0 1) Y:=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact hInside _ ht
  obtain ⟨y,hy,hyLim⟩:=actual_AL_outer_physical_cap_mark hd hc hH₀ O hq
  have hγrev:MapsTo γ.symm.extend (Ioo 0 1) Y:=by
    intro t ht;rw [Path.extend_symm_apply];exact hm ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have hγlim:Tendsto γ.symm.extend (𝓝[>] (0:ℝ)) (𝓝 (physicalStrip hd c (H₀,O.b y))):=by
    rw [hy]
    simpa only [Path.extend_zero] using γ.symm.continuous_extend.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨ξ₀,ξc,ξm,ξP,ξL⟩:=actual_AL_outer_access_lift_from_mark hd hc hH₀ hY hYU (H.af out) O y
    γ.symm.continuous_extend.continuousOn hγrev hγlim
  let a:ℝ→ℝ:=fun t=>1-t
  have ac:Continuous a:=continuous_const.sub continuous_id
  have am:MapsTo a (Ioo (0:ℝ) 1) (Ioo 0 1):=fun t ht=>⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have a1:Tendsto a (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [a] using ac.continuousAt.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  let ξ:=ξ₀∘a
  have ξ'c:ContinuousOn ξ (Ioo 0 1):=ξc.comp ac.continuousOn am
  have ξ'm:MapsTo ξ (Ioo 0 1) (S (h out)):=ξm.comp am
  have ξ'P:∀t∈Ioo (0:ℝ) 1,P out (ξ t)=γ.extend t:=by
    intro t ht
    change P out (ξ₀ (a t))=γ.extend t
    rw [ξP _ (am ht),Path.extend_symm_apply]
    congr 1
    dsimp[a];ring
  have ξ'R:Tendsto ξ (𝓝[<] (1:ℝ)) (𝓝[S (h out)] (y:ℂ)):=ξL.comp a1
  let ζ:ℝ→ℂ:=(actualProperPath β).extend
  have ζm:MapsTo ζ (Ioo 0 1) (S (h i)):=by
    intro t ht;dsimp[ζ];rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact β.interior _ ht
  have ζP:∀t∈Ioo (0:ℝ) 1,P i (ζ t)=γ.extend t:=by
    intro t ht
    dsimp[ζ]
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,hγ _ ht]
    rfl
  let t₀:ℝ:=1/2
  have ht₀:t₀∈Ioo (0:ℝ) 1:=by constructor <;> norm_num[t₀]
  obtain ⟨T,T',L,hT⟩:=(H.af i).exists_lift (H.af out) (ζm ht₀) (ξ'm ht₀) ((ζP _ ht₀).trans (ξ'P _ ht₀).symm)
  have hEq:∀t∈Ioo (0:ℝ) 1,T (ζ t)=ξ t:=(H.af out).uniq isPreconnected_Ioo
    (L.d.continuousOn.comp (actualProperPath β).continuous_extend.continuousOn ζm) ξ'c (L.m.comp ζm)
    (fun t ht=>(L.c _ (ζm ht)).trans ((ζP _ ht).trans (ξ'P _ ht).symm)) ht₀ hT
  have hInv(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):T' (ξ t)=ζ t:=by rw [←hEq t ht,L.l _ (ζm ht)]
  rcases H.dich L with hN|⟨hEqE,n,hDeck⟩
  · let a₀:Arc P h:=⟨i,out,T,T',L,hN⟩
    obtain ⟨r,rc,ra,rm,rl,rT⟩:=actual_far_boundary_both H a₀
    have hζR:Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 ((r y:ℂ)+(h i:ℂ)*Complex.I)):=by
      refine (((rl y).mono_right nhdsWithin_le_nhds).comp ξ'R).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact hInv t ht
    have hEnd:β.path 1=(r y:ℂ)+(h i:ℂ)*Complex.I:=
      tendsto_nhds_unique ((actual_AL_terminal_strip_limit β).mono_right nhdsWithin_le_nhds) hζR
    exact ⟨T,T',L,y,by rw [hEnd];exact rT y,hy⟩
  · exact False.elim (he hEqE)

end GeneralMultibrot.ActualALMeasuredSelection
