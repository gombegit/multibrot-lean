/-
Private general-degree Multibrot DL5. Every continued lift of a
genuine connected physical sector approach has ONE precise real
ordinary lower attachment. The circular phase may agree with some
other sector's at the same physical point; the lift's real deck is
pinned by an actual connected approach and not discarded.
-/
module
public import GeneralMultibrot.ActualDLOrdinaryGerm
public import GeneralMultibrot.CanonicalAccessZeroSide
public import GeneralMultibrot.PrimitiveAccessExhaustion

@[expose] public section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000

/-- Any genuine continuous lift of an actual connected approach
in a one-hole universal cover converges to a specific real mark,
not merely its ordinary circle phase. No local connectivity of
the compact boundary is assumed. -/
theorem actual_connected_approach_real_mark {K Y B:Set ℂ}
    {φ θ P ζ:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (E:ExteriorPair K φ θ)(hYK:Y⊆Kᶜ)(A:AF Y N P h)
    (R:ReflectedOrdinaryEnd θ P h)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (hBY:B⊆Y){p q:ℂ}(hpB:p∈closure B)
    (hApproach:TauCeti.IsPreconnectedApproachAt B p)
    (hζc:ContinuousOn ζ B)(hζm:MapsTo ζ B (S h))
    (hζP:∀z∈B,P (ζ z)=z)(hq:‖q‖=1)
    (hPhase:Tendsto θ (𝓝[B] p) (𝓝 q)):
    ∃x:ℝ,R.axisPhase x=q∧Tendsto ζ (𝓝[B] p) (𝓝[S h] (x:ℂ)):=by
  obtain ⟨x,hx⟩:=R.axisPhase_onto_sphere hq
  have hBYev:∀ᶠ z in 𝓝[B] p,z∈Y:=by
    filter_upwards [self_mem_nhdsWithin] with z hz using hBY hz
  obtain ⟨g,hg,hgP⟩:=actual_physical_germ_lifts_to_mark E hYK A R x
    (γ:=id) hBYev (by simpa [hx] using hPhase)
  let r:=h/2
  have hr:0<r:=half_pos A.h_pos
  have hrh:r<h:=half_lt_self A.h_pos
  let V:Set ℂ:={z|z.re∈Ioo (x-1/3) (x+1/3)∧z.im∈Ioo 0 r}
  have hVo:IsOpen V:=(isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have hVS:V⊆S h:=fun z hz=>⟨hz.2.1,hz.2.2.trans hrh⟩
  have hPi:InjOn P V:=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=hFib z (hVS hz) w (hVS hw) he
    have hn':w.re=z.re+(n:ℝ):=by simpa using congrArg Complex.re hn
    have h₁:(-1:ℝ)<(n:ℝ):=by linarith [hz.1.2,hw.1.1]
    have h₂:(n:ℝ)<1:=by linarith [hz.1.1,hw.1.2]
    have h₁':-1<n:=by exact_mod_cast h₁
    have h₂':n<1:=by exact_mod_cast h₂
    have hn0:n=0:=by omega
    simpa [hn0] using hn.symm
  have hgV:∀ᶠ z in 𝓝[B] p,g z∈V:=by
    have hg0:=hg.mono_right nhdsWithin_le_nhds
    have hRe : Ioo (x-1/3) (x+1/3)∈𝓝 ((x:ℂ).re):=Ioo_mem_nhds (by simp) (by simp)
    have hIm : Iio r∈𝓝 ((x:ℂ).im):=by simp [Iio_mem_nhds hr]
    filter_upwards [(continuous_re.tendsto _).comp hg0 |>.eventually hRe,
      (continuous_im.tendsto _).comp hg0 |>.eventually hIm,hg.eventually self_mem_nhdsWithin] with z ha hb hc
    exact ⟨ha,hc.1,hb⟩
  obtain ⟨W,hW,hWsub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hgV.and hgP)
  obtain ⟨U,hU,hUW,hPre⟩:=(TauCeti.isPreconnectedApproachAt_def.mp hApproach) W hW
  let D:=B∩U
  have hGood:∀z∈D,g z∈V∧P (g z)=z:=fun z hz=>hWsub ⟨hUW hz.2,hz.1⟩
  obtain ⟨hQ,Qd⟩:=GeneralMultibrot.CanonicalQuadCore.inv_holo hVo (A.diff.mono hVS) hPi
  let Q:=invFunOn P V
  have hgC:ContinuousOn g D:=by
    refine (Qd.continuousOn.comp continuous_id.continuousOn
      (fun z hz=>⟨g z,(hGood z hz).1,(hGood z hz).2⟩)).congr ?_
    intro z hz
    change g z=Q z
    exact (hPi.leftInvOn_invFunOn (hGood z hz).1).symm.trans (congrArg Q (hGood z hz).2)
  let f:ℂ→ℝ:=fun z=>(ζ z-g z).re
  have fc:ContinuousOn f D:=continuous_re.continuousOn.comp
    ((hζc.mono inter_subset_left).sub hgC) (mapsTo_univ _ _)
  have hInt:∀z∈D,∃n:ℤ,ζ z=g z+n:=fun z hz=>
    hFib _ (hVS (hGood z hz).1) _ (hζm hz.1) ((hGood z hz).2.trans (hζP z hz.1).symm)
  have hfInt:∀z∈D,∃n:ℤ,f z=n:=by
    intro z hz
    obtain ⟨n,hn⟩:=hInt z hz
    exact ⟨n,by dsimp [f];rw [hn];simp⟩
  obtain ⟨z₀,hz₀U,hz₀B⟩:=mem_closure_iff_nhds.mp hpB U hU
  have hz₀:z₀∈D:=⟨hz₀B,hz₀U⟩
  obtain ⟨n,hn⟩:=hfInt z₀ hz₀
  have hShift:∀z∈D,ζ z=g z+n:=by
    intro z hz
    obtain ⟨m,hm⟩:=hInt z hz
    have he:=GeneralMultibrot.PrimitiveAccessExhaustion.integer_continuous_constant
      hPre fc hfInt hz hz₀
    rw [hn] at he
    have hm':f z=(m:ℝ):=by dsimp [f];rw [hm];simp
    rw [hm'] at he
    have hmn:m=n:=by exact_mod_cast he
    simpa [hmn] using hm
  have hD:∀ᶠ z in 𝓝[B] p,z∈D:=by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hU] with z hb hu using ⟨hb,hu⟩
  refine ⟨x+n,(R.axisPhase_period x n).trans hx,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩⟩
  · have h: Tendsto (fun z=>g z+(n:ℂ)) (𝓝[B] p) (𝓝 ((x:ℂ)+n)):=
      (hg.mono_right nhdsWithin_le_nhds).add_const (n:ℂ)
    push_cast
    exact h.congr' (hD.mono fun z hz=>(hShift z hz).symm)
  · filter_upwards [self_mem_nhdsWithin] with z hz using hζm hz

/-- For a genuine bounded physical one-point sector, both its
ordinary circular attachment and the actual real lift label are
derived from its actual connected approach. -/
theorem actual_bounded_sector_real_mark {K Y B:Set ℂ}
    {φ θ P ζ:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K)(hYK:Y⊆Kᶜ)(A:AF Y N P h)
    (R:ReflectedOrdinaryEnd θ P h)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (hBY:B⊆Y){p:ℂ}(hp:p∈K)(hpB:p∈closure B)(hBb:Bornology.IsBounded B)
    (hContact:∀z∈closure B,z∈K→z=p)
    (hApproach:TauCeti.IsPreconnectedApproachAt B p)
    (hζc:ContinuousOn ζ B)(hζm:MapsTo ζ B (S h))
    (hζP:∀z∈B,P (ζ z)=z):
    ∃x:ℝ,Tendsto ζ (𝓝[B] p) (𝓝[S h] (x:ℂ))∧
      Tendsto θ (𝓝[B] p) (𝓝 (R.axisPhase x))∧
      ∀w∈closure (θ '' B),‖w‖=1→w=R.axisPhase x:=by
  obtain ⟨q,hq,hlim,hUnique⟩:=actual_bounded_sector_one_circular_attachment E hK hp hBb
    (hBY.trans hYK) hpB hContact hApproach
  obtain ⟨x,hx,hReal⟩:=actual_connected_approach_real_mark E hYK A R hFib
    hBY hpB hApproach hζc hζm hζP hq hlim
  exact ⟨x,hReal,by rwa [hx],fun w hw hn=>(hUnique w hw hn).trans hx.symm⟩

end GeneralMultibrot.ActualDLRealAttachment
