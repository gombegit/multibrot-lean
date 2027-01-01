/- The rank and geometric inverse verticals on the finer
surface have their common physical cap endpoint. Use the
actual finite occupied-ray census for the same coarse lower
side, pin the fine→coarse lift to the literal rank subpath,
then continue the geometric path through the SAME interior
lifted cap and append the SAME actual outer ray proper tail.
No independent far turn, no global injection of the inclusion.
Recovered source pending fresh kernel verification. -/
module
public import GeneralMultibrot.ActualALInclusionInteriorContinuation
public import GeneralMultibrot.ActualALPeriodicEndpointSlide

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALPeriodicEndpointSlide GeneralMultibrot.ActualALEssentialPrefixRayCensus
open GeneralMultibrot.ActualALOldFineMarkSeparation GeneralMultibrot.CanonicalActualALClassType
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3900000

theorem actual_AL_paired_coarse_continuation {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {Y Z A M':Set ℂ}{P Q:ℂ→ℂ}{h k:ℝ}{ξ:ℂ→ℂ}
    (E:Endpoint hd c Y Z A M' P Q h k ξ)(hY:IsOpen Y)
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 h J L)(β:ProperIdealPath h 0 h J' L')
    (hUpper:α.path 1=β.path 1)
    {p p' q q':ℂ}(old:Path p q)(new:Path p' q)(ρ:Path q q')
    (hp':p'∈E.K)(hpN:p'∉E.M)(hq:q∈Y)
    (hOldFine:∀t∈Ioo (0:I) 1,old t=P (α.path t))
    (hNewFine:∀t∈Ioo (0:I) 1,new t=P (β.path t))
    (hFineCap:Tendsto P (𝓝[S h] (α.path 1)) (𝓝 q))
    {l u a b:ℝ}
    (hS:l∈actualRealRayMarks hd c M' E.RF∧u∈actualRealRayMarks hd c M' E.RF∧
      Disjoint (actualRealRayMarks hd c M' E.RF) (Ioo l u))
    (hC:a∈actualRealRayMarks hd c E.M E.RC∧b∈actualRealRayMarks hd c E.M E.RC∧
      Disjoint (actualRealRayMarks hd c E.M E.RC) (Ioo a b))
    (hα:(α.path 0).re∈Ioo l u)(hβ:(β.path 0).re∈Ioo l u)
    (hab:a<b)(hb1:b<a+1)
    {J₀ L₀:Set ℝ}(rank:ProperIdealPath k 0 k J₀ L₀)
    (hx:(rank.path 0).re∈Ioo a b)
    (hRank:∀t∈Ioo (0:I) 1,Q (rank.path t)=(old.trans ρ) t):
    ∃τ:ProperIdealPath k 0 k univ univ,
      (τ.path 0).re∈Ioo a b∧τ.path 1=rank.path 1∧
      ∀t∈Ioo (0:I) 1,Q (τ.path t)=(new.trans ρ) t:=by
  let m:I:=⟨1/2,by norm_num,by norm_num⟩
  have hm:m∈Ioo (0:I) 1:=by change 0 < (1:ℝ)/2 ∧ (1:ℝ)/2 < 1; norm_num
  let R₀:=actualProperPath rank
  have hRx:((rank.path 0).re:ℂ)=rank.path 0:=by apply Complex.ext <;> simp [rank.start.2]
  let γ:Path ((rank.path 0).re:ℂ) (rank.path m):=(R₀.subpath 0 m).cast hRx rfl
  let ω:Path (rank.path m) (rank.path 1):=R₀.subpath m 1
  have hγI:∀t∈Ioo (0:I) 1,γ t∈S k:=by
    intro t ht
    change rank.path (Icc.convexComb 0 m t)∈S k
    apply rank.interior
    change 0<((Icc.convexComb (0:I) m t:I):ℝ)∧((Icc.convexComb (0:I) m t:I):ℝ)<1
    change 0 < (1-(t:ℝ))*0+(t:ℝ)*(1/2) ∧ (1-(t:ℝ))*0+(t:ℝ)*(1/2)<1
    constructor <;> linarith [show (0:ℝ)<t from ht.1,show (t:ℝ)<1 from ht.2]
  have hγP:∀t∈Ioo (0:I) 1,Q (γ t)=old t:=by
    intro t ht
    let s:I:=Icc.convexComb 0 m t
    have hs:s∈Ioo (0:I) 1:=by
      change 0<(s:ℝ)∧(s:ℝ)<1
      have hs:(s:ℝ)=(t:ℝ)/2:=by change (1-(t:ℝ))*0+(t:ℝ)*(1/2)=(t:ℝ)/2; ring
      rw [hs];constructor <;> linarith [show (0:ℝ)<t from ht.1,show (t:ℝ)<1 from ht.2]
    have hs2:(s:ℝ)≤1/2:=by change (1-(t:ℝ))*0+(t:ℝ)*(1/2)≤1/2; linarith[t.2.2]
    change Q (rank.path s)=old t
    rw [hRank _ hs,Path.trans_apply,dif_pos hs2]
    congr 1
    apply Subtype.ext
    change 2*(s:ℝ)=(t:ℝ)
    change 2*((1-(t:ℝ))*0+(t:ℝ)*(1/2))=(t:ℝ)
    ring
  have hNewY:∀t∈Ioo (0:I) 1,new t∈Y:=by
    intro t ht;rw [hNewFine t ht];exact E.ZY (E.F.af.maps (β.interior t ht))
  obtain ⟨U,Ud,Um,hUP,hPin,y,hy,hNear⟩:=
    actual_AL_essential_prefix_from_physical_ray_census hd hc E.Kcompact E.Knonempty E.Acompact E.Kfilled E.Afilled E.Ksub
      E.Oopen E.Osc E.Obounded E.AO E.YK E.ZA E.ZY E.OY E.OZ E.EC E.EF E.C E.F E.RC E.RF
      E.MK E.MM E.finiteRays E.nonemptyRays
      (actual_AL_old_rays_separate_in_fine hd hc E.Acompact E.Afilled E.MK E.Ksub E.EF E.occupied)
      hS hC α β hα hβ hab hb1 hx old new γ hp' hpN hOldFine hNewFine hγI hγP hNewY
  obtain ⟨w,hw,hwQ,hUCap⟩:=actual_AL_inclusion_full_interior_limit E.C.af hY Ud Um
    (fun z hz=>(hUP z hz)) α old hq (fun t ht=>hOldFine t ht) hFineCap
  have hEndRank:w=rank.path m:=by
    have hRankEnd:Tendsto (U∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝 (rank.path m)):=by
      have h:Tendsto γ.extend (𝓝[<] (1:ℝ)) (𝓝 (rank.path m)):=by
        simpa only [Path.extend_one] using γ.continuous_extend.continuousAt.tendsto.mono_left
          (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      refine h.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      change γ.extend t=U ((actualProperPath α).extend t)
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact (hPin ⟨t,ht.1.le,ht.2.le⟩ ht).symm
    exact tendsto_nhds_unique (hUCap.comp (actual_AL_terminal_strip_limit α)) hRankEnd
  let ζ:=U∘(actualProperPath β).extend
  have hmβ:MapsTo (actualProperPath β).extend (Ioo 0 1) (S h):=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact β.interior _ ht
  have ζc:ContinuousOn ζ (Ioo 0 1):=Ud.continuousOn.comp (actualProperPath β).continuous_extend.continuousOn hmβ
  have ζm:MapsTo ζ (Ioo 0 1) (S k):=Um.comp hmβ
  have ζEnd:Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 w):=
    (hUpper ▸ hUCap).comp (actual_AL_terminal_strip_limit β)
  obtain ⟨β₀,h0,h1,hβ₀⟩:=actual_complete_strip_path (e:=0) (f:=w.im) ζc ζm
    (hNear.mono_right nhdsWithin_le_nhds) ζEnd (by simp) rfl
  let seg:Path (β₀.path 0) (rank.path m):=(actualProperPath β₀).cast rfl (hEndRank ▸ h1.symm)
  let joint:=seg.trans ω
  have hωI:∀t:I,t<1→ω t∈S k:=by
    intro t ht
    change rank.path (Icc.convexComb m (1:I) t)∈S k
    apply rank.interior
    change 0<((Icc.convexComb m (1:I) t:I):ℝ)∧((Icc.convexComb m (1:I) t:I):ℝ)<1
    change 0 < (1-(t:ℝ))*(1/2)+(t:ℝ)*1 ∧ (1-(t:ℝ))*(1/2)+(t:ℝ)*1<1
    constructor <;> linarith [t.2.1,show (t:ℝ)<1 from ht]
  have hjointI:∀t∈Ioo (0:I) 1,joint t∈S k:=by
    intro t ht
    change (seg.trans ω) t∈S k
    rw [Path.trans_apply]
    split_ifs with ht'
    · let s:I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
      change β₀.path s∈S k
      by_cases he:s=1
      · rwa [he,h1]
      · apply β₀.interior
        exact ⟨by change 0 < 2*(t:ℝ); linarith [show 0<(t:ℝ) from ht.1],lt_of_le_of_ne s.2.2 he⟩
    · exact hωI _ (by change 2*(t:ℝ)-1<1;linarith[show (t:ℝ)<1 from ht.2])
  let τ:ProperIdealPath k 0 k univ univ:=⟨joint.toContinuousMap,hjointI,
    ⟨mem_univ _,by change (joint 0).im = 0; rw [joint.source,h0];simp⟩,⟨mem_univ _,by change (joint 1).im = k; rw [joint.target];exact rank.finish.2⟩⟩
  refine ⟨τ,?_,joint.target,?_⟩
  · change (joint 0).re∈Ioo a b
    rw [joint.source,h0,ofReal_re];exact hy
  · intro t ht
    change Q ((seg.trans ω) t)=(new.trans ρ) t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs with ht'
    · let s:I:=⟨2*(t:ℝ),by constructor <;> linarith[t.2.1]⟩
      change Q (β₀.path s)=new s
      by_cases he:s=1
      · rw [he,h1,hwQ,new.target]
      · have hs:s∈Ioo (0:I) 1:=⟨by change 0 < 2*(t:ℝ); linarith [show 0<(t:ℝ) from ht.1],lt_of_le_of_ne s.2.2 he⟩
        rw [hβ₀ _ hs]
        change Q (U ((actualProperPath β).extend (s:ℝ)))=new s
        rw [Path.extend_apply _ s.2]
        exact (hUP _ (β.interior _ hs)).trans (hNewFine _ hs).symm
    · let s:I:=⟨2*(t:ℝ)-1,by constructor <;> linarith[t.2.2]⟩
      have he:Icc.convexComb m (1:I) s=t:=by
        apply Subtype.ext
        change (1-(2*(t:ℝ)-1))*(1/2)+(2*(t:ℝ)-1)*1=(t:ℝ)
        ring
      change Q (rank.path (Icc.convexComb m (1:I) s))=ρ s
      rw [he,hRank t ht,Path.trans_apply,dif_neg ht']

end GeneralMultibrot.ActualALMeasuredSelection
