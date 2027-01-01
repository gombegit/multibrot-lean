/- AL6.5. A genuine global proper vertical path whose physical
image stays in an actual one-hole cell has an actual continuously
followed local lift approaching a finite lower coordinate. The
local and global ordinary end are the SAME physical hole. The
true low-band inverse and full deck fibers, not presumed boundary
continuity of the flower, pin the local path to the original one. -/
module
public import GeneralMultibrot.CanonicalActualRadialCollarLift
public import GeneralMultibrot.CanonicalPeripheralInverseEnd
public import GeneralMultibrot.CanonicalActualOneHoleVerticalCut
public import GeneralMultibrot.CanonicalActualInternalGapReplacement

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
noncomputable section
namespace GeneralMultibrot.ActualALLocalAccessFromGlobal
set_option maxHeartbeats 3100000

theorem actual_local_global_lower_access {X Y:Set ℂ}{N M:Filter ℂ}
    (hX:IsOpen X){P Q:ℂ→ℂ}{h k:ℝ}
    (A:AF X N P h)(B:AF Y M Q k)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (E:EndTransport P Q id h k){r τ:ℝ}(hr:0<r)(hrh:r<h)(hτ:0<τ)(hτk:τ<k)
    (hTi:InjOn E.T (S r))(hCov:S τ⊆E.T '' S r)
    {f:ℝ}{J L:Set ℝ}(α:ProperIdealPath k 0 f J L)
    (hPhys:∀t∈Ioo (0:I) 1,Q (α.path t)∈X):
    ∃ζ:ℝ→ℂ,ContinuousOn ζ (Ioo 0 1)∧MapsTo ζ (Ioo 0 1) (S h)∧
      (∀t∈Ioo (0:ℝ) 1,P (ζ t)=Q ((actualProperPath α).extend t))∧
      ∃x:ℝ,Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)):=by
  let γ:=Q∘(actualProperPath α).extend
  have hα(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):(actualProperPath α).extend t∈S k:=by
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact α.interior _ ht
  have hγc:ContinuousOn γ (Ioo 0 1):=B.diff.continuousOn.comp (actualProperPath α).continuous_extend.continuousOn hα
  have hγ:MapsTo γ (Ioo 0 1) X:=by
    intro t ht
    dsimp[γ]
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hPhys _ ht
  obtain ⟨ζ,ζc,ζm,ζP⟩:=actual_AF_open_access_lift hX A hγc hγ
  have hNear:=actual_proper_lower_start_limit α
  have hLow:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),(actualProperPath α).extend t∈S τ:=by
    filter_upwards [hNear.eventually self_mem_nhdsWithin,
      (continuous_im.continuousAt.tendsto.comp (hNear.mono_right nhdsWithin_le_nhds)).eventually
        (gt_mem_nhds (show (((α.path 0).re:ℝ):ℂ).im<τ from by simpa using hτ))] with t ht ht'
    exact ⟨ht.1,ht'⟩
  have hTimes:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsGT one_pos
  obtain ⟨t₀,ht₀,hz₀⟩:=(hTimes.and hLow).exists
  obtain ⟨w,hw,hwT⟩:=hCov hz₀
  have hwP:P w=γ t₀:=by
    have he:=E.c w ⟨hw.1,hw.2.trans hrh⟩
    rw [hwT] at he
    exact he.symm
  obtain ⟨n,hn⟩:=hFib w ⟨hw.1,hw.2.trans hrh⟩ (ζ t₀) (ζm ht₀) (hwP.trans (ζP t₀ ht₀).symm)
  let ξ:ℝ→ℂ:=fun t=>ζ t+(-n:ℤ)
  have ξc:ContinuousOn ξ (Ioo 0 1):=ζc.add continuousOn_const
  have ξm:MapsTo ξ (Ioo 0 1) (S h):=fun t ht=>add_mem (ζm ht) (-n)
  have ξP(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):P (ξ t)=γ t:=by
    dsimp[ξ]
    rw [A.per (ζm ht),ζP t ht]
  have hξ₀:ξ t₀=w:=by dsimp [ξ];rw [hn];push_cast;ring
  have hSquare(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):E.T (ξ t)=(actualProperPath α).extend t:=by
    exact B.uniq isPreconnected_Ioo (E.d.continuousOn.comp ξc ξm)
      (actualProperPath α).continuous_extend.continuousOn (E.m.comp ξm)
      (fun u hu=>(E.c _ (ξm hu)).trans (ξP u hu)) ht₀ (by change E.T (ξ t₀)=_;rw [hξ₀,hwT]) t ht
  have hPer:∀z∈S h,∀j:ℤ,E.T (z+j)=E.T z+j:=by
    intro z hz j
    have hp:∀z∈S h,E.T (z+1)=E.T z+(1:ℤ):=by simpa using E.per
    simpa using actual_peripheral_lift_int_shift hp z hz j
  have hLocal( t:ℝ)(ht:t∈Ioo (0:ℝ) 1)(ht':(actualProperPath α).extend t∈S τ):ξ t∈S r:=by
    obtain ⟨v,hv,hvT⟩:=hCov ht'
    have hvP:P v=γ t:=(E.c _ ⟨hv.1,hv.2.trans hrh⟩).symm.trans (congrArg Q hvT)
    obtain ⟨j,hj⟩:=hFib v ⟨hv.1,hv.2.trans hrh⟩ (ξ t) (ξm ht) (hvP.trans (ξP t ht).symm)
    have he:=hPer v ⟨hv.1,hv.2.trans hrh⟩ j
    rw [←hj,hSquare t ht,hvT] at he
    have hJ:(j:ℂ)=0:=by linear_combination -he
    have hj0:j=0:=by exact_mod_cast hJ
    rw [hj,hj0]
    simpa using hv
  -- The actual reflected lower map supplies the true continuous
  -- inverse across the chosen low ordinary boundary mark.
  have hSub:S r⊆S h:=fun z hz=>⟨hz.1,hz.2.trans hrh⟩
  have hUniform:∀η>0,∃δ>0,∀z∈S h,z.im<δ→(E.T z).im<η:=by
    apply actual_reflected_inverse_low (h:=h) (k:=h) (R:=E.T) (e:=1) (by norm_num)
    · simpa using E.per
    · exact fun x=>⟨E.k x,E.low x⟩
  obtain ⟨G,b,Gc,Gd,Gi,GE,Gneg,bc,bm,bp,Gax,hGL⟩:=actual_reflected_peripheral_boundary hr
    (e:=1) (by norm_num) (E.d.mono hSub) (E.m.comp hSub) hTi
    (fun z hz=>by simpa using E.per z (hSub hz)) (fun η hη=>by
      obtain ⟨δ,hδ,hδL⟩:=hUniform η hη
      exact ⟨δ,hδ,fun z hz hzi=>hδL z (hSub hz) hzi⟩)
  obtain ⟨x,hx⟩:=actual_periodic_real_cover_surjective (e:=1) (by norm_num) bc bp (α.path 0).re
  let V:=invFunOn E.T (S r)
  have hV:∀z∈S r,V (E.T z)=z:=hTi.leftInvOn_invFunOn
  have hInv:=actual_reflected_cover_inverse_mark (k:=k) hr hV Gd Gi GE Gneg Gax x
  have hInv':Tendsto (V∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
    rw [hx] at hInv
    exact hInv.comp hNear
  have hξL:Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
    refine hInv'.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos,hLow] with t ht ht'
    change V ((actualProperPath α).extend t)=ξ t
    rw [←hSquare t ht]
    exact hV _ (hLocal t ht ht')
  refine ⟨ξ,ξc,ξm,ξP,⟨x,tendsto_nhdsWithin_iff.mpr ⟨hξL,?_⟩⟩⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  exact ξm ht

end GeneralMultibrot.ActualALLocalAccessFromGlobal
