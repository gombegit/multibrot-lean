/- AL6.5 true physical backward access through a prescribed
outer gate point. Start at the actual regular outer endpoint and
follow the polynomial covering on (0,1]; the complete lower
endpoint is recovered from polynomial properness and finite
fibers, even if it is critical. -/
module
public import GeneralMultibrot.PolynomialCovering
public import GeneralMultibrot.CanonicalActualIteratePhysicalCompletion

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalActualIteratePhysicalCompletion
noncomputable section
namespace GeneralMultibrot.ActualALAccessLiftFromCap
set_option maxHeartbeats 2000000

theorem actual_iterate_access_lift_from_cap {d n:ℕ}(hd:2≤d)(c:ℂ)
    {p q z:ℂ}(γ:Path p q)
    (hAvoid:∀t:I,0<t→γ t∉criticalValueSet d c n)
    (hz:(criticalIter d c)^[n] z=q):
    ∃p':ℂ,∃β:Path p' z,(∀t:I,(criticalIter d c)^[n] (β t)=γ t)∧
      (Injective γ→Injective β):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let V:=(criticalValueSet d c n)ᶜ
  let U:=F⁻¹'V
  let f:U→V:=fun u=>⟨F u,u.2⟩
  have hCov:IsCoveringMap f:=(iterate_isCoveringMapOn hd c n).isCoveringMap_restrictPreimage
  let D:=Ioc (0:ℝ) 1
  let t₁:D:=⟨1,one_pos,le_rfl⟩
  haveI:ContractibleSpace D:=(convex_Ioc (0:ℝ) 1).contractibleSpace ⟨1,t₁.2⟩
  haveI:LocallyPathConnectedSpace D:=(convex_Ioc (0:ℝ) 1).locallyPathConnectedSpace
  let ι:D→I:=fun t=>⟨t.1,t.2.1.le,t.2.2⟩
  have hι:Continuous ι:=continuous_subtype_val.subtype_mk _
  let G:C(D,V):=⟨fun t=>⟨γ (ι t),hAvoid _ t.2.1⟩,(γ.continuous.comp hι).subtype_mk _⟩
  have hzU:z∈U:=by change (criticalIter d c)^[n] z∈V;rw [hz,←γ.target];exact hAvoid _ (by simp)
  let z₁:U:=⟨z,hzU⟩
  have hEq:f z₁=G t₁:=by apply Subtype.ext;change F z=γ (1:I);rw [γ.target];exact hz
  obtain ⟨L,⟨hL1,hL⟩,-⟩:=hCov.existsUnique_continuousMap_lifts G t₁ z₁ hEq
  classical
  let ζ:ℝ→ℂ:=fun t=>if ht:t∈D then (L ⟨t,ht⟩:ℂ) else z
  have hζ(t:ℝ)(ht:t∈D):ζ t=L ⟨t,ht⟩:=dif_pos ht
  have hζc:ContinuousOn ζ D:=by
    rw [continuousOn_iff_continuous_domRestrict]
    exact L.continuous.subtype_val.congr (fun t=>(hζ _ t.2).symm)
  have hζP(t:ℝ)(ht:t∈Ioo (0:ℝ) 1):F (ζ t)=γ.extend t:=by
    have hv:t∈D:=⟨ht.1,ht.2.le⟩
    rw [hζ t hv,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact congrArg Subtype.val (congrFun hL ⟨t,hv⟩)
  obtain ⟨p',q',β,hp',hq',hβ,hF⟩:=actual_complete_given_iterated_inverse_gap hd c n γ
    (hζc.mono (Ioo_subset_Ioc_self)) hζP
  have hζ1:ζ 1=z:=by
    rw [hζ 1 t₁.2]
    exact congrArg Subtype.val hL1
  have hζL:Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 z):=by
    have he:𝓝[<] (1:ℝ)≤𝓝[D] 1:=by
      rw [nhdsWithin_le_iff]
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact ⟨ht.1,ht.2.le⟩
    have h1:D.Nonempty:=⟨1,t₁.2⟩
    exact hζ1 ▸ ((hζc (1:ℝ) t₁.2).mono_left he)
  have hβL:Tendsto β.extend (𝓝[<] (1:ℝ)) (𝓝 q'):=by
    simpa only [Path.extend_one] using (β.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hβZ:Tendsto β.extend (𝓝[<] (1:ℝ)) (𝓝 z):=by
    refine hζL.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hβ ⟨t,ht.1.le,ht.2.le⟩ ⟨ht.1,ht.2⟩).symm
  have hEnd:q'=z:=tendsto_nhds_unique hβL hβZ
  subst q'
  exact ⟨p',β,hF,fun hi s t he=>hi ((hF s).symm.trans ((congrArg F he).trans (hF t)))⟩

end GeneralMultibrot.ActualALAccessLiftFromCap
