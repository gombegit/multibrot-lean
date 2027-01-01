/- Private general-degree Multibrot AL3.0/6.3. Exact uniqueness of
intrinsic oriented class data of one literal physical proper path.
Near/far deck shifts are reconstructed from genuine covering and
actual lower collar limits, never inferred from a projected endpoint.
-/
module
public import GeneralMultibrot.CanonicalActualALClassType
public import GeneralMultibrot.CanonicalActualIntrinsicInverseAvoidance
public import GeneralMultibrot.CanonicalActualSortedDeckIndex

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualALClassType GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.CanonicalActualSortedDeckIndex GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
noncomputable section
namespace GeneralMultibrot.CanonicalActualIntrinsicPathUniqueness
set_option maxHeartbeats 2400000

/-- Same physical completed proper path and a common actual low
approach force the same end and one exact integer deck shift. -/
theorem actual_equal_low_lifts {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){i j:ι}{g k:I→ℂ}
    (gc:ContinuousOn g (Ioo (0:I) 1))(kc:ContinuousOn k (Ioo (0:I) 1))
    (gm:MapsTo g (Ioo (0:I) 1) (S (h i)))(km:MapsTo k (Ioo (0:I) 1) (S (h j)))
    (hp:∀t∈Ioo (0:I) 1,P i (g t)=P j (k t))
    (hLow:∀ε>0,∃t∈Ioo (0:I) 1,(g t).im<ε∧(k t).im<ε):
    i=j∧∃n:ℤ,∀t∈Ioo (0:I) 1,k t=g t+n:=by
  have he:=actual_AL_same_low_path_end H gm km hp hLow
  refine ⟨he,?_⟩
  subst j
  exact actual_AL_pin_path_deck (H.af i) gc kc gm km hp hLow

/-- The first endpoints of equal physical paths fix the actual
starting end and the full near-coordinate deck displacement,
including the continuous ideal endpoints. -/
theorem actual_equal_proper_initial_deck {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){i j:ι}{e f:ℝ}{J K J' K':Set ℝ}
    (α:ProperIdealPath (h i) 0 e J K)(β:ProperIdealPath (h j) 0 f J' K')
    (hp:∀t∈Ioo (0:I) 1,P i (α.path t)=P j (β.path t)):
    i=j∧∃n:ℤ,∀t:I,β.path t=α.path t+n:=by
  have hLow:=actual_AL_low_pair_from_limits ((actual_proper_lower_start_limit α).mono_right nhdsWithin_le_nhds)
    ((actual_proper_lower_start_limit β).mono_right nhdsWithin_le_nhds) (Ioo_mem_nhdsGT one_pos)
  have hLow':∀ε>0,∃t∈Ioo (0:I) 1,(α.path t).im<ε∧(β.path t).im<ε:=by
    intro ε hε
    obtain ⟨t,ht,ha,hb⟩:=hLow ε hε
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at ha hb
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,⟨ht.1,ht.2⟩,ha,hb⟩
  obtain ⟨he,n,hn⟩:=actual_equal_low_lifts H α.path.continuous.continuousOn β.path.continuous.continuousOn
    α.interior β.interior hp hLow'
  let C:Set I:={t|β.path t=α.path t+n}
  have hC:IsClosed C:=isClosed_eq β.path.continuous (α.path.continuous.add continuous_const)
  have hCl:closure (Ioo (0:I) 1)⊆C:=closure_minimal hn hC
  rw [closure_Ioo (by norm_num:(0:I)≠1)] at hCl
  exact ⟨he,n,fun t=>hCl ⟨unitInterval.nonneg t,unitInterval.le_one t⟩⟩

/-- Both lower coordinates of two actual nontrivial marked lifts
of the same physical path determine the exact analytic transition
change by TWO integer shifts. The actual far limits fix the second
end and the terminal real offset, independently of initial choice.
-/
theorem actual_equal_nontrivial_path_decks {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a b:Arc P h){J K J' K':Set ℝ}
    (α:ProperIdealPath (h a.e) 0 (h a.e) J K)(β:ProperIdealPath (h b.e) 0 (h b.e) J' K')
    (hp:∀t∈Ioo (0:I) 1,P a.e (α.path t)=P b.e (β.path t))
    {x y:ℝ}(hα:Tendsto (a.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] (x:ℂ)))
    (hβ:Tendsto (b.T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h b.f)] (y:ℂ))):
    a.e=b.e∧a.f=b.f∧∃n m:ℤ,
      (β.path 0).re=(α.path 0).re+n∧y=x+m∧
      ∀z∈S (h a.e),b.T (z+n)=a.T z+m:=by
  obtain ⟨he,n,hn⟩:=actual_equal_proper_initial_deck H α β hp
  have hFarLow:=actual_AL_low_pair_from_limits (hα.mono_right nhdsWithin_le_nhds)
    (hβ.mono_right nhdsWithin_le_nhds) (Ioo_mem_nhdsLT one_pos)
  have hFarLow':∀ε>0,∃t∈Ioo (0:I) 1,(a.T (α.path t)).im<ε∧(b.T (β.path t)).im<ε:=by
    intro ε hε
    obtain ⟨t,ht,ha,hb⟩:=hFarLow ε hε
    change (a.T ((actualProperPath α).extend t)).im<ε at ha
    change (b.T ((actualProperPath β).extend t)).im<ε at hb
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩] at ha hb
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,⟨ht.1,ht.2⟩,ha,hb⟩
  have hFarPhys(t:I)(ht:t∈Ioo (0:I) 1):P a.f (a.T (α.path t))=P b.f (b.T (β.path t)):=by
    rw [a.L.c _ (α.interior t ht),b.L.c _ (β.interior t ht),hp t ht]
  obtain ⟨hf,m,hm⟩:=actual_equal_low_lifts H
    (a.L.d.continuousOn.comp α.path.continuous.continuousOn α.interior)
    (b.L.d.continuousOn.comp β.path.continuous.continuousOn β.interior)
    (a.L.m.comp α.interior) (b.L.m.comp β.interior) hFarPhys hFarLow'
  have hy:y=x+m:=by
    have hL: Tendsto (fun t:ℝ=>a.T ((actualProperPath α).extend t)+(m:ℂ)) (𝓝[<] (1:ℝ)) (𝓝 ((x:ℂ)+m)):=
      (hα.mono_right nhdsWithin_le_nhds).add_const _
    have hR:Tendsto (fun t:ℝ=>b.T ((actualProperPath β).extend t)) (𝓝[<] (1:ℝ)) (𝓝 ((x:ℂ)+m)):=by
      refine hL.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact (hm ⟨t,ht.1.le,ht.2.le⟩ ht).symm
    have hyC:=tendsto_nhds_unique (hβ.mono_right nhdsWithin_le_nhds) hR
    simpa using congrArg Complex.re hyC
  have hx₀:(β.path 0).re=(α.path 0).re+n:=by simpa using congrArg Complex.re (hn 0)
  have hMaps:MapsTo (fun z:ℂ=>z+n) (S (h a.e)) (S (h b.e)):=by
    rw [←he]
    exact fun z hz=>CanonicalIdeal.add_mem hz n
  have hDom:MapsTo (fun z=>b.T (z+n)) (S (h a.e)) (S (h b.f)):=b.L.m.comp hMaps
  have hDom':MapsTo (fun z=>a.T z+m) (S (h a.e)) (S (h b.f)):=by
    rw [←hf]
    exact fun z hz=>CanonicalIdeal.add_mem (a.L.m hz) m
  let t₀:I:=⟨1/2,by norm_num,by norm_num⟩
  have ht₀:t₀∈Ioo (0:I) 1:=by
    constructor
    · change (0:ℝ)<1/2;norm_num
    · change (1/2:ℝ)<1;norm_num
  have hAt:b.T (α.path t₀+n)=a.T (α.path t₀)+m:=by
    rw [←hn t₀]
    exact hm t₀ ht₀
  refine ⟨he,hf,n,m,hx₀,hy,?_⟩
  apply (H.af b.f).uniq (convex_S (h a.e)).isPreconnected
    (b.L.d.continuousOn.comp (continuous_id.add continuous_const).continuousOn hMaps)
    (a.L.d.continuousOn.add continuousOn_const) hDom _ (α.interior t₀ ht₀) hAt
  intro z hz
  change P b.f (b.T (z+n))=P b.f (a.T z+m)
  rw [b.L.c _ (hMaps hz),←hf,(H.af a.f).per (a.L.m hz) m,a.L.c _ hz,←he,(H.af a.e).per hz n]

end GeneralMultibrot.CanonicalActualIntrinsicPathUniqueness
