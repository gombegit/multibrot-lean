/- Private general-degree AL6.3. Complete the GIVEN actual
aligned inverse strip path physically at both ends (even critical),
then its true low-end limits pin the selected compact islands.
No ordinary boundary continuity or independently selected
inverse branch. The actual target marked-vertex avoidance
automatically excludes every source preimage marked cusp. -/
module
public import GeneralMultibrot.CanonicalActualInversePhysicalCompletion
public import GeneralMultibrot.CanonicalActualALEssentialPhysicalCollars

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2100000

theorem actual_AL_completed_aligned_inverse {d:ℕ}(hd:2≤d)(c:ℂ)
    {Y A A' M M' N N':Set ℂ}(hA:IsCompact A)(hA':IsCompact A')
    {P P' T U:ℂ→ℂ}{h j e:ℝ}(B:AF Y (𝓝ˢ A) P h)(B':AF Y (𝓝ˢ A') P' j)
    (L:Lift P P' h j T U){J K:Set ℝ}(β:ProperIdealPath h 0 e J K)
    {x:ℝ}(hFar:Tendsto (T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝[S j] (x:ℂ)))
    (γ:C(I,ℂ))(hγ:∀t∈Ioo (0:I) 1,criticalIter d c (P (β.path t))=γ t)
    (hM:MapsTo (criticalIter d c) M N)(hM':MapsTo (criticalIter d c) M' N')
    (hN:γ 0∉N)(hN':γ 1∉N'):
    ∃p∈A,∃q∈A',∃η:Path p q,p∉M∧q∉M'∧
      (∀t∈Ioo (0:I) 1,η t=P (β.path t))∧∀t:I,criticalIter d c (η t)=γ t:=by
  let ζ:ℝ→ℂ:=P∘(actualProperPath β).extend
  let γ' : Path (γ 0) (γ 1):=⟨γ,rfl,rfl⟩
  have hβint:MapsTo (actualProperPath β).extend (Ioo 0 1) (S h):=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact β.interior _ ht
  have hζ:ContinuousOn ζ (Ioo 0 1):=B.diff.continuousOn.comp (actualProperPath β).continuous_extend.continuousOn hβint
  have hF:∀t∈Ioo (0:ℝ) 1,criticalIter d c (ζ t)=γ'.extend t:=by
    intro t ht
    change criticalIter d c (P ((actualProperPath β).extend t))=γ'.extend t
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩,Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hγ _ ht
  obtain ⟨p,q,η,hp,hq,hη,hAll⟩:=actual_complete_given_inverse_gap hd c γ' hζ hF
  have hηP(t:I)(ht:t∈Ioo (0:I) 1):η t=P (β.path t):=by
    rw [hη t ht]
    change P ((actualProperPath β).extend (t:ℝ))=P (β.path t)
    rw [Path.extend_apply _ t.2]
    rfl
  have hP0:Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 p):=by
    refine (show Tendsto η.extend (𝓝[>] (0:ℝ)) (𝓝 p) from by
      simpa [Path.extend_zero] using η.continuous_extend.continuousAt.tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact hη _ ht
  have hP1:Tendsto (P'∘T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝 q):=by
    refine (show Tendsto η.extend (𝓝[<] (1:ℝ)) (𝓝 q) from by
      simpa [Path.extend_one] using (η.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    change η ⟨t,ht.1.le,ht.2.le⟩=P' (T ((actualProperPath β).extend t))
    rw [L.c _ (hβint ht)]
    exact hη _ ht
  have hpA:=actual_completed_low_limit_mem_island hA B (x:=((β.path 0).re:ℂ)) (by simp)
    (actual_proper_lower_start_limit β) hP0
  have hqA:=actual_completed_low_limit_mem_island hA' B' (x:=(x:ℂ)) (by simp) hFar hP1
  exact ⟨p,hpA,q,hqA,η,fun he=>hN (hp ▸ hM he),fun he=>hN' (hq ▸ hM' he),hηP,hAll⟩

end GeneralMultibrot.CanonicalFullContinuum
