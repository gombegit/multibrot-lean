/- Private general-degree AL6.3. A genuine completed proper path
reversed through its actual second-end cover keeps the same physical
parametrization and exact finite lower/far coordinates, including
same-flower signed deck. Needed for actual suffix/whole replacements. -/
module
public import GeneralMultibrot.CanonicalActualWholeEssentialAvoidance

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 1700000

/-- Genuine reversed proper path in the actual target end transport. -/
theorem actual_reverse_proper_end {P P' T U:ℂ→ℂ}{h j e f:ℝ}
    (L:Lift P P' h j T U){J K:Set ℝ}(α:ProperIdealPath h 0 e J K)
    {x:ℝ}{z:ℂ}(hz:z.im=f)
    (hNear:Tendsto (T∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝[S j] z))
    (hFar:Tendsto (T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S j] (x:ℂ))):
    ∃β:ProperIdealPath j 0 f univ univ,β.path 0=(x:ℂ)∧β.path 1=z∧
      (∀t∈Ioo (0:I) 1,β.path (unitInterval.symm t)=T (α.path t))∧
      ∀t∈Ioo (0:I) 1,P' (β.path t)=P (α.path (unitInterval.symm t)):=by
  let a:ℝ→ℝ:=fun t=>1-t
  have ac:Continuous a:=by dsimp[a];fun_prop
  have am:MapsTo a (Ioo (0:ℝ) 1) (Ioo 0 1):=fun t ht=>⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
  have a0:Tendsto a (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [a] using ac.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_lt_self _ ht
  have a1:Tendsto a (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [a] using (ac.continuousAt (x:=(1:ℝ))).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr ht
  have hM:MapsTo (actualProperPath α).extend (Ioo 0 1) (S h):=by
    intro t ht
    rw[Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact α.interior _ ht
  let g:ℝ→ℂ:=T∘(actualProperPath α).extend∘a
  have gc:ContinuousOn g (Ioo 0 1):=L.d.continuousOn.comp ((actualProperPath α).continuous_extend.comp ac).continuousOn (hM.comp am)
  obtain ⟨β,h0,h1,hβ⟩:=actual_complete_strip_path (e:=0) (f:=f) gc (L.m.comp (hM.comp am))
    ((hFar.mono_right nhdsWithin_le_nhds).comp a0) ((hNear.mono_right nhdsWithin_le_nhds).comp a1) (by simp) hz
  have hEq(t:I)(ht:t∈Ioo (0:I) 1):β.path t=T (α.path (unitInterval.symm t)):=by
    rw [hβ t ht]
    change T ((actualProperPath α).extend (a (t:ℝ)))=T (α.path (unitInterval.symm t))
    have he:a (t:ℝ)∈Icc (0:ℝ) 1:=⟨(am ht).1.le,(am ht).2.le⟩
    rw [Path.extend_apply _ he]
    rfl
  refine ⟨β,h0,h1,?_,?_⟩
  · intro t ht
    have ht':unitInterval.symm t∈Ioo (0:I) 1:=by
      change 0<1-(t:ℝ)∧1-(t:ℝ)<1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    rw [hEq _ ht',unitInterval.symm_symm]
  · intro t ht
    have ht':unitInterval.symm t∈Ioo (0:I) 1:=by
      change 0<1-(t:ℝ)∧1-(t:ℝ)<1
      exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩
    rw [hEq t ht,L.c _ (α.interior _ ht')]

/-- Actual nontrivial reverse class, with its terminal coordinate
from the inverse far boundary map, not a new arbitrary mark. -/
theorem actual_reverse_nontrivial_proper {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h){J K:Set ℝ}(α:ProperIdealPath (h a.e) 0 (h a.e) J K)
    {x:ℝ}(hFar:Tendsto (a.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] (x:ℂ))):
    ∃β:ProperIdealPath (h a.f) 0 (h a.f) univ univ,β.path 0=(x:ℂ)∧
      (∀t∈Ioo (0:I) 1,β.path (unitInterval.symm t)=a.T (α.path t))∧
      ∀t∈Ioo (0:I) 1,P a.f (β.path t)=P a.e (α.path (unitInterval.symm t)):=by
  obtain ⟨r,_,_,_,hr,_⟩:=actual_far_boundary_both H (a.rev H.pos)
  let z:ℂ:=(r (α.path 0).re:ℂ)+(h a.f:ℂ)*Complex.I
  have hNear:Tendsto (a.T∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝[S (h a.f)] z):=
    (hr (α.path 0).re).comp (actual_proper_lower_start_limit α)
  obtain ⟨β,h0,_,hRev,hP⟩:=actual_reverse_proper_end a.L α (z:=z) (f:=h a.f) (by simp[z]) hNear hFar
  exact ⟨β,h0,hRev,hP⟩

end GeneralMultibrot.CanonicalFullContinuum
