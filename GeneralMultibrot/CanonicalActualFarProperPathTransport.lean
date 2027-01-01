/-
Private general-degree Multibrot AL6.1. A genuine nontrivial
marked proper path over a source flower has an actual proper
image in the target flower arc identified by the exact commuting
two-end lift square. Its initial real mark and terminal far mark
are transported exactly, and the target projection is the true
image of the ORIGINAL physical curve at every open parameter.
No substitute target path or arbitrary deck choice is allowed.
-/
module
public import GeneralMultibrot.CanonicalActualKnownSideSquare
public import GeneralMultibrot.CanonicalActualSewnSmallGapTransfer

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualFarMarkIdentity
noncomputable section
namespace GeneralMultibrot.CanonicalActualFarProperPathTransport
set_option maxHeartbeats 2200000

/-- Actual proper marked far-side path reception under the actual
width-comparison square. This proves image-class identification,
not simply an existential inequality for an unrelated rectangle. -/
theorem actual_transport_proper_far_path {ι:Type*}{Y Y':Set ℂ}{N N':ι→Filter ℂ}
    {P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}(H:Sys Y N P h)(K:Sys Y' N' Q k)
    (a:Arc P h)(b:Arc Q k)(he:b.e=a.e)(hf:b.f=a.f)
    (U:EndTransport (P a.e) (Q a.e) J (h a.e) (k a.e))
    (V:EndTransport (P a.f) (Q a.f) J (h a.f) (k a.f))
    (hSq:∀z∈S (h a.e),b.T (U.T z)=V.T (a.T z))
    {r r':ℝ→ℝ}
    (hr:∀x:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*Complex.I)))
    (hr':∀x:ℝ,Tendsto b.T' (𝓝[S (k a.f)] (x:ℂ)) (𝓝[S (k a.e)] ((r' x:ℂ)+k a.e*Complex.I)))
    {A B:Set ℝ}(β:ProperIdealPath (h a.e) 0 (h a.e) A B)
    {y:ℝ}(hy:β.path 1=(r y:ℂ)+h a.e*Complex.I):
    ∃γ:ProperIdealPath (k a.e) 0 (k a.e) univ univ,
      γ.path 0=(U.k (β.path 0).re:ℂ)∧
      γ.path 1=(r' (V.k y):ℂ)+k a.e*Complex.I∧
      ∀t∈Ioo (0:I) 1,Q a.e (γ.path t)=J (P a.e (β.path t)):=by
  obtain ⟨r₀,_,_,_,hR₀,hInv⟩:=actual_far_boundary_both H a
  have hEq:r=r₀:=actual_far_boundary_mark_eq (H.pos a.f) hr hR₀
  rw [←hEq] at hInv
  let p:=actualProperPath β
  let g:ℝ→ℂ:=U.T∘p.extend
  have hm:MapsTo p.extend (Ioo 0 1) (S (h a.e)):=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact β.interior ⟨t,ht.1.le,ht.2.le⟩ ht
  have gc:ContinuousOn g (Ioo 0 1):=U.d.continuousOn.comp p.continuous_extend.continuousOn hm
  have h0:β.path 0=((β.path 0).re:ℂ):=by apply Complex.ext <;> simp [β.start.2]
  have p0:Tendsto p.extend (𝓝[>] (0:ℝ)) (𝓝[S (h a.e)] ((β.path 0).re:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ep:p.extend 0=((β.path 0).re:ℂ):=by rw [Path.extend_zero];exact h0
      have hl:=p.continuous_extend.continuousAt (x:=(0:ℝ)).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      rwa [ep] at hl
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using hm ht
  have p1:Tendsto p.extend (𝓝[<] (1:ℝ)) (𝓝[S (h a.e)] ((r y:ℂ)+h a.e*Complex.I)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ep:p.extend 1=((r y:ℂ)+h a.e*Complex.I):=by rw [Path.extend_one];exact hy
      have hl:=p.continuous_extend.continuousAt (x:=(1:ℝ)).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      rwa [ep] at hl
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using hm ht
  have hTarget:Tendsto (V.T∘a.T∘p.extend) (𝓝[<] (1:ℝ)) (𝓝[S (k a.f)] (V.k y:ℂ)):=by
    have hA:= (hInv y).comp p1
    refine tendsto_nhdsWithin_iff.mpr ⟨(V.low y).comp hA,?_⟩
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using V.m (a.L.m (hm ht))
  have g1:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 ((r' (V.k y):ℂ)+k a.e*Complex.I)):=by
    refine (((hr' (V.k y)).mono_right nhdsWithin_le_nhds).comp hTarget).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
    change b.T' (V.T (a.T (p.extend t)))=U.T (p.extend t)
    rw [←hSq _ (hm ht)]
    exact b.L.l _ (by rw [he];exact U.m (hm ht))
  obtain ⟨γ,hγ0,hγ1,hγ⟩:=actual_complete_strip_path (e:=0) (f:=k a.e) gc (U.m.comp hm)
    ((U.low (β.path 0).re).comp p0) g1 (by simp) (by simp)
  refine ⟨γ,hγ0,hγ1,?_⟩
  intro t ht
  rw [hγ t ht]
  change Q a.e (U.T (p.extend t))=J (P a.e (β.path t))
  rw [Path.extend_apply _ t.2]
  exact U.c _ (β.interior t ht)

end GeneralMultibrot.CanonicalActualFarProperPathTransport
