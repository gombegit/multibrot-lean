/- Private general-degree Multibrot AL6.3. Join two genuinely
completed lower access germs in the same fine marked side, keeping
their actual initial physical tails and exact ideal coordinates.
The small connector is in one physical collar, not the selected
vertical-avoiding domain (the endpoint slide may cross that vertical). -/
module
public import GeneralMultibrot.CanonicalActualEssentialPrefixSlide

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
set_option maxHeartbeats 2100000

/-- Exact genuine same-side connector in a low physical collar.
Both endpoint phases continue to be the original actual ones. -/
theorem actual_two_lower_prefix_connector {h e f:ℝ}{P θ:ℂ→ℂ}
    {J L J' L':Set ℝ}(α:ProperIdealPath h 0 e J L)(β:ProperIdealPath h 0 f J' L')
    {l u τ:ℝ}(hτ:0<τ)(hx:(α.path 0).re∈Ioo l u)(hy:(β.path 0).re∈Ioo l u)
    {q q':ℂ}
    (hA:Tendsto (θ∘P∘(actualProperPath α).extend) (𝓝[>] (0:ℝ)) (𝓝 q))
    (hB:Tendsto (θ∘P∘(actualProperPath β).extend) (𝓝[>] (0:ℝ)) (𝓝 q')):
    ∃γ:ProperIdealPath h 0 0 (Ioo l u) (Ioo l u),
      γ.path 0=α.path 0∧γ.path 1=β.path 0∧
      (∀t∈Ioo (0:I) 1,γ.path t∈lowRect l u τ)∧
      Tendsto (θ∘P∘(actualProperPath γ).extend) (𝓝[>] (0:ℝ)) (𝓝 q)∧
      Tendsto (θ∘P∘(actualProperPath γ).extend) (𝓝[<] (1:ℝ)) (𝓝 q'):=by
  obtain ⟨s,hs,hsRect⟩:=actual_truncate_lower_path_low_rect α hτ hx
  obtain ⟨t,ht,htRect⟩:=actual_truncate_lower_path_low_rect β hτ hy
  let D:=S h∩lowRect l u τ
  have hD:Convex ℝ D:=(convex_S h).inter (lowRect_convex l u τ)
  let a:Path (α.path 0) (α.path s):=(actualProperPath α).subpath 0 s
  let b:Path (β.path t) (β.path 0):=(actualProperPath β).subpath t 0
  let μ:Path (α.path s) (β.path t):=Path.segment _ _
  have hTime {v:I}(hv:v∈Ioo (0:I) 1){r:I}(hz:0<r):
      Icc.convexComb (0:I) v r∈Ioo (0:I) 1∧Icc.convexComb (0:I) v r∈Ioc (0:I) v:=by
    have h0:0<Icc.convexComb (0:I) v r:=by
      change 0<((Icc.convexComb (0:I) v r:I):ℝ)
      rw [Icc.coe_convexComb,show ((0:I):ℝ)=0 from rfl,mul_zero,zero_add]
      exact mul_pos hz hv.1
    have h1:=Icc.convexComb_le (show (0:I)≤v from v.2.1) r
    exact ⟨⟨h0,h1.trans_lt hv.2⟩,h0,h1⟩
  have ha(r:I)(hr:0<r):a r∈D:=by
    change α.path (Icc.convexComb 0 s r)∈D
    exact ⟨α.interior _ (hTime hs hr).1,hsRect _ (hTime hs hr).2⟩
  have hb(r:I)(hr:r<1):b r∈D:=by
    have hEq:Icc.convexComb t (0:I) r=Icc.convexComb (0:I) t (unitInterval.symm r):=by
      apply Subtype.ext
      rw [Icc.coe_convexComb,Icc.coe_convexComb]
      change (1-(r:ℝ))*(t:ℝ)+(r:ℝ)*0=(1-(1-(r:ℝ)))*0+(1-(r:ℝ))*(t:ℝ)
      ring
    change β.path (Icc.convexComb t 0 r)∈D
    rw [hEq]
    have h0:0<unitInterval.symm r:=by change 0<1-(r:ℝ);exact sub_pos.mpr hr
    exact ⟨β.interior _ (hTime ht h0).1,htRect _ (hTime ht h0).2⟩
  have hμ(r:I):μ r∈D:=hD.segment_subset ⟨α.interior s hs,hsRect s ⟨hs.1,le_rfl⟩⟩
    ⟨β.interior t ht,htRect t ⟨ht.1,le_rfl⟩⟩ (by rw [←Path.range_segment];exact mem_range_self _)
  have hA':Tendsto ((θ∘P)∘a.extend) (𝓝[>] (0:ℝ)) (𝓝 q):=by
    refine (hA.comp (actual_positive_scale_lower_nhds hs.1)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
    have hsr:(s:ℝ)*r∈Icc (0:ℝ) 1:=⟨mul_nonneg s.2.1 hr.1.le,
      (mul_le_of_le_one_right s.2.1 hr.2.le).trans s.2.2⟩
    change θ (P ((actualProperPath α).extend ((s:ℝ)*r)))=θ (P (a.extend r))
    rw [Path.extend_apply _ hsr,Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    congr 2
    change α.path ⟨(s:ℝ)*r,hsr⟩=α.path (Icc.convexComb (0:I) s ⟨r,hr.1.le,hr.2.le⟩)
    congr 1
    apply Subtype.ext
    rw [Icc.coe_convexComb]
    change (s:ℝ)*r=(1-r)*0+r*(s:ℝ)
    ring
  have hScale:Tendsto (fun r:ℝ=>(t:ℝ)*(1-r)) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)):=by
    refine (actual_positive_scale_lower_nhds ht.1).comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc:Continuous (fun r:ℝ=>1-r):=by fun_prop
      simpa using hc.continuousAt.tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact sub_pos.mpr hr
  have hB':Tendsto ((θ∘P)∘b.extend) (𝓝[<] (1:ℝ)) (𝓝 q'):=by
    refine (hB.comp hScale).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT one_pos] with r hr
    have htr:(t:ℝ)*(1-r)∈Icc (0:ℝ) 1:=⟨mul_nonneg t.2.1 (sub_nonneg.mpr hr.2.le),
      (mul_le_of_le_one_right t.2.1 (by linarith[hr.1])).trans t.2.2⟩
    change θ (P ((actualProperPath β).extend ((t:ℝ)*(1-r))))=θ (P (b.extend r))
    rw [Path.extend_apply _ htr,Path.extend_apply _ ⟨hr.1.le,hr.2.le⟩]
    congr 2
    change β.path ⟨(t:ℝ)*(1-r),htr⟩=β.path (Icc.convexComb t (0:I) ⟨r,hr.1.le,hr.2.le⟩)
    congr 1
    apply Subtype.ext
    rw [Icc.coe_convexComb]
    change (t:ℝ)*(1-r)=(1-r)*(t:ℝ)+r*0
    ring
  obtain ⟨γ,hγ,hγ0,hγ1,_,_,_⟩:=actual_physical_prefix_phase_splice a μ b ha hμ hb hA' hB'
  let γ':ProperIdealPath h 0 0 (Ioo l u) (Ioo l u):=
    ⟨γ.toContinuousMap,fun r hr=>(hγ r hr).1,by rw[show γ.toContinuousMap 0=α.path 0 from γ.source];exact ⟨hx,α.start.2⟩,
      by rw[show γ.toContinuousMap 1=β.path 0 from γ.target];exact ⟨hy,β.start.2⟩⟩
  exact ⟨γ',γ.source,γ.target,fun r hr=>(hγ r hr).2,hγ0,hγ1⟩

end GeneralMultibrot.CanonicalFullContinuum
