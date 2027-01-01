/- True reciprocal marked topological lift, with the exact single
integer shift fixed by composing two actual whole-domain
homeomorphic transports and comparing at their common low end.
Reconstructed source pending kernel verification. -/
module
public import GeneralMultibrot.ActualALTopologicalClassDictionary
public import GeneralMultibrot.ActualALActualHybridEndMap

@[expose] public section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.ActualALTopologicalEndTransport
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2500000

private theorem axis_vertical_into_strip {h:ℝ}(hh:0<h)(x:ℝ):
    Tendsto (fun t:ℝ=>(x:ℂ)+(t:ℂ)*I) (𝓝[>] 0) (𝓝[S h] (x:ℂ)):=by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have h:Continuous (fun t:ℝ=>(x:ℂ)+(t:ℂ)*I):=by fun_prop
    simpa using h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ)≤𝓝 0)
  · filter_upwards [Ioo_mem_nhdsGT hh] with t ht
    simpa [S] using ht

theorem topological_transport_low_within {P Q J:ℂ→ℂ}{h k:ℝ}
    (T:TopologicalEndTransport P Q J h k)(x:ℝ):
    Tendsto T.T (𝓝[S h] (x:ℂ)) (𝓝[S k] (T.b x:ℂ)):=by
  refine tendsto_nhdsWithin_iff.mpr ⟨T.low x,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact T.maps hz

theorem actual_AL_aligned_topological_inverse {X Y:Set ℂ}{N N':Filter ℂ}
    {P Q:ℂ→ℂ}{h k:ℝ}{J:ℂ≃ₜℂ}
    (A:AF X N P h)(B:AF Y N' Q k)
    (T:TopologicalEndTransport P Q J h k)(U:TopologicalEndTransport Q P J.symm k h):
    ∃R:TopologicalEndTransport Q P J.symm k h,
      (∀z∈S h,R.T (T.T z)=z)∧(∀z∈S k,T.T (R.T z)=z)∧
      (∀x:ℝ,R.b (T.b x)=x)∧(∀x:ℝ,T.b (R.b x)=x):=by
  let γ:ℝ→ℂ:=fun t=>(t:ℂ)*I
  have hγ:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝[S h] (0:ℂ)):=by simpa [γ] using axis_vertical_into_strip A.h_pos 0
  have hTγ:Tendsto (T.T∘γ) (𝓝[>] (0:ℝ)) (𝓝[S k] (T.b 0:ℂ)):=
    (topological_transport_low_within T 0).comp hγ
  have hUγ:Tendsto (U.T∘T.T∘γ) (𝓝[>] (0:ℝ)) (𝓝 (U.b (T.b 0):ℂ)):=
    (U.low (T.b 0)).comp hTγ
  obtain ⟨ε,hε,hLow⟩:=A.inj
  have hNear:∀ᶠ t:ℝ in 𝓝[>] 0,(U.T (T.T (γ t))).im<ε:=
    (continuous_im.continuousAt.tendsto.comp hUγ).eventually
      (Iio_mem_nhds (by simpa using hε))
  have hγNear:∀ᶠ t:ℝ in 𝓝[>] 0,γ t∈S h∧(γ t).im<ε:=by
    filter_upwards [Ioo_mem_nhdsGT (lt_min A.h_pos hε)] with t ht
    simpa [γ,S,lt_min_iff,and_assoc] using ht
  obtain ⟨t,ht,ht'⟩:=(hγNear.and hNear).exists
  let z₀:=γ t
  have hz₀:z₀∈S h:=ht.1
  have hProj(z:ℂ)(hz:z∈S h):P (U.T (T.T z))=P z:=by
    rw[U.phys _ (T.maps hz),T.phys _ hz,J.symm_apply_apply]
  obtain ⟨n,hn⟩:=hLow z₀ hz₀ _ (U.maps (T.maps hz₀)) ht.2 ht' (hProj _ hz₀).symm
  let R:TopologicalEndTransport Q P J.symm k h:=
    ⟨fun z=>U.T z-(n:ℂ),fun x=>U.b x-(n:ℝ),U.cont.sub continuousOn_const,
      fun z hz=>by simpa only [sub_eq_add_neg,Int.cast_neg] using CanonicalIdeal.add_mem (U.maps hz) (-n),
      by
        intro z hz
        change P (U.T z-(n:ℂ))=J.symm (Q z)
        rw[show U.T z-(n:ℂ)=U.T z+((-n:ℤ):ℂ) by push_cast;ring,A.per (U.maps hz),U.phys _ hz],
      by intro z hz;rw[U.period _ hz];ring,
      U.bc.sub continuous_const,
      fun x y he=>sub_lt_sub_right (U.bm he) _,
      fun x=>by obtain ⟨y,hy⟩:=U.bs (x+n);exact ⟨y,by dsimp;rw[hy];ring⟩,
      by intro x;rw[U.bp];ring,
      by
        intro x
        simpa [Complex.ofReal_sub] using (U.low x).sub ((tendsto_const_nhds:Tendsto (fun _ : ℂ=>(n:ℂ)) (𝓝[S k] (x:ℂ)) (𝓝 (n:ℂ))))⟩
  have hRT:∀z∈S h,R.T (T.T z)=z:=by
    refine A.uniq (convex_S h).isPreconnected (R.cont.comp T.cont T.maps) continuousOn_id
      (R.maps.comp T.maps) (fun z hz=>by rw[R.phys _ (T.maps hz),T.phys _ hz,J.symm_apply_apply]) hz₀ ?_
    change U.T (T.T z₀)-(n:ℂ)=z₀
    rw[hn]
    ring
  have hz':T.T z₀∈S k:=T.maps hz₀
  have hTR:∀z∈S k,T.T (R.T z)=z:=by
    refine B.uniq (convex_S k).isPreconnected (T.cont.comp R.cont R.maps) continuousOn_id
      (T.maps.comp R.maps) (fun z hz=>by rw[T.phys _ (R.maps hz),R.phys _ hz,J.apply_symm_apply]) hz' ?_
    rw[hRT _ hz₀]
  have hbRT(x:ℝ):R.b (T.b x)=x:=by
    let γx:ℝ→ℂ:=fun t=>(x:ℂ)+(t:ℂ)*I
    have hγx:=axis_vertical_into_strip A.h_pos x
    have he:Tendsto (R.T∘T.T∘γx) (𝓝[>] (0:ℝ)) (𝓝 (R.b (T.b x):ℂ)):=
      (R.low (T.b x)).comp ((topological_transport_low_within T x).comp hγx)
    have he':Tendsto (R.T∘T.T∘γx) (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
      refine (hγx.mono_right nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hγx.eventually (show S h∈𝓝[S h] (x:ℂ) from self_mem_nhdsWithin)] with t ht
      exact (hRT _ ht).symm
    exact Complex.ofReal_injective (tendsto_nhds_unique he he')
  have hbTR(x:ℝ):T.b (R.b x)=x:=by
    obtain ⟨y,rfl⟩:=T.bs x
    rw[hbRT]
  exact ⟨R,hRT,hTR,hbRT,hbTR⟩

end GeneralMultibrot.ActualALMeasuredSelection
