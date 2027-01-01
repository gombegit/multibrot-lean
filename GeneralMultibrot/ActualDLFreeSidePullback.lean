/-
An actual free ordinary side pulls back to a free side of the true
compact inverse obstacle. The argument uses all approaching
sequences, genuine local complete invariance and the same reflected
cover map; a finite arbitrary ray subset is not enough.
-/
module
public import GeneralMultibrot.ActualDLFilteredOrdinaryAccess
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDLFilteredOrdinaryAccess
namespace GeneralMultibrot.ActualDLFreeSidePullback
set_option maxHeartbeats 1100000

/-- All physical points of a compact obstacle approaching a unit
ordinary direction must eventually enter every open neighborhood of
the actual petal. This uses only actual exterior chart and compactness. -/
theorem actual_compact_obstacle_approach_mem {K T X:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ)(hT:IsCompact T)(hX:IsOpen X)(hKX:K⊆X)
    {ι:Type*}{l:Filter ι}{γ:ι→ℂ}{p:ℂ}(hp:‖p‖=1)
    (hγ:∀ᶠ i in l,γ i∈T\K)(hLim:Tendsto (θ∘γ) l (𝓝 p)):
    ∀ᶠ i in l,γ i∈X\K:=by
  have hSub:T\X⊆Kᶜ:=fun z hz hzK=>hz.2 (hKX hzK)
  have hC:IsCompact (θ ''(T\X)):=(hT.inter_right hX.isClosed_compl).image_of_continuousOn (E.theta_diff.continuousOn.mono hSub)
  have hNot:p∉θ ''(T\X):=by
    rintro ⟨z,hz,rfl⟩
    have hn:1<‖θ z‖:=E.theta_maps (hSub hz)
    linarith
  have hEv:=hLim.eventually (hC.isClosed.isOpen_compl.mem_nhds hNot)
  filter_upwards [hγ,hEv] with i hi he
  refine ⟨?_,hi.2⟩
  by_contra h
  exact he ⟨γ i,⟨hi.1,h⟩,rfl⟩

/-- Genuine boundary preimage of a free side stays free for the
entire compact pulled-back obstacle. `hMap` follows from actual
physical inverse set and local complete invariance. -/
theorem actual_free_side_preimage {K X Y T U:Set ℂ}{φ θ P Q F Rmap:ℂ→ℂ}{h k:ℝ}
    (E:ExteriorPair K φ θ)(hU:IsCompact U)(hX:IsOpen X)(hKX:K⊆X)
    (A:AF (X\K) (𝓝ˢ K) P h)
    (R:ReflectedOrdinaryEnd θ P h)(R':ReflectedOrdinaryEnd θ Q k)
    (Tm:MapsTo Rmap (S h) (S k))(Te:∀z∈S h,Q (Rmap z)=F (P z))
    {b:ℝ→ℝ}(Tlim:∀x:ℝ,Tendsto Rmap (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ)))
    (hMap:∀z∈U\K,z∈X\K→F z∈T\K)
    {x:ℝ}(hFree:R'.axisPhase (b x)∉closure (θ ''(T\K))):
    R.axisPhase x∉closure (θ ''(U\K)):=by
  classical
  intro h
  obtain ⟨a,ha,hlim⟩:=mem_closure_iff_seq_limit.1 h
  choose z hz he using ha
  have hLim:Tendsto (θ∘z) atTop (𝓝 (R.axisPhase x)):=by
    refine hlim.congr' (Eventually.of_forall fun n=>?_)
    exact (he n).symm
  have hzU:∀ᶠ n in atTop,z n∈U\K:=Eventually.of_forall hz
  have hzX:=actual_compact_obstacle_approach_mem E hU hX hKX (R.axisPhase_norm x) hzU hLim
  have hTlim:=actual_filtered_mark_return (Y':=Y) E E (show X\K⊆Kᶜ from fun _ hz=>hz.2) A R R' Tm Te Tlim x hzX hLim
  have hT:∀ᶠ n in atTop,(θ∘F∘z) n∈closure (θ ''(T\K)):=by
    filter_upwards [hzU,hzX] with n h1 h2
    exact subset_closure (mem_image_of_mem _ (hMap _ h1 h2))
  exact hFree (isClosed_closure.mem_of_tendsto hTlim hT)

end GeneralMultibrot.ActualDLFreeSidePullback
