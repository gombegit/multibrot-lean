/- Exact selected inverse-strip stability. The static return label
count d is independent of height and angle. In a common physical
target chart, finite labels persist by an actual compact path tube;
constant fiber cardinal forces all selected labels to stay the same. -/
module
public import GeneralMultibrot.ActualNarrowRawFiberCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualNarrowRawFiberCount GeneralMultibrot.ActualBackwardSectorChain
open GeneralMultibrot.ActualRayStripPullback
namespace GeneralMultibrot.ActualNarrowSelectionStability
set_option maxHeartbeats 1500000

/-- At one parameter, a selected angular strip is selected throughout
its entire positive-height target rectangle. -/
theorem high_lift_same_component_rectangle {d n:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {V:Set ℂ}{β:ℂ}{A B H:ℝ}(hAll:∀q∈Ioo 0 H ×ˢ Ioo A B,physicalStrip hd c q∈V)
    (j:Fin (d^n)){s θ s' θ':ℝ}(hs:s∈Ioo 0 H)(hθ:θ∈Ioo A B)(hs':s'∈Ioo 0 H)(hθ':θ'∈Ioo A B):
    highLift hd c n s θ j∈backwardSource d c n 0 V β ↔
      highLift hd c n s' θ' j∈backwardSource d c n 0 V β:=by
  let D:=Ioo (0:ℝ) H ×ˢ Ioo A B
  let e:ℝ × ℝ → ℂ:=fun q=>highLift hd c n q.1 q.2 j
  let R:=((criticalIter d c)^[n])⁻¹' V
  let W:=backwardSource d c n 0 V β
  have hC:IsPreconnected D:=isPreconnected_Ioo.prod isPreconnected_Ioo
  have hMapC:ContinuousOn e D:=by
    have hScale:Continuous (fun q:ℝ × ℝ=>(q.1/(d:ℝ)^n,(q.2+j.val)/(d:ℝ)^n)):=by fun_prop
    exact (continuousOn_physicalStrip hd hc).comp hScale.continuousOn (fun q hq=>by
      change 0 < q.1/(d:ℝ)^n
      exact div_pos hq.1.1 (by positivity))
  have hImg:IsPreconnected (e '' D):=hC.image _ hMapC
  have hSub:e '' D⊆R:=by
    rintro _ ⟨q,hq,rfl⟩
    change (criticalIter d c)^[n] (highLift hd c n q.1 q.2 j)∈V
    rw [highLift_return hd hc hq.1.1];exact hAll q hq
  have h₁:e (s,θ)∈e '' D:=mem_image_of_mem _ ⟨hs,hθ⟩
  have h₂:e (s',θ')∈e '' D:=mem_image_of_mem _ ⟨hs',hθ'⟩
  change e (s,θ)∈connectedComponentIn R β ↔ e (s',θ')∈connectedComponentIn R β
  constructor
  · intro h
    have hEq:connectedComponentIn R β=connectedComponentIn R (e (s,θ)):=connectedComponentIn_eq h
    rw [hEq];exact hImg.subset_connectedComponentIn h₁ hSub h₂
  · intro h
    have hEq:connectedComponentIn R β=connectedComponentIn R (e (s',θ')):=connectedComponentIn_eq h
    rw [hEq];exact hImg.subset_connectedComponentIn h₂ hSub h₁

/-- A compact physical path in a return preimage remains connected in
nearby parameters and includes both moving endpoints. Fixed target V.
No continuity of the connected-component function itself is assumed. -/
theorem physical_component_member_persists {X:Type*}[TopologicalSpace X]
    {F:X × ℂ → ℂ}(hF:Continuous F){V:Set ℂ}(hVo:IsOpen V)
    {b z:X → ℂ}{x:X}(hb:ContinuousAt b x)(hz:ContinuousAt z x)
    (h:(z x)∈connectedComponentIn {w:ℂ|F (x,w)∈V} (b x)):
    ∀ᶠ t in 𝓝 x,z t∈connectedComponentIn {w:ℂ|F (t,w)∈V} (b t):=by
  let O:={q:X × ℂ|F q∈V}
  let W:=connectedComponentIn {w:ℂ|F (x,w)∈V} (b x)
  have hOo:IsOpen O:=hVo.preimage hF
  have hW:IsOpen W:=(hVo.preimage (hF.comp (continuous_const.prodMk continuous_id))).connectedComponentIn
  have hBase:b x∈W:=mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_,h⟩)
  have hWp:IsPathConnected W:=hW.isConnected_iff_isPathConnected.1 ⟨⟨z x,h⟩,isPreconnected_connectedComponentIn⟩
  let J:=hWp.joinedIn (b x) hBase (z x) h
  let C:=range J.somePath
  have hCc:IsCompact C:=isCompact_range J.somePath.continuous
  have hCp:IsPreconnected C:=isPreconnected_range J.somePath.continuous
  have hCsub:C⊆W:=by rintro _ ⟨s,rfl⟩;exact J.somePath_mem s
  have hbC:b x∈C:=⟨0,J.somePath.source⟩
  have hzC:z x∈C:=⟨1,J.somePath.target⟩
  obtain ⟨U,R,hU,hR,hxU,hCR,hUR⟩:=generalized_tube_lemma (isCompact_singleton (x:=x)) hCc hOo (by
    rintro ⟨u,w⟩ ⟨hu,hw⟩
    have hu':u=x:=mem_singleton_iff.1 hu
    change F (u,w)∈V
    rw [hu']
    exact (connectedComponentIn_subset {w:ℂ|F (x,w)∈V} (b x)) (hCsub hw))
  let R₀:=connectedComponentIn R (b x)
  have hR₀o:IsOpen R₀:=hR.connectedComponentIn
  have hCR₀:C⊆R₀:=hCp.subset_connectedComponentIn hbC hCR
  filter_upwards [hU.mem_nhds (hxU rfl),hb.eventually (hR₀o.mem_nhds (hCR₀ hbC)),hz.eventually (hR₀o.mem_nhds (hCR₀ hzC))] with t ht hbt hzt
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hbt
    (fun w hw=>hUR ⟨ht,connectedComponentIn_subset _ _ hw⟩) hzt

/-- Finite number of marked inverse labels cannot change while all
selected labels persist physically and the exact cardinal stays fixed. -/
theorem physical_selected_labels_locally_constant {X:Type*}[TopologicalSpace X]
    {ι:Type*}[Finite ι]{F:X × ℂ → ℂ}(hF:Continuous F){V:Set ℂ}(hVo:IsOpen V)
    {b:X → ℂ}{z:ι → X → ℂ}{x:X}(hb:ContinuousAt b x)(hz:∀i,ContinuousAt (z i) x):
    let L:=fun t: X=>{i:ι|z i t∈connectedComponentIn {w:ℂ|F (t,w)∈V} (b t)}
    (∀ᶠ t in 𝓝 x,(L t).ncard=(L x).ncard)→∀ᶠ t in 𝓝 x,L t=L x:=by
  dsimp only
  intro hCard
  let L:=fun t: X=>{i:ι|z i t∈connectedComponentIn {w:ℂ|F (t,w)∈V} (b t)}
  classical
  let S:Finset ι:=(L x).toFinite.toFinset
  have hKeep:∀ᶠ t in 𝓝 x,L x⊆L t:=by
    have hAll:∀ᶠ t in 𝓝 x,∀i∈S,i∈L t:=(eventually_all_finset S).2 fun i hi=>
      physical_component_member_persists hF hVo hb (hz i) (by simpa [S,L] using hi)
    filter_upwards [hAll] with t ht i hi
    exact ht i (by simpa [S] using hi)
  filter_upwards [hCard,hKeep] with t ht hkeep
  exact (Set.eq_of_subset_of_ncard_le hkeep ht.le (L t).toFinite).symm

end GeneralMultibrot.ActualNarrowSelectionStability
