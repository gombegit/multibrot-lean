/-
Private general-degree Multibrot AL6.3. Actual completed fine
trivial/hop gaps between two nonperiodic fan contacts have both
true ordinary endpoint directions in their physical fan blocks.
An actual same/adjacent mark class then forces the SAME fan and
SAME deck turn, and gives a genuine low avoiding continuation.
Compose with the verified same-mark internal fixed-end splice to
obtain the actual avoiding coarse homotopy for this junction.
-/
module
public import GeneralMultibrot.CanonicalActualHopMarkCount
public import GeneralMultibrot.CanonicalActualIntrinsicWideRealization
public import GeneralMultibrot.CanonicalActualInternalGapReplacement

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualHopMarkCount GeneralMultibrot.CanonicalActualIntrinsicWideRealization
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot
noncomputable section
namespace GeneralMultibrot.CanonicalActualFanGapPhysicalReplacement
set_option maxHeartbeats 1800000

/-- Both actual contacts of a genuine trivial/hop fine gap select
one and the same physical fan and actual deck block, and a real
avoiding low rectangle. The physical contact's actual ordinary
phase is derived from the original proper path; there is no
independent assumption on the contact's real fan index. -/
theorem actual_completed_fan_trivial_hop_replacement {ι:Type*}{d:ℕ}(hd:2≤d){c:ℂ}
    {K M Y D:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K)(hKF:K⊆filledJuliaSet d c)(hYK:Y⊆Kᶜ)
    (A:AF Y (𝓝ˢ K) P h)(R:ReflectedOrdinaryEnd θ P h)
    (p:ι→ℂ)(hp:Injective p)(U:ι→Set ℂ)(hU:Pairwise fun i j=>Disjoint (U i) (U j))
    (F:∀i,PhysicalFanInterval hd c K M (U i) (φ:=φ) R (p i))
    {H:ℝ}(hH:0<H)(hD:∀i,∃ε>0,∀w∈exterior,‖w‖<Real.exp ε→φ w∈U i→ greenPotential d c (φ w)<H→φ w∈D)
    {i j:ι}{s t:ℂ}(γ:Path s t)(hs:s∈U i)(ht:t∈U j)(hsNe:s≠p i)(htNe:t≠p j)
    {J K':Set ℝ}(β:ProperIdealPath h 0 0 J K')
    (hγ:∀v∈Ioo (0:I) 1,P (β.path v)=γ v)
    {a b a' b':ℝ}(hx:(β.path 0).re∈Ioo a b)(hy:(β.path 1).re∈Ioo a' b')
    (hA:Disjoint (actualRealRayMarks hd c M R) (Ioo a b))
    (hB:Disjoint (actualRealRayMarks hd c M R) (Ioo a' b'))
    (hHop:(a=a'∧b=b')∨b=a'∨b'=a):
    i=j∧∃l u τ:ℝ,0<τ∧(β.path 0).re∈Ioo l u∧(β.path 1).re∈Ioo l u∧
      (∀z∈S h,z∈lowRect l u τ→P z∈D)∧
      ∃β':ProperIdealPath h 0 0 univ univ,β'.path 0=β.path 0∧β'.path 1=β.path 1∧
        ∀v∈Ioo (0:I) 1,P (β'.path v)∈D:=by
  obtain ⟨h0,h1⟩:=actual_lower_gap_physical_phases R β γ hγ
  let g:ℝ→ℂ:=fun v=>γ.extend (v/2)
  let k:ℝ→ℂ:=fun v=>γ.extend (1-v/2)
  have gc:Continuous g:=γ.continuous_extend.comp (continuous_id.div_const _)
  have kc:Continuous k:=γ.continuous_extend.comp (continuous_const.sub (continuous_id.div_const _))
  have g0:g 0=s:=by simp [g]
  have k0:k 0=t:=by simp [k]
  have hG(v:ℝ)(hv:v∈Ioc (0:ℝ) 1):g v∈Kᶜ:=by
    have hv':v/2∈Ioo (0:ℝ) 1:=⟨by linarith [hv.1],by linarith [hv.2]⟩
    change γ.extend (v/2)∈Kᶜ
    rw [Path.extend_apply _ ⟨hv'.1.le,hv'.2.le⟩,←hγ _ hv']
    exact hYK (A.maps (β.interior _ hv'))
  have hK'(v:ℝ)(hv:v∈Ioc (0:ℝ) 1):k v∈Kᶜ:=by
    have hv':1-v/2∈Ioo (0:ℝ) 1:=⟨by linarith [hv.2],by linarith [hv.1]⟩
    change γ.extend (1-v/2)∈Kᶜ
    rw [Path.extend_apply _ ⟨hv'.1.le,hv'.2.le⟩,←hγ _ hv']
    exact hYK (A.maps (β.interior _ hv'))
  have hScale₀:Tendsto (fun v:ℝ=>v/2) (𝓝[>] 0) (𝓝[>] 0):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (continuous_id.div_const (2:ℝ)).continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with v hv;exact div_pos hv two_pos
  have hScale₁:Tendsto (fun v:ℝ=>1-v/2) (𝓝[>] 0) (𝓝[<] 1):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc:Continuous (fun v:ℝ=>1-v/2):=by fun_prop
      have he:= (hc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
        (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
      norm_num at he
      exact he
    · filter_upwards [self_mem_nhdsWithin] with v hv;exact sub_lt_self _ (div_pos hv two_pos)
  have hgPhase:Tendsto (θ∘g) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase (β.path 0).re)):=h0.comp hScale₀
  have hkPhase:Tendsto (θ∘k) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase (β.path 1).re)):=h1.comp hScale₁
  obtain ⟨n,hn⟩:=(F i).landed g gc (g0.symm ▸ hs) (g0.symm ▸ hsNe) hG _ hgPhase
  obtain ⟨m,hm⟩:=(F j).landed k kc (k0.symm ▸ ht) (k0.symm ▸ htNe) hK' _ hkPhase
  have hOne:=actual_hop_at_most_one_mark hx hy hA hB hHop
  obtain ⟨hij,l,u,τ,hτ,hL,hU,hLow,β',hβ0,hβ1,hβ⟩:=actual_fan_trivial_hop_representative hd E hK hKF hYK A R p hp U hU F hH hD hn hm hOne
  have h0':β.path 0=((β.path 0).re:ℂ):=by apply Complex.ext <;> simp [β.start.2]
  have h1':β.path 1=((β.path 1).re:ℂ):=by apply Complex.ext <;> simp [β.finish.2]
  exact ⟨congrArg Prod.fst hij,l,u,τ,hτ,hL,hU,hLow,β',hβ0.trans h0'.symm,hβ1.trans h1'.symm,hβ⟩

/-- Same real endpoint labels in a true avoiding low rectangle
suffice for the full actual coarse fixed-end homotopy replacement.
This is the exact junction splice needed for same-fan trivial/hop
gaps and isolated nonperiodic lower-lower gaps. -/
theorem actual_lower_lower_internal_gap_rectangle {Y Z:Set ℂ}(hZ:IsOpen Z)(hYZ:Y⊆Z)
    {N M:Filter ℂ}{P Q:ℂ→ℂ}{h k:ℝ}(A:AF Y N P h)(B:AF Z M Q k)
    {J K J' K':Set ℝ}(α:ProperIdealPath h 0 0 J K)(β:ProperIdealPath h 0 0 J' K')
    (h0:β.path 0=α.path 0)(h1:β.path 1=α.path 1)
    {s t:S k}(γ:Path s t)(hOriginal:∀v∈Ioo (0:I) 1,P (α.path v)=Q (γ v))
    {D:Set ℂ}(hD:IsOpen D)(hs:Q s∈D)(ht:Q t∈D)(hβ:∀v∈Ioo (0:I) 1,P (β.path v)∈D)
    {l u τ:ℝ}(hτ:0<τ)(hx:(α.path 0).re∈Ioo l u)(hy:(α.path 1).re∈Ioo l u)
    (hLow:∀z∈S h,z∈lowRect l u τ→P z∈D):
    ∃δ:Path ((B.maps.restrict:S k→Z) s) ((B.maps.restrict:S k→Z) t),
      (∀v,(δ v:ℂ)∈D)∧(γ.map (B.actual_cover hZ).continuous).Homotopic δ:=by
  have haLim:Tendsto (id∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S h] ((α.path 1).re:ℂ)):=actual_proper_lower_finish_limit α
  have hbLim:Tendsto (id∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝[S h] ((α.path 1).re:ℂ)):=by
    rw [←h1];exact actual_proper_lower_finish_limit β
  exact actual_internal_gap_from_marked_limits hZ hYZ A A B (identityEndLift P h) α β γ hOriginal hD hs ht hβ
    hτ hτ hx (h0.symm ▸ hx) hy hy haLim hbLim hLow hLow

end GeneralMultibrot.CanonicalActualFanGapPhysicalReplacement
