/- Exact actual physical classification of a lower-lower
side-trivial/hop first gap: from periodic material away from the
tip to one actual attached nonperiodic fan, it necessarily crosses
that fan block's single appropriate real bounding mark. Both
adjacent actual intervals and the whole target-side containment
are derived, not guessed from a binary-petal drawing. -/
module
public import GeneralMultibrot.CanonicalActualFanPrefixMarkLabels
public import GeneralMultibrot.CanonicalActualALEssentialPhysicalCollars
public import GeneralMultibrot.CanonicalActualFanHopReplacement
public import GeneralMultibrot.CanonicalActualIntrinsicWideRealization

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualHopMarkCount
noncomputable section
namespace GeneralMultibrot.ActualALFanHopOrientation
set_option maxHeartbeats 2000000

theorem actual_AL_periodic_fan_hop_orientation {d:ℕ}(hd:2≤d){c p:ℂ}
    {A K U M Y:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}
    (E:ExteriorPair A φ θ)(F:AF Y (𝓝ˢ A) P h)(hYA:Y⊆Aᶜ)
    (R:ReflectedOrdinaryEnd θ P h)(I₀:PhysicalFanInterval hd c A M U (φ:=φ) R p)
    (hClosure:closure U∩K⊆{p})
    {s t:ℂ}(γ:Path s t)(hs:s∈K)(hsNe:s≠p)(ht:t∈U)(htNe:t≠p)
    {J L:Set ℝ}(α:ProperIdealPath h 0 0 J L)
    (hPhys:∀v∈Ioo (0:I) 1,P (α.path v)=γ v)
    {a b u v:ℝ}
    (hA:a∈actualRealRayMarks hd c M R∧b∈actualRealRayMarks hd c M R∧Disjoint (actualRealRayMarks hd c M R) (Ioo a b))
    (hB:u∈actualRealRayMarks hd c M R∧v∈actualRealRayMarks hd c M R∧Disjoint (actualRealRayMarks hd c M R) (Ioo u v))
    (hx:(α.path 0).re∈Ioo a b)(hy:(α.path 1).re∈Ioo u v)
    (hHop:(a=u∧b=v)∨b=u∨v=a):
    ∃n:ℤ,
      (b=u∧u=I₀.lo+n∧v≤I₀.hi+n)∨(v=a∧a=I₀.hi+n∧I₀.lo+n≤u):=by
  let g:ℝ→ℂ:=fun z=>γ.extend (1-z/2)
  have gc:Continuous g:=γ.continuous_extend.comp (continuous_const.sub (continuous_id.div_const _))
  have g0:g 0=t:=by simp[g]
  have gOut(z:ℝ)(hz:z∈Ioc (0:ℝ) 1):g z∈Aᶜ:=by
    have hz':1-z/2∈Ioo (0:ℝ) 1:=⟨by linarith [hz.2],by linarith [hz.1]⟩
    change γ.extend (1-z/2)∈Aᶜ
    rw [Path.extend_apply _ ⟨hz'.1.le,hz'.2.le⟩,←hPhys _ hz']
    exact hYA (F.maps (α.interior _ hz'))
  have hLim:Tendsto (θ∘g) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase (α.path 1).re)):=by
    have he:=actual_gap_terminal_physical_phase R α γ hPhys (T:=id) (fun _ _=>rfl)
      (show Tendsto (id∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S h] ((α.path 1).re:ℂ)) from by
        simpa only [id_comp] using actual_proper_lower_finish_limit α)
    exact he.comp actual_gap_half_tail_filters.2
  obtain ⟨n,hn⟩:=I₀.landed g gc (g0.symm ▸ ht) (g0.symm ▸ htNe) gOut _ hLim
  have h0:=actual_periodic_endpoint_not_fan_block hd E F hYA R I₀ hClosure γ hs hsNe α hPhys n
  have hL:I₀.lo+(n:ℝ)∈actualRealRayMarks hd c M R:=actual_real_ray_mark_shift hd R I₀.leftMark n
  have hR:I₀.hi+(n:ℝ)∈actualRealRayMarks hd c M R:=actual_real_ray_mark_shift hd R I₀.rightMark n
  have hCase:=actual_fan_prefix_is_boundary_hop hA.1 hA.2.1 hB.1 hB.2.1 hL hR hA.2.2 hB.2.2 hx hy h0 hn hHop
  refine ⟨n,?_⟩
  rcases hCase with ⟨_,he,he'⟩|⟨_,he,he'⟩
  · refine Or.inl ⟨he.trans he'.symm,he',?_⟩
    by_contra! h
    have hIn:I₀.hi+(n:ℝ)∈Ioo u v:=⟨by rw[he'];linarith [I₀.pos],h⟩
    exact disjoint_left.mp hB.2.2 hR hIn
  · refine Or.inr ⟨he'.trans he.symm,he,?_⟩
    by_contra! h
    have hIn:I₀.lo+(n:ℝ)∈Ioo u v:=⟨h,by rw[he'];linarith [I₀.pos]⟩
    exact disjoint_left.mp hB.2.2 hL hIn

end GeneralMultibrot.ActualALFanHopOrientation
