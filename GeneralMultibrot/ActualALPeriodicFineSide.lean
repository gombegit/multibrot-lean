/- Private general-degree AL6.3. A mark-free fine side whose
physical landing is in the old periodic bush cannot acquire a
nonperiodic fan landing when a representative is slid inside
that SAME ordinary interval. Exact fan-block marking and physical
closure exclusion are used, not any boundary LC statement. -/
module
public import GeneralMultibrot.ActualALFanContactAssembly

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualALRelativeFanPresetMark GeneralMultibrot.ActualALFanContactAssembly
open GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ExteriorWinding (exterior)
noncomputable section
namespace GeneralMultibrot.ActualALPeriodicFineSide
set_option maxHeartbeats 1750000

/-- Same true marked fine side retains the old periodic endpoint.
This consumes completed physical accesses only. Actual inverse
completion supplies these even at a critical target value; the
new non-tip condition follows from its target avoiding marked
cusps. -/
theorem actual_same_fine_side_lands_periodic {d m:ℕ}{hd:2≤d}{c:ℂ}{K E M W:Set ℂ}
    {F:Fin m→Set ℂ}{tip:Fin m→ℂ}{η:ℝ→ℂ}{ψ ξ P:ℂ→ℂ}{h:ℝ}{R:ReflectedOrdinaryEnd ξ P h}
    (G:RelativeFanMarkedConfiguration hd c K E M W F tip η (ψ:=ψ) R)
    (E':ExteriorPair E ψ ξ)
    (α β:ℝ→ℂ)(hα:Continuous α)(hβ:Continuous β)
    (hα0:α 0∈K)(hβ0:β 0∈E)(hαNe:∀i,α 0≠tip i)
    (hαOut:∀t∈Ioc 0 1,α t∈Eᶜ)(hβOut:∀t∈Ioc 0 1,β t∈Eᶜ)
    {a b x y:ℝ}(hFree:Disjoint (actualRealRayMarks hd c M R) (Ioo a b))
    (hx:x∈Ioo a b)(hy:y∈Ioo a b)
    (hαL:Tendsto (ξ∘α) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase x)))
    (hβL:Tendsto (ξ∘β) (𝓝[>] (0:ℝ)) (𝓝 (R.axisPhase y))):
    β 0∈K:=by
  by_contra hNo
  obtain ⟨i,hi,hUi,_⟩:=actual_fan_contact_index G ⟨hβ0,hNo⟩
  let J:=G.intervals i
  obtain ⟨n,hn⟩:=J.landed β hβ hUi (by simpa using hi.2) hβOut y hβL
  have hLo:J.lo+n∈actualRealRayMarks hd c M R:=by
    obtain ⟨v,p,hv,hp,hLand,hPhase⟩:=J.leftMark
    exact ⟨v,p,hv,hp,hLand,by rw [R.axisPhase_period];exact hPhase⟩
  have hHi:J.hi+n∈actualRealRayMarks hd c M R:=by
    obtain ⟨v,p,hv,hp,hLand,hPhase⟩:=J.rightMark
    exact ⟨v,p,hv,hp,hLand,by rw [R.axisPhase_period];exact hPhase⟩
  have hx':x∈Ioo (J.lo+n) (J.hi+n):=actual_mark_free_side_inside_block hLo hHi hFree hy hn hx
  have hExterior:∀ᶠ t in 𝓝[>] (0:ℝ),(ξ∘α) t∈exterior:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    exact E'.theta_maps (hαOut t ⟨ht.1,ht.2.le⟩)
  have hU:=J.approach (x-(n:ℝ)) (by constructor <;> linarith [hx'.1,hx'.2]) (ξ∘α)
    (by rw[show R.axisPhase (x-(n:ℝ))=R.axisPhase x from by
      have he:=R.axisPhase_period (x-(n:ℝ)) n
      simpa using he.symm];exact hαL) hExterior
  have hU':∀ᶠ t in 𝓝[>] (0:ℝ),α t∈inside hd c (tip i) (G.l i) (G.r i):=by
    filter_upwards [hU,Ioo_mem_nhdsGT one_pos] with t ht ht'
    change ψ (ξ (α t))∈inside hd c (tip i) (G.l i) (G.r i) at ht
    rwa [E'.right _ (hαOut t ⟨ht'.1,ht'.2.le⟩)] at ht
  have hCl:α 0∈closure (inside hd c (tip i) (G.l i) (G.r i)):=
    mem_closure_of_tendsto (hα.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hU'
  exact hαNe i (mem_singleton_iff.1 (G.oldSectorClosure i ⟨hCl,hα0⟩))

end GeneralMultibrot.ActualALPeriodicFineSide
