/-
Private general-degree Multibrot DL5. True bounded/simple clipped
sectors yield exact real attachment labels of their full actual
lifts. Sector overlaps away from the obstacle are allowed. When
two lifted sectors meet on the actual compact obstacle outside
the old E, connected-component boundary bumping identifies the
same physical contact and actual deck by a shared continued lift.
Distinct accesses at the same physical vertex are NOT collapsed.
-/
module
public import GeneralMultibrot.ActualDLSectorLiftComponent

@[expose] public section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1800000

/-- Actual clipped attachment-sector data supplied by the physical
ray-sector extraction and compact boundary bumping. The last field
covers EVERY physical component touching B, not just one sample.
It is a topological physical condition; no real-angle label or
whole-side crossing is a field. -/
structure PhysicalAttachment (T K Y:Set ℂ) where
  B : Set ℂ
  p : ℂ
  openB : IsOpen B
  simplyB : IsSimplyConnected B
  boundedB : Bornology.IsBounded B
  m : B⊆Y
  contact : p∈K
  approach : p∈closure B
  unique : ∀z∈closure B,z∈K→z=p
  preconnectedApproach : TauCeti.IsPreconnectedApproachAt B p
  components : ∀y∈B∩(T\K),
    connectedComponentIn (T\K) y⊆B∧p∈closure (connectedComponentIn (T\K) y)

/-- The actual inverse lift anchored at a real existing lifted
sector point. Its marked lower limit is a proved actual mark. -/
structure LiftedAttachment (T K Y:Set ℂ)(θ P:ℂ→ℂ)(h:ℝ)
    (R:ReflectedOrdinaryEnd θ P h) where
  sector : PhysicalAttachment T K Y
  z₀ : ℂ
  anchor : z₀∈S h
  seed : P z₀∈sector.B∩(T\K)
  L : ℂ→ℂ
  cont : ContinuousOn L sector.B
  maps : MapsTo L sector.B (S h)
  proj : ∀y∈sector.B,P (L y)=y
  pin : L (P z₀)=z₀
  component : L '' sector.B=connectedComponentIn (S h∩P⁻¹'sector.B) z₀
  mark : ℝ
  realLimit : Tendsto L (𝓝[sector.B] sector.p) (𝓝[S h] (mark:ℂ))
  phaseLimit : Tendsto θ (𝓝[sector.B] sector.p) (𝓝 (R.axisPhase mark))

def LiftedAttachment.region {T K Y:Set ℂ}{θ P:ℂ→ℂ}{h:ℝ}
    {R:ReflectedOrdinaryEnd θ P h}(D:LiftedAttachment T K Y θ P h R):Set ℂ:=
  D.L '' D.sector.B

/-- Construct the actual marked inverse lift of a genuine physical
attachment sector at its actual chosen anchor in the cover. -/
theorem actual_lifted_attachment_exists {T K Y:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (E:ExteriorPair K φ θ)(hK:IsCompact K)(hY:IsOpen Y)(hYK:Y⊆Kᶜ)
    (A:AF Y N P h)(R:ReflectedOrdinaryEnd θ P h)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+n)
    (B:PhysicalAttachment T K Y){z:ℂ}(hz:z∈S h)(hzB:P z∈B.B∩(T\K)):
    ∃ D:LiftedAttachment T K Y θ P h R,D.sector=B∧D.z₀=z∧z∈D.region:=by
  obtain ⟨L,Lc,Lm,Lp,L₀,LComp⟩:=actual_sector_component_lift A hY B.openB B.simplyB B.m hz hzB.1
  obtain ⟨x,hx,hPhase,_⟩:=actual_bounded_sector_real_mark E hK hYK A R hFib
    B.m B.contact B.approach B.boundedB B.unique B.preconnectedApproach Lc Lm Lp
  let D:LiftedAttachment T K Y θ P h R:=⟨B,z,hz,hzB,L,Lc,Lm,Lp,L₀,LComp,x,hx,hPhase⟩
  exact ⟨D,rfl,rfl,⟨P z,hzB.1,L₀⟩⟩

/-- Each true lifted sector lies in the actual ambient cover
and is OPEN as one full component of its open physical inverse. -/
theorem LiftedAttachment.region_open {T K Y:Set ℂ}{θ P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (A:AF Y N P h){R:ReflectedOrdinaryEnd θ P h}(D:LiftedAttachment T K Y θ P h R):
    IsOpen D.region:=by
  rw [LiftedAttachment.region,D.component]
  exact (A.diff.continuousOn.isOpen_inter_preimage (isOpen_S _) D.sector.openB).connectedComponentIn

theorem LiftedAttachment.region_project {T K Y:Set ℂ}{θ P:ℂ→ℂ}{h:ℝ}
    {R:ReflectedOrdinaryEnd θ P h}(D:LiftedAttachment T K Y θ P h R){w:ℂ}(hw:w∈D.region):
    P w∈D.sector.B∧D.L (P w)=w:=by
  obtain ⟨z,hz,rfl⟩:=hw
  rw [D.proj _ hz]
  exact ⟨hz,rfl⟩

/-- Genuine overlaps ON THE ACTUAL OBSTACLE have exactly the same
REAL mark. The original physical components give the same physical
attachment and a common connected approach through genuine points.
Their inverse branches agree on that entire component because they
agree at the shared actual lifted point. Uniqueness of the actual
lower limit then identifies the integer deck as well. -/
theorem actual_lifted_attachment_on_obstacle_unique {T K Y:Set ℂ}{θ P:ℂ→ℂ}{h:ℝ}{N:Filter ℂ}
    (A:AF Y N P h){R:ReflectedOrdinaryEnd θ P h}
    (D D':LiftedAttachment T K Y θ P h R){w:ℂ}
    (hw:w∈D.region)(hw':w∈D'.region)(hTw:P w∈T\K):
    D.mark=D'.mark:=by
  obtain ⟨hy₁,hL₁⟩:=D.region_project hw
  obtain ⟨hy₂,hL₂⟩:=D'.region_project hw'
  let Z:=connectedComponentIn (T\K) (P w)
  obtain ⟨hZB,hpZ⟩:=D.sector.components (P w) ⟨hy₁,hTw⟩
  obtain ⟨hZB',hpZ'⟩:=D'.sector.components (P w) ⟨hy₂,hTw⟩
  have he:D.sector.p=D'.sector.p:=D'.sector.unique _ (closure_mono hZB' hpZ) D.sector.contact
  have hEq:∀y∈Z,D.L y=D'.L y:=A.uniq isPreconnected_connectedComponentIn
    (D.cont.mono hZB) (D'.cont.mono hZB')
    (fun y hy=>D.maps (hZB hy)) (fun y hy=>(D.proj _ (hZB hy)).trans (D'.proj _ (hZB' hy)).symm)
    (mem_connectedComponentIn hTw) (hL₁.trans hL₂.symm)
  haveI hNB:NeBot (𝓝[Z] D.sector.p):=mem_closure_iff_nhdsWithin_neBot.mp hpZ
  have hLim₁:Tendsto D.L (𝓝[Z] D.sector.p) (𝓝 (D.mark:ℂ)):=
    (D.realLimit.mono_left (nhdsWithin_mono _ hZB)).mono_right nhdsWithin_le_nhds
  have hLim₂:Tendsto D'.L (𝓝[Z] D.sector.p) (𝓝 (D'.mark:ℂ)):=by
    rw [he]
    exact (D'.realLimit.mono_left (nhdsWithin_mono _ hZB')).mono_right nhdsWithin_le_nhds
  have hEqF:D.L=ᶠ[𝓝[Z] D.sector.p]D'.L:=by
    filter_upwards [self_mem_nhdsWithin] with y hy using hEq y hy
  exact Complex.ofReal_injective (tendsto_nhds_unique (hLim₁.congr' hEqF) hLim₂)

/-- Each actual lift mark belongs to the actual ordinary circular
closure of the ADDED compact set T\K, not just to the closure of an
arbitrary artificially chosen ambient sector. This derives absence
of its mark in a genuine free-side collar. -/
theorem LiftedAttachment.phase_in_obstacle_closure {T K Y:Set ℂ}{θ P:ℂ→ℂ}{h:ℝ}
    {R:ReflectedOrdinaryEnd θ P h}(D:LiftedAttachment T K Y θ P h R):
    R.axisPhase D.mark∈closure (θ '' (T\K)):=by
  let Z:=connectedComponentIn (T\K) (P D.z₀)
  obtain ⟨hZB,hpZ⟩:=D.sector.components _ D.seed
  haveI hf:NeBot (𝓝[Z] D.sector.p):=mem_closure_iff_nhdsWithin_neBot.mp hpZ
  refine mem_closure_of_tendsto (D.phaseLimit.mono_left (nhdsWithin_mono _ hZB)) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact mem_image_of_mem _ (connectedComponentIn_subset _ _ hz)

end GeneralMultibrot.ActualDLRealAttachment
