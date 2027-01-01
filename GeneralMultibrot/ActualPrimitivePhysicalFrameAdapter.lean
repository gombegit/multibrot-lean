/- Build the literal normalized analytic frame of the original return,
including exact filled-set equality, from the scaled true physical
coordinates used by the degree-only measured chart provider. -/
module
public import GeneralMultibrot.ActualPrimitiveOriginalMarkedFramePhysical
public import GeneralMultibrot.ActualPrimitiveFramedLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.FramedUnicriticalGerm GeneralMultibrot.ActualPrimitiveFramedLimits
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualPrimitivePhysicalFrameAdapter
set_option maxHeartbeats 2500000

theorem actual_scaled_physical_frame {d p:ℕ}{c α:ℂ}(hα:α≠0)
    (R:MarkedReturnData d p c){f g:ℂ→ℂ}{ω:ℂ}
    (hf:DifferentiableOn ℂ f (ball 0 1))(hfi:InjOn f (ball 0 1))(hf0:f 0=0)
    (hg:DifferentiableOn ℂ g (ball 0 1))(hgi:InjOn g (ball 0 1))
    (hfI:f ''ball 0 1=(fun z:ℂ=>α*z) ''R.L.U)
    (hgI:g ''ball 0 1=(fun z:ℂ=>α*z) ''R.L.V)
    (hω:‖ω‖=1)
    (hPow:∀w∈ball (0:ℂ) 1,α*(criticalIter d c)^[p] (f w/α)=g (ω*w^d))
    (hd:0<d):
    let P:ℂ→ℂ:=fun z=>α*(criticalIter d c)^[p] (z/α)
    ∃L:Frame d P,
      L.source.φ=f∧L.target.φ=g∧L.ω=ω∧
      L.U=(fun z:ℂ=>α*z) ''R.L.U∧L.V=(fun z:ℂ=>α*z) ''R.L.V∧
      fill L=(fun z:ℂ=>α*z) ''littleFill R.L:=by
  let P:ℂ→ℂ:=fun z=>α*(criticalIter d c)^[p] (z/α)
  let S:=Homeomorph.mulLeft₀ α hα
  have hU:f ''ball 0 1=S ''R.L.U:=hfI
  have hV:g ''ball 0 1=S ''R.L.V:=hgI
  have hSource:IsOpen (f ''ball 0 1):=by rw[hU];exact S.isOpenMap _ R.L.Uopen
  have hTarget:IsOpen (g ''ball 0 1):=by rw[hV];exact S.isOpenMap _ R.L.Vopen
  have hComp:IsCompact (closure (f ''ball 0 1)):=by
    rw[hU,←S.image_closure]
    exact R.L.compactClosure.image S.continuous
  have hStrict:closure (f ''ball 0 1)⊆g ''ball 0 1:=by
    rw[hU,hV,←S.image_closure]
    exact image_mono R.L.closureIn
  have hg0:g 0=P 0:=by
    have h:=hPow 0 (mem_ball_self one_pos)
    rw[hf0,zero_div,zero_pow hd.ne',mul_zero] at h
    unfold P
    rw [zero_div]
    exact h.symm
  let D₁:=frameDiskCoordinates hf hfi hf0
  let D₂:=frameDiskCoordinates hg hgi hg0
  let L:Frame d P:=⟨f ''ball 0 1,g ''ball 0 1,hSource,hTarget,hComp,hStrict,D₁,D₂,ω,hω,hPow⟩
  have hIter:∀k:ℕ,∀z:ℂ,P^[k] (α*z)=α*((criticalIter d c)^[p])^[k] z:=by
    intro k
    induction k with
    |zero=>intro z;simp
    |succ k ih=>
      intro z
      rw[iterate_succ_apply',iterate_succ_apply',ih]
      change α*(criticalIter d c)^[p] ((α*((criticalIter d c)^[p])^[k] z)/α)=_
      rw[show α*((criticalIter d c)^[p])^[k] z/α=((criticalIter d c)^[p])^[k] z by field_simp]
  refine ⟨L,rfl,rfl,rfl,hfI,hgI,?_⟩
  ext z
  constructor
  · intro hz
    refine ⟨z/α,?_,by field_simp⟩
    intro k
    have h:=hz k
    change P^[k] z∈f ''ball 0 1 at h
    rw[hfI,show z=α*(z/α) by field_simp,hIter] at h
    obtain ⟨w,hw,he⟩:=h
    exact (mul_left_cancel₀ hα he) ▸ hw
  · rintro ⟨w,hw,rfl⟩ k
    change P^[k] (α*w)∈f ''ball 0 1
    rw[hIter,hfI]
    exact mem_image_of_mem _ (hw k)
end GeneralMultibrot.ActualPrimitivePhysicalFrameAdapter
