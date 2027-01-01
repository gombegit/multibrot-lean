/- Select the finite same-class atlas for the entire type of bounded
genuine frames, not a chosen sequence. Hence it is already fixed
before original samples, weak boundaries or recovered frame limits. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonCorridorFrameAtlas
public import GeneralMultibrot.ActualPrimitiveCorridorFrameData
public import GeneralMultibrot.ActualPrimitiveRecoveredFrameBoundsInherited
public import GeneralMultibrot.ActualPrimitivePhysicalFrameAdapter
public import GeneralMultibrot.ActualPrimitiveOriginalMarkedFrameHybrid
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.FramedUnicriticalGerm
open GeneralMultibrot.ActualPrimitiveCorridorRoomAtlas GeneralMultibrot.ActualPrimitiveCommonCorridorFrameAtlas
open GeneralMultibrot.ActualPrimitiveNearClassMeasuredRecovery
open GeneralMultibrot.ActualPrimitiveDegreeOnlyRecoveredFrameLimit GeneralMultibrot.ActualPrimitiveRecoveredFrameBoundsInherited
namespace GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
set_option maxHeartbeats 2800000

theorem actual_universal_local_corridor_atlas {d:ℕ}(hd:2≤d)
    {ν:ℝ}(hν:0<ν)(hHeight:CorrectedMeasuredHeightBound d ν)
    {b B C ρ:ℝ}(hb:0<b)(hB:0<B)(hC:0≤C)(hρ:0≤ρ)(hρ1:ρ<1)
    {Y:Set ℂ}(hY:IsCompact Y)(hYM:Y⊆multibrotSet d)
    (hClass:∀u∈Y,u∈frontier (multibrotSet d)∨∃b:ℂ,criticalIter d u b=b∧‖(d:ℂ)*b^(d-1)‖<1)
    (floor:ℝ)(y:ℂ)(hy0:y≠0):
    ∃ε>0,∃S:Finset {X:CorridorRoomChart d//X.a=y∧floor<X.cap},∀j:CorridorFrame d Y b B C ρ,dist j.a y<ε→
      ∃X∈S,CorridorFits j.L X.val:=by
  exact actual_common_corridor_finite_frame_atlas hd hν hHeight hb hB hC hρ hρ1 floor
    (fun j:CorridorFrame d Y b B C ρ=>j.L) (fun j=>j.zero) (fun j=>j.fLo) (fun j=>j.fHi)
    (fun j=>j.gLo) (fun j=>j.gHi) (fun j=>j.critical) (fun j=>j.nest) (fun j=>j.jet)
    hY hYM hClass (fun j=>j.label) (fun j=>j.J) (fun j=>j.β) (fun j=>j.qc) (fun j=>j.center)
    (fun j=>j.img) (fun j=>j.O) (fun j=>j.Oopen) (fun j=>j.core) (fun j=>j.conj) (fun j=>j.ae) y hy0

/-- Recovered sequence inherits common bounds, and the exact old local
hybrid on the literal common core transfers to the enlarged recovered
frame because its analytic germ agrees on an open overlap. -/
theorem actual_recovered_corridor_frame_of_old_local_hybrid
    {d:ℕ}{n:ℕ→ℕ}{c σ Z a:ℕ→ℂ}{K:Set ℂ}{lo Hi ρ r Bcrit C:ℝ}(hρ:ρ<1)
    (S:∀j,ScaledSample d (n j) (c j) (σ j) (Z j) (a j) K lo Hi ρ r Bcrit C)
    (l:Ultrafilter ℕ){P:ℂ→ℂ}(L:Frame d P)(h0:(0:ℂ)∈fill L)
    (hf:TendstoLocallyUniformlyOn (fun j=>(S j).f) L.source.φ l (ball 0 1))
    (hg:TendstoLocallyUniformlyOn (fun j=>(S j).g) L.target.φ l (ball 0 1))
    (hω:Tendsto (fun j=>(S j).sample.ω) l (𝓝 L.ω))
    {G:ℂ→ℂ}{O:Set ℂ}(hO:IsOpen O)(hKO:fill L⊆O)(hEq:EqOn P G (L.U∩O))
    {Y:Set ℂ}{y:ℂ}(hy:y∈Y)
    (J:ℂ≃ₜℂ)(β:BeltramiCoeff)(hJ:IsQCAnalytic J β)(hJ0:J 0=0)
    (hImg:J ''fill L=filledJuliaSet d y)
    (hConj:∀z∈O,J (G z)=criticalIter d y (J z))
    (hAE:∀ᵐ z:ℂ,z∈fill L→DifferentiableAt ℂ J z)
    {b B C' ρ':ℝ}(hb:b≤lo)(hB:Hi≤B)(hC:Bcrit≤C')(hρ':ρ≤ρ'):
    ∃T:CorridorFrame d Y b B C' ρ',T.P=P∧HEq T.L L∧T.a=y:=by
  obtain ⟨hfL,hfH,hgL,hgH,hCrit,hNest,hJet⟩:=actual_recovered_frame_inherits_uniform_bounds hρ S l L hf hg hω
  let T:CorridorFrame d Y b B C' ρ':=⟨P,L,h0,hb.trans hfL,hfH.trans hB,hb.trans hgL,hgH.trans hB,
    hCrit.trans hC,hNest.trans (image_mono (closedBall_subset_closedBall hρ')),hJet,y,hy,J,β,hJ,hJ0,hImg,
    L.U∩O,L.Uopen.inter hO,subset_inter (fill_sub_source L) hKO,
    fun z hz=>by rw[hEq hz];exact hConj z hz.2,hAE⟩
  exact ⟨T,rfl,HEq.rfl,rfl⟩
end GeneralMultibrot.ActualPrimitiveUniversalCorridorAtlas
