/- The first bush has many accesses but only one physical
divider. Every ray at that divider belongs to the full rank
registry, not merely the left and right characteristic rays.
The actual paired raw-fiber model phase transport registers it. -/
module
public import GeneralMultibrot.ActualB13PairedModelRawFiberPhaseMatch
public import GeneralMultibrot.ActualB13CompleteOriginalGridRegistry
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualAKLSAllDepthPhaseFamily
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

theorem actual_any_initial_anchor_ray_same_registry
    {d N M:ℕ}(hd:2≤d){a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb Q:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {ι:Type}(R:ι→OriginalRawRankBand hd a S.base.left.L)
    (Seed:OriginalForwardRankSeed hd a S.base.left.L)
    (G:OriginalGridRegistry R Seed M)(j₀:ι)
    {Y L L':Set ℂ}(hY:Y⊆littleFill S.base.right.L)
    (hA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (range (R j₀).R.x) L)
    (hB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J Y L')
    (hQF:Q '' range (R j₀).R.x=Y)
    (Θ:OriginalGridIndex R M→ℝ)
    (hLim:∀k,Tendsto (fun t:ℝ=>globalPhi d hd C.Ca.a
      (Ja (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A k)) t))) (𝓝[>]0)
      (𝓝 (phaseAngle (Θ k))))
    (hRay:∀k:OriginalGridIndex R M,∀t:ℝ,0<t→
      Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A k)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (G.A k)) t)
    {x y:ℂ}{A:ℝ}(hx:x∈L)
    (hLandA:A∈landingAngles d hd C.Ca.a x)
    (hLandB:A∈landingAngles d hd C.Cb.a y):
    ∃e:OriginalGridIndex R M,Ja (G.x e)=x∧Jb (Q (G.x e))=y∧phaseAngle A=phaseAngle (Θ e):=by
  have hJAf:(Ja:ℂ→ℂ)=C.Ca.J:=funext hJa
  have hJBf:(Jb:ℂ→ℂ)=C.Cb.J:=funext hJb
  have hRay₀:∀u∈Prod.fst '' actualRayLandingPairs hd a (range (R j₀).R.x),∀t:ℝ,0<t→
      Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=rayPt (fun p=>globalChi d hd p.1 p.2) b u t:=by
    rintro u ⟨⟨u,z⟩,hz,rfl⟩ t ht
    let k:OriginalGridIndex R M:=Sum.inl ⟨j₀,⟨(u,z),hz⟩⟩
    have h:=hRay k t ht
    have he:phaseAngle (G.A k)=u:=G.rawPhase j₀ ⟨(u,z),hz⟩
    rwa[he] at h
  have hM:=actual_paired_model_raw_fiber_phase_match hd ha hb C P hAligned
    (hJAf ▸ Ja.isHomeomorph) (hJBf ▸ Jb.isHomeomorph) hα hβ
    (by simpa only[hJa] using hInf) (by simpa only[hJb] using hInG)
    Q (R j₀).hSub hY hA hB hQF hRay₀
  obtain ⟨u,z,hz,hz',hX,hy',hLA,hLB⟩:=
    hM (phaseAngle A) x ⟨norm_phaseAngle _,hx,hLandA⟩
  have hy:C.Cb.J (Q z)=y:=tendsto_nhds_unique hy'.2.2 hLandB
  let e:OriginalGridIndex R M:=Sum.inl ⟨j₀,⟨(u,z),hz⟩⟩
  have heX:G.x e=z:=G.rawVertex j₀ ⟨(u,z),hz⟩
  have heA:phaseAngle (G.A e)=u:=G.rawPhase j₀ ⟨(u,z),hz⟩
  have H:=hLim e
  rw[heA] at H
  refine ⟨e,?_,?_,?_⟩
  · rw[heX,hJa,hX]
  · rw[heX,hJb,hy]
  · exact tendsto_nhds_unique (by simpa only[hJa] using hLA) H

end GeneralMultibrot.ActualNormalizedFilledEnd
