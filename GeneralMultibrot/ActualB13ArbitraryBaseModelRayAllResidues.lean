/-  The complete original base raw fiber's global mark match
registers ANY selected model anchor ray, not just the canonical
left/right endpoints, at every actual relative forward residue.
This supplies all rotation phases of the previous stage's
seed, with the very same Q and finite original dictionary. -/
module
public import GeneralMultibrot.ActualB13AnyInitialAnchorRaySameRegistry
public import GeneralMultibrot.ActualB13ForwardRawModelOccurrence
@[expose] public section
noncomputable section
open Bornology GeneralMultibrot.DynamicalRays
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualAKLSAllDepthPhaseFamily GeneralMultibrot.ActualIntrinsicCompleteLiftPortrait
open GeneralMultibrot.ActualCommonMarkedInversePhaseSets GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualALHybridCompleteMarks GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualDynamicalBoettcher (globalChi globalPhi)
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
open GeneralMultibrot.CanonicalFullContinuum (actualRayLandingPairs)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 5100000

theorem actual_arbitrary_base_model_ray_all_residues
    {d N M n:ℕ}(hd:2≤d)(hN:0<N)(hn:0<n){a b:ℂ}(ha:a∈RepellingInfinite d)(hb:b∈RepellingInfinite d)
    {S:StrongPairedReturn d hd a b N}(C:SharedRelativeCharts S)(P:PhaseFamily C)
    (hAligned:∀j u,u∈physicalFullPulledPhases S.base.left j C.x→P.Ha j u=P.Hb j u)
    (Ja Jb Q:ℂ≃ₜℂ)(hJa:∀z,Ja z=C.Ca.J z)(hJb:∀z,Jb z=C.Cb.J z)
    {α β:ℂ}(hα:α≠0)(hβ:β≠0)
    (hInf:Tendsto (fun z:ℂ=>Ja z/z) (cobounded ℂ) (𝓝 α))
    (hInG:Tendsto (fun z:ℂ=>Jb z/z) (cobounded ℂ) (𝓝 β))
    {ι:Type}(R:ι→OriginalRawRankBand hd a S.base.left.L)
    (Seed:OriginalForwardRankSeed hd a S.base.left.L)
    (G:OriginalGridRegistry R Seed M)(j:Fin n→ι)
    (hm:∀i:Fin n,(R (j i)).m=N*n-(N*(i.val+1)-1))
    (hy:∀i:Fin n,(R (j i)).y=(R (j ⟨0,hn⟩)).y)
    {L:Set ℂ}(hF:∀i:Fin n,(R (j i)).F=(criticalIter d a)^[N*(i.val+1)] '' L)
    {Y L₀ L₁:Set ℂ}(hY:Y⊆littleFill S.base.right.L)
    (hA:TrueGlobalMarkMatch hd a C.Ca.a C.Ca.J (range (R (j ⟨0,hn⟩)).R.x) L₀)
    (hB:TrueGlobalMarkMatch hd b C.Cb.a C.Cb.J Y L₁)
    (hQF:Q '' range (R (j ⟨0,hn⟩)).R.x=Y)
    (Θ:OriginalGridIndex R M→ℝ)
    (hLim:∀k,Tendsto (fun t:ℝ=>globalPhi d hd C.Ca.a
      (Ja (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A k)) t)))
      (𝓝[>]0) (𝓝 (phaseAngle (Θ k))))
    (hRay:∀k:OriginalGridIndex R M,∀t:ℝ,0<t→
      Q (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle (G.A k)) t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (G.A k)) t)
    {x y:ℂ}{A:ℝ}(hx:x∈L₀)
    (hLandA:A∈landingAngles d hd C.Ca.a x)
    (hLandB:A∈landingAngles d hd C.Cb.a y):
    ∀i:Fin n,∃e:OriginalGridIndex R M,
      Ja (G.x e)=(criticalIter d C.Ca.a)^[i.val] x∧
      Jb (Q (G.x e))=(criticalIter d C.Cb.a)^[i.val] y∧
      phaseAngle ((d:ℝ)^i.val*A)=phaseAngle (Θ e):=by
  let j₀:=j ⟨0,hn⟩
  have hJAf:(Ja:ℂ→ℂ)=C.Ca.J:=funext hJa
  have hJBf:(Jb:ℂ→ℂ)=C.Cb.J:=funext hJb
  have hRay₀:∀u∈Prod.fst '' actualRayLandingPairs hd a (range (R j₀).R.x),∀t:ℝ,0<t→
      Q (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=
      rayPt (fun p=>globalChi d hd p.1 p.2) b u t:=by
    rintro u ⟨⟨u,z⟩,hz,rfl⟩ t ht
    let k:OriginalGridIndex R M:=Sum.inl ⟨j₀,⟨(u,z),hz⟩⟩
    have h:=hRay k t ht
    have he:phaseAngle (G.A k)=u:=G.rawPhase j₀ ⟨(u,z),hz⟩
    rwa[he] at h
  have hMatch:=actual_paired_model_raw_fiber_phase_match hd ha hb C P hAligned
    (hJAf ▸ Ja.isHomeomorph) (hJBf ▸ Jb.isHomeomorph) hα hβ
    (by simpa only[hJa] using hInf) (by simpa only[hJb] using hInG)
    Q (R j₀).hSub hY hA hB hQF hRay₀
  obtain ⟨u,z,hz,hz',hX,hy',hLA,hLB⟩:=hMatch (phaseAngle A) x ⟨norm_phaseAngle _,hx,hLandA⟩
  have hYeq:C.Cb.J (Q z)=y:=tendsto_nhds_unique hy'.2.2 hLandB
  have hCa:∀z∈C.Ca.V0,Ja ((criticalIter d a)^[N] z)=criticalIter d C.Ca.a (Ja z):=by
    intro z hz;simpa only[hJa] using C.Ca.Conj z hz
  have hCb:∀z∈C.Cb.V0,Jb ((criticalIter d b)^[N] z)=criticalIter d C.Cb.a (Jb z):=by
    intro z hz;simpa only[hJb] using C.Cb.Conj z hz
  have hIa:Ja '' littleFill S.base.left.L=filledJuliaSet d C.Ca.a:=by simpa only[hJa] using C.Ca.Img
  have hIb:Jb '' littleFill S.base.right.L=filledJuliaSet d C.Cb.a:=by simpa only[hJb] using C.Cb.Img
  have hm₀:(R j₀).m=N*n-(N-1):=by simpa[j₀] using hm ⟨0,hn⟩
  have hF₀:(R j₀).F=(criticalIter d a)^[N] ''L:=by simpa[j₀] using hF ⟨0,hn⟩
  intro i
  exact actual_forward_raw_model_occurrence hN i.isLt ha.1 hb.1 C.Ca.ha.1 C.Cb.ha.1
    S.base.right.L R Seed G j₀ (j i) hm₀ (hm i) (hy i) hF₀ (hF i)
    Ja Jb Q C.Ca.Vo C.Cb.Vo C.Ca.KV C.Cb.KV hCa hCb hIa hIb Θ hLim hRay
    hz (hY hz'.2.1) ((hJa _).trans hX) ((hJb _).trans hYeq) hz'.2.2 hLandA hLandB
    (by simpa only[hJa] using hLA) (by simpa only[hJb] using hLB)

end GeneralMultibrot.ActualNormalizedFilledEnd
