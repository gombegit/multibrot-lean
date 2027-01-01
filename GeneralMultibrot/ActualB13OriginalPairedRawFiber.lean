/- Every actual d-element selected original boundary fiber is
transported by the SAME original ray comparison. A genuine
pair-power label at EACH rank identifies the actual image
return mark, including nonperiodic intermediate preimages.
The selected filled fiber is then obtained from the actual
MarkedStrip equality, not an assumed image of continua. -/
module
public import GeneralMultibrot.ActualB13OriginalRawSourceGraph
public import GeneralMultibrot.ActualCompleteRawStrip
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualLandingPhasePeriod GeneralMultibrot.ActualPuzzlePullbackRecurrence
open GeneralMultibrot.ActualCommonMarkedSectorTransfer
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_original_raw_rank_fiber_image {d m:ℕ}(hd:2≤d)
    {a b x y:ℂ}(ha:a∈multibrotSet d)(hb:b∈multibrotSet d){A B H:ℝ}
    (hA:A∈landingAngles d hd a x)(hB:B∈landingAngles d hd a x)
    (hA':A∈landingAngles d hd b y)(hB':B∈landingAngles d hd b y)
    {C W C' W':Set ℂ}(M:MarkedStrip hd a m x A B H C W)
    (M':MarkedStrip hd b m y A B H C' W')(F:ℂ≃ₜℂ)
    (hW:F '' closure W=closure W')
    (hRay:∀u∈pulledPhases d m (range (pairPhases A B)),∀t:ℝ,0<t→
      F (rayPt (fun p=>globalChi d hd p.1 p.2) a u t)=rayPt (fun p=>globalChi d hd p.1 p.2) b u t):
    F '' range M.x=range M'.x:=by
  have hP(θ:ℝ)(h:(phaseAngle θ)^(d^m)=phaseAngle A∨(phaseAngle θ)^(d^m)=phaseAngle B):
      phaseAngle θ∈pulledPhases d m (range (pairPhases A B)):=by
    refine ⟨norm_phaseAngle θ,?_⟩
    rcases h with h|h
    · exact ⟨0,by simpa[pairPhases] using h.symm⟩
    · exact ⟨1,by simpa[pairPhases] using h.symm⟩
  have hLand (θ:ℝ) {z:ℂ}(hθ:θ∈landingAngles d hd a z)
      (h:phaseAngle θ∈pulledPhases d m (range (pairPhases A B))):
      θ∈landingAngles d hd b (F z):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle θ)) (𝓝[>]0) (𝓝 (F z))
    exact ((F.continuous.tendsto z).comp hθ).congr' (by
      filter_upwards[self_mem_nhdsWithin] with t ht
      exact hRay _ h t ht)
  have hLand' (θ:ℝ) {z:ℂ}(hθ:θ∈landingAngles d hd b z)
      (h:phaseAngle θ∈pulledPhases d m (range (pairPhases A B))):
      θ∈landingAngles d hd a (F.symm z):=by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle θ)) (𝓝[>]0) (𝓝 (F.symm z))
    exact ((F.symm.continuous.tendsto z).comp hθ).congr' (by
      filter_upwards[self_mem_nhdsWithin] with t ht
      rw[Function.comp_apply,←hRay _ h t ht,F.symm_apply_apply])
  have hPowL(i:Fin d): (phaseAngle (M.L i))^(d^m)=phaseAngle A∨(phaseAngle (M.L i))^(d^m)=phaseAngle B:=
    (M.pair_power i).elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
  have hPowR(i:Fin d): (phaseAngle (M'.L i))^(d^m)=phaseAngle A∨(phaseAngle (M'.L i))^(d^m)=phaseAngle B:=
    (M'.pair_power i).elim (fun h=>Or.inl h.1) (fun h=>Or.inr h.1)
  apply subset_antisymm
  · rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    have hCl:(M.x i)∈closure W:=(M.boundary_fiber ▸ mem_range_self i).1
    have hCl':F (M.x i)∈closure W':=hW ▸ mem_image_of_mem F hCl
    have hθ:=hLand (M.L i) (M.pair_gap i).1.1 (hP _ (hPowL i))
    have him:=image_ray_lands hd (globalChart d hd) hb (norm_phaseAngle (M.L i)) m hθ
    have hFy:orbitPoint d b (F (M.x i)) m=y:=by
      rcases hPowL i with h|h
      · rw[h] at him;exact tendsto_nhds_unique him hA'
      · rw[h] at him;exact tendsto_nhds_unique him hB'
    rw[M'.boundary_fiber]
    exact ⟨hCl',hFy⟩
  · rintro _ ⟨j,rfl⟩
    have hCl:(M'.x j)∈closure W':=(M'.boundary_fiber ▸ mem_range_self j).1
    have hCl':F.symm (M'.x j)∈closure W:=by
      obtain ⟨z,hz,he⟩:=hW.symm ▸ hCl
      rw[←he,F.symm_apply_apply];exact hz
    have hθ:=hLand' (M'.L j) (M'.pair_gap j).1.1 (hP _ (hPowR j))
    have him:=image_ray_lands hd (globalChart d hd) ha (norm_phaseAngle (M'.L j)) m hθ
    have hFx:orbitPoint d a (F.symm (M'.x j)) m=x:=by
      rcases hPowR j with h|h
      · rw[h] at him;exact tendsto_nhds_unique him hA
      · rw[h] at him;exact tendsto_nhds_unique him hB
    refine ⟨F.symm (M'.x j),?_,F.apply_symm_apply _⟩
    rw[M.boundary_fiber]
    exact ⟨hCl',hFx⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
