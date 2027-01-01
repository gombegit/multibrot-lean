/-
Actual full phase bijection carries neighboring true physical rays to
neighboring true intrinsic rays. Both the four-ray opposite-separation
input and the complete phase bijection are actual analytic/topological
results, rather than a presumed angle substitution.
-/
module
public import GeneralMultibrot.ActualPhaseAdjacencyCore
public import GeneralMultibrot.ActualHybridSatellitePhaseBijection
public import GeneralMultibrot.ActualHybridOppositePhaseSeparation

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualPhaseAdjacencyCore GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualHybridSatellitePhaseBijection GeneralMultibrot.ActualHybridOppositePhaseSeparation
open GeneralMultibrot.ActualSatellitePortraitCard GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
noncomputable section
namespace GeneralMultibrot.ActualHybridPhaseAdjacency
set_option maxHeartbeats 1800000

/-- True intrinsic adjacency of the two phase images under an actual
open chart, actual full landed-phase bijection and actual circular
limit. The conclusion allows either orientation of the circle.
This is the exact combinatorial adjacency interface for a genuine
physical characteristic-pair side transfer. -/
theorem actual_hybrid_adjacent_phase_transfer {d:ℕ} (hd:2≤d) {c a b:ℂ}
    (hc:c∈multibrotSet d) (ha:a∈multibrotSet d)
    {K V:Set ℂ} (hK:IsCompact K) (hb:b∈K) (hKG:K⊆filledJuliaSet d c)
    (hVo:IsOpen V) (hKV:K⊆V)
    {J H:ℂ→ℂ} (hJc:ContinuousOn J V) (hJi:InjOn J V)
    (hJopen:∀W:Set ℂ,IsOpen W→W⊆V→IsOpen (J '' W))
    (hImg:J '' K=filledJuliaSet d a)
    (hBij:BijOn H (actualLandedPhases d hd c b) (actualLandedPhases d hd a (J b)))
    (hLim:∀u∈actualLandedPhases d hd c b,
      Tendsto (fun t=>globalPhi d hd a (J (rayPt (fun p=>globalChi d hd p.1 p.2) c u t))) (𝓝[>] 0) (𝓝 (H u)))
    {A B α β:ℝ} (hG:NextGap (landingAngles d hd c b) A B) (hB1:B<A+1)
    (hα:phaseAngle α=H (phaseAngle A)) (hβ:phaseAngle β=H (phaseAngle B))
    (hαβ:α<β) (hβ1:β<α+1) :
    NextGap (landingAngles d hd a (J b)) α β ∨
      NextGap (landingAngles d hd a (J b)) β (α+1) := by
  let Θ:=landingAngles d hd c b
  let Ξ:=landingAngles d hd a (J b)
  let φ:ℝ→ℂ:=fun t=>H (phaseAngle t)
  have hSrc (s:ℝ) (hs:s∈Θ) : phaseAngle s∈actualLandedPhases d hd c b := ⟨norm_phaseAngle s,hs⟩
  have hTar (s:ℝ) (hs:s∈Θ) : φ s∈actualLandedPhases d hd a (J b) := hBij.mapsTo (hSrc s hs)
  have hShift:∀s∈Θ,∀k:ℤ,s+k∈Θ := fun _ hs k=>landingAngles_add_int hs k
  have hPeriodic:∀s∈Θ,∀k:ℤ,φ (s+k)=φ s := by
    intro s hs k
    dsimp [φ];rw [phaseAngle_add_int]
  have hInj:∀s∈Θ,∀t∈Θ,φ s=φ t→phaseAngle s=phaseAngle t :=
    fun s hs t ht he=>hBij.injOn (hSrc s hs) (hSrc t ht) he
  have hOnto:∀s∈Ξ,∃t∈Θ,φ t=phaseAngle s := by
    intro s hs
    obtain ⟨u,hu,he⟩:=hBij.surjOn (show phaseAngle s∈actualLandedPhases d hd a (J b) from ⟨norm_phaseAngle s,hs⟩)
    obtain ⟨t,ht⟩:=exists_real_angle hu.1
    have htL:t∈Θ := by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle t)) (𝓝[>] 0) (𝓝 b)
      rw [ht];exact hu.2
    exact ⟨t,htL,by dsimp [φ];rw [ht,he]⟩
  have hLand (s:ℝ) (hs:s∈Θ):Tendsto (fun t=>physicalStrip hd c (t,s)) (𝓝[>] 0) (𝓝 b) := by
    simp only [physicalStrip_eq_angle_ray];exact hs
  have hCircle (s:ℝ) (hs:s∈Θ):Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,s)))) (𝓝[>] 0) (𝓝 (φ s)) := by
    simp only [physicalStrip_eq_angle_ray];exact hLim _ (hSrc s hs)
  have hOpp:∀s∈Θ,∀t∈Θ,∀u∈Θ,∀v∈Θ,s<u→u<t→t<v→v<s+1→
      ∀M:Set ℂ,IsPreconnected M→(∀w∈M,‖w‖=1)→φ u∈M→φ v∈M→φ s∉M→φ t∉M→False := by
    intro s hs t ht u hu v hv hsu hut htv hv1 M hM hMN huM hvM hsM htM
    exact opposite_rays_no_connected_intrinsic_arc hd hc ha (hsu.trans hut) (htv.trans hv1)
      ⟨hsu,hut⟩ ⟨htv,hv1⟩ (hLand s hs) (hLand t ht) (hLand u hu) (hLand v hv)
      hK hb hKG hVo hKV hJc hJi hJopen hImg
      (hTar s hs).1 (hTar t ht).1 (hTar u hu).1 (hTar v hv).1 hM hMN
      (fun _ hz=>⟨fun he=>hsM (he ▸ hz),fun he=>htM (he ▸ hz)⟩) huM hvM
      (hCircle s hs) (hCircle t ht) (hCircle u hu) (hCircle v hv)
  have hAphase:φ A=phaseAngle α := hα.symm
  have hBphase:φ B=phaseAngle β := hβ.symm
  have hAdj:=adjacency_of_no_opposite_connected_arc hShift hPeriodic hInj hOnto hOpp hG hB1 hAphase hBphase hαβ hβ1
  have hαL:α∈Ξ := by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle α)) (𝓝[>] 0) (𝓝 (J b))
    rw [hα];exact (hTar A hG.1).2
  have hβL:β∈Ξ := by
    change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a (phaseAngle β)) (𝓝[>] 0) (𝓝 (J b))
    rw [hβ];exact (hTar B hG.2.1).2
  rcases hAdj with h|h
  · exact Or.inl ⟨hαL,hβL,hαβ,hβ1.le,h⟩
  · have hα1:α+1∈Ξ := by simpa only [Int.cast_one] using landingAngles_add_int hαL (1:ℤ)
    exact Or.inr ⟨hβL,hα1,hβ1,by linarith,h⟩

end GeneralMultibrot.ActualHybridPhaseAdjacency
