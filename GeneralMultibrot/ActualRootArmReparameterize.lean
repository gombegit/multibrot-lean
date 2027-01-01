/- Change width parameters to the genuine multiplier-chart radius.
This preserves physical endpoints and the exact common root arm. -/
module
public import GeneralMultibrot.ActualRootRadiusInverse
public import GeneralMultibrot.ActualCrossRootStageD
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped unitInterval
open GeneralMultibrot.SatellitePrescribedAttractingModel
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualLogRayDepth
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1400000
theorem actual_reparameterize_root_arm {d N:ℕ}(hd:2≤d)
    {Q:ℝ}(hQ:0<Q)(hQ1:Q<1){Ψ:ℂ→ℂ}{ξ ζ:ℂ}
    {c:ℝ→ℂ}{F:ℝ→I→ℂ}
    (hc:∀ q∈Icc 0 Q,c q=Ψ ((chartRadius d q:ℂ)*ξ))
    (hF:ContinuousOn (fun p:ℝ × I=>F p.1 p.2) (Icc 0 Q×ˢuniv))
    (hStart:∀ q∈Icc 0 Q,F q 0=orbitPoint d (c q) 0 N)
    (hEnd:∀ q∈Icc 0 Q,F q 1=logRay d hd (c q) ζ)
    (hAvoid:∀ q∈Icc 0 Q,∀ t,F q t∉criticalPrefixSet d (c q) N) :
    ∃ G:ℝ→I→ℂ,PhysicalRootArm d hd Ψ ξ N ζ (chartRadius d Q) G ∧
      G (chartRadius d Q)=F Q∧G 1=F 0:=by
  obtain ⟨W,hWc,hWQ,hW0,hW⟩:=actual_width_inverse hd hQ hQ1
  let G:ℝ→I→ℂ:=fun r t=>F (W r) t
  have hCW(r:ℝ)(hr:r∈Icc (chartRadius d Q) 1):c (W r)=Ψ ((r:ℂ)*ξ):=by
    rw [hc _ (hW r hr).1,(hW r hr).2]
  refine ⟨G,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · have hA:ContinuousOn (fun p:ℝ × I=>W p.1) (Icc (chartRadius d Q) 1×ˢuniv):=
      hWc.comp continuousOn_fst fun p hp=>hp.1
    exact hF.comp (f:=fun p:ℝ × I=>(W p.1,p.2)) (hA.prodMk continuousOn_snd) (fun p hp=>⟨(hW p.1 hp.1).1,mem_univ _⟩)
  · intro r hr
    dsimp [G]
    rw [hStart _ (hW r hr).1,hCW r hr]
    rfl
  · intro r hr
    dsimp [G]
    rw [hEnd _ (hW r hr).1,hCW r hr]
  · intro r hr t
    dsimp [G]
    rw [←hCW r hr]
    exact hAvoid _ (hW r hr).1 t
  · simp [G,hWQ]
  · simp [G,hW0]

end GeneralMultibrot.ActualMotionQuasisymmetry
