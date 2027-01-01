/- True marked maximal wave prefix starts at the compact source
obstacle, without assuming a physical point landing. -/
module
public import GeneralMultibrot.ActualDLWaveActualSeed
public import GeneralMultibrot.CanonicalActualFanPrefixExtraction

@[expose] public section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDLMaximalInitialLift
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1200000

theorem actual_wave_seed_start {B:ℝ}{q f:ℂ→ℂ}{D O S₀ T:Set ℂ}
    (A:MarkedInitialLift B q f D)(hO:IsOpen O)(hOD:O⊆D)(hi:InjOn f O)
    (hSO:S₀⊆O)(hST:f '' S₀=T)
    (hAS:A.seed=(invFunOn f O)∘q)
    {x:ℝ}(hx:x∈Ioo 0 B)
    (hLow:∃ε>0,∃s∈Ioo (0:ℝ) 1,∀x'∈ball x ε,∀t∈Ioc 0 s,linePt x' t∈A.L)
    (hT:Tendsto (targetLeaf q x) (𝓝[>] (0:ℝ)) (𝓝ˢ T))
    {τ:ℝ}(hτ:0<τ):
    Tendsto (normalizedLift A x τ) (𝓝[>] (0:ℝ)) (𝓝ˢ S₀):=by
  obtain ⟨ε,hε,s,hs,hLow⟩:=hLow
  let b:=fun t:ℝ=>A.endpoint (linePt x t)
  have hStart:Tendsto b (𝓝[>] (0:ℝ)) (𝓝ˢ S₀):=by
    intro W hW
    obtain ⟨V,hVo,hSV,hVW⟩:=mem_nhdsSet_iff_exists.mp hW
    have hF:IsOpen (f '' (O∩V)):=TauCeti.isOpen_image_of_differentiableOn_of_injOn (hO.inter hVo)
      (A.fdiff.mono (inter_subset_left.trans hOD)) (hi.mono inter_subset_left)
    have hTF:T⊆f '' (O∩V):=hST ▸ image_mono (subset_inter hSO hSV)
    change ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),b t∈W
    filter_upwards [hT.eventually (hF.mem_nhdsSet.mpr hTF),Ioo_mem_nhdsGT hs.1] with t htF ht
    obtain ⟨z,hz,hzf⟩:=htF
    have hEq:b t=A.seed (linePt x t):=(actual_low_seed_endpoint A hx hε hs hLow ⟨ht.1,ht.2.le⟩).2
    change b t∈W
    rw [hEq,hAS]
    change invFunOn f O (q (linePt x t))∈W
    rw [←show f z=q (linePt x t) from hzf,hi.leftInvOn_invFunOn hz.1]
    exact hVW hz.2
  exact hStart.comp (actual_positive_scale_lower_nhds hτ)

end GeneralMultibrot.ActualDLRealAttachment
