/-
DL5 new-strip finite real endpoints of the SAME actual selected
physical excursion. Completed physical endpoints require only the
true landed path; in measured wave application they exist for a.e.
complete source leaf by actual finite derivative length. No physical
boundary extension is presumed. Both real deck limits belong to
the particular existing new-strip inverse lift.
-/
module
public import GeneralMultibrot.CanonicalActualGapPhase
public import GeneralMultibrot.CanonicalActualOneHoleDeckPath
public import GeneralMultibrot.ActualJordanRingHeight
public import GeneralMultibrot.CanonicalActualInternalGapReplacement

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000

/-- Actual completed physical arc has finite lower endpoints in
its same already chosen genuine universal strip lift. -/
theorem actual_physical_excursion_new_real_limits {U T:Set ℂ}(hTc:IsCompact T)
    (B:RingCoordinates U T)(R:ReflectedOrdinaryEnd B.theta B.P B.h)
    {p q:ℂ}(Γ:Path p q)(hp:p∈T)(hq:q∈T)
    (hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\T)
    {ζ:ℝ→ℂ}(ζc:ContinuousOn ζ (Ioo 0 1))(ζm:MapsTo ζ (Ioo 0 1) (S B.h))
    (ζP:∀t∈Ioo 0 1,B.P (ζ t)=Γ.extend t):
    ∃ x y:ℝ,Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))∧
      Tendsto ζ (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)):=by
  obtain ⟨q₀,hq₀,hPhase₀⟩:=actual_completed_gap_start_phase B.exteriorPair hTc Γ hp
    (fun t ht=>(hΓ t ht).2)
  obtain ⟨q₁,hq₁,hPhase₁⟩:=actual_completed_gap_finish_phase B.exteriorPair hTc Γ hq
    (fun t ht=>(hΓ t ht).2)
  obtain ⟨β,_,_,hβ⟩:=actual_one_hole_path_lift_both_lower
    B.exteriorPair (show U\T⊆Tᶜ from fun _ hz=>hz.2) B.chart.af R B.fibers
    Γ.continuous_extend.continuousOn ζc ζm ζP hq₀ hq₁ hPhase₀ hPhase₁
  let x:ℝ:=(β.path 0).re
  let y:ℝ:=(β.path 1).re
  let βP:=actualProperPath β
  have hβ0:β.path 0=(x:ℂ):=by apply Complex.ext <;> simp [x,β.start.2]
  have hβ1:β.path 1=(y:ℂ):=by apply Complex.ext <;> simp [y,β.finish.2]
  have hl:Tendsto βP.extend (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)):=by
    have he:=((βP.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto).mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
    simpa [βP,actualProperPath,Path.extend_zero,hβ0] using he
  have hr:Tendsto βP.extend (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)):=by
    have he:=((βP.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto).mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
    simpa [βP,actualProperPath,Path.extend_one,hβ1] using he
  have he:∀t∈Ioo (0:ℝ) 1,βP.extend t=ζ t:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hβ ⟨t,ht.1.le,ht.2.le⟩ ht).1
  refine ⟨x,y,hl.congr' ?_,hr.congr' ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using he t ht
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht using he t ht

end GeneralMultibrot.ActualDLRealAttachment
