/- The actual terminal point of a literal completed H4 prefix
lies in the closed deepest physical window in the no-spiral
case. The return band is expressed in the actual ORIGINAL
ordinary coordinate through the local embedded transport
and the true low sewn germ, not a globally defined annular
return around the individual inflated compact bush. -/
module
public import GeneralMultibrot.ActualDLH4PhysicalTerminalPath
public import GeneralMultibrot.ActualDLH4ReferencePhaseReflect
public import GeneralMultibrot.ActualDLPhysicalRegistryCohort
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLPhysicalWindowTerminal
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1300000

theorem actual_H4_physical_terminal_behind_window_low {Y K X E B W:Set ℂ}
    (A₀:FilledEnd Y K)(hX:IsOpen X)(hE:IsCompact E)(hEX:E⊆X)(hXV:X⊆A₀.V)
    (A:RingCoordinates A₀.D B)(D:RingCoordinates A₀.D (A₀.H ''E))
    (D₀:RingCoordinates X E)(RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (R₀:ReflectedOrdinaryEnd D₀.theta D₀.P D₀.h)(Esl:EndTransport D₀.P D.P A₀.H D₀.h D.h)
    {J:ℂ→ℂ}(Jm:MapsTo J (S D.h) (S A.h))(Je:∀z∈S D.h,A.P (J z)=D.P z)
    {g ξ:ℝ→ℂ}(gc:ContinuousOn g (Icc 0 1))
    (hg:∀t∈Ioo (0:ℝ) 1,ξ t∈S D.h∧g t=J (ξ t))
    {η:ℝ}(hη:Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (η:ℂ)))
    {v:ℂ}(hv:v∈E)(hg0:g 0∈S A.h)(hV:A.P (g 0)=A₀.H v)
    {ν:ℝ→ℝ}{a η₀ M:ℝ}(hRef:Esl.k a=η₀)(hNear:|ν η-ν η₀|≤M)
    (hBand:∀x:ℝ,|ν (Esl.k x)-ν (Esl.k a)|≤M→
      ∀w:ℝ→ℂ,Tendsto w (𝓝[>] 0) (𝓝 (R₀.axisPhase x))→
        (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈GeneralMultibrot.ExteriorWinding.exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),D₀.phi (w t)∈W):
    v∈closure W:=by
  obtain ⟨w,Γ,hΓ,hOL⟩:=actual_H4_physical_terminal_path A₀ hX hE hEX hXV A D RD Jm Je gc hg hη hv hg0 hV
  obtain ⟨x,hx⟩:=Esl.ks η
  have hOrd:=actual_H4_reference_phase_reflect_local hX hE D₀ D R₀ RD Esl Γ hv hΓ
    (show Tendsto (D.theta∘A₀.H∘Γ.extend) (𝓝[>] (0:ℝ)) (𝓝 (RD.axisPhase (Esl.k x))) from by rw [hx];exact hOL)
  have hL:Tendsto Γ.extend (𝓝[>] (0:ℝ)) (𝓝 v):=by
    simpa only [Path.extend_zero] using Γ.continuous_extend.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hExt:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),Γ.extend t∈Eᶜ:=by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    exact (hΓ _ ht).2
  exact actual_window_band_terminal D₀ R₀ hL hExt hOrd (hBand x (by rw [hx,hRef];exact hNear))

end GeneralMultibrot.ActualDLRealAttachment
