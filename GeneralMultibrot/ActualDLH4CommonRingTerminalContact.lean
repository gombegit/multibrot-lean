/- Actual completed earlier prefix terminal and the selected
new ordinary access. At an interior original leaf parameter
the terminal physical point lies off the old bush. The whole
actual closed prefix lift therefore ends at the true interior
strip point, and the common physical nested square determines
the same endpoint for the included new access. Retain its
actual MixedContactLabel and actual compact ContactWitness. -/
module
public import GeneralMultibrot.ActualDLH4CommonPhysicalRingSquare
public import GeneralMultibrot.ActualDLNestedCompletedContact
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Genuine completed old-prefix lift ends at the true physical
interior point whenever the actual terminal is off the old hole. -/
theorem actual_H4_completed_prefix_interior_endpoint {U K:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)
    {p q:ℂ}(Γ:Path p q)(hq:q∈U\K)
    {g:ℝ → ℂ}(gc:Continuous g)(gm:MapsTo g Ipar (S A.h))
    (he:∀t∈Ipar,A.P (g t)=Γ.extend t):
    g 1∈S A.h ∧ A.P (g 1)=q:=by
  let r:ℝ → ℝ:=fun t=>1-t
  have rc:Continuous r:=continuous_const.sub continuous_id
  have rm:MapsTo r Ipar Ipar:=fun t ht=>⟨by dsimp [r];linarith [ht.2],by dsimp [r];linarith [ht.1]⟩
  have r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa [r] using rc.continuousAt.tendsto.mono_left (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hΓL:Tendsto (Γ.extend∘r) (𝓝[>] (0:ℝ)) (𝓝 q):=by
    simpa only [Path.extend_one] using Γ.continuous_extend.continuousAt.tendsto.comp r0
  obtain ⟨w,hw,hP,hL⟩:=actual_AF_interior_start_limit (hU.sdiff hK.isClosed) A.chart.af
    (Γ.continuous_extend.comp rc).continuousOn ((gc.comp rc).continuousOn) (gm.comp rm)
    (fun t ht=>he _ (rm ht)) hq hΓL
  have hgL:Tendsto (g∘r) (𝓝[>] (0:ℝ)) (𝓝 (g 1)):=gc.continuousAt.tendsto.comp r0
  have hwEq:w=g 1:=tendsto_nhds_unique hL hgL
  exact hwEq ▸ ⟨hw,hP⟩

/-- True compact terminal contact witness, at exactly the
selected completed earlier lift endpoint. No local canonical
new-end deck is chosen independently of the actual common
physical comparison. -/
theorem actual_H4_common_ring_terminal_contact {U K T V B:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)(A:RingCoordinates U K)(D:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(Ao:RingCoordinates V B)
    {rho:ℂ → ℂ}(E:EndTransport A.P Ao.P rho A.h Ao.h)
    {J:ℂ → ℂ}(Jd:DifferentiableOn ℂ J (S D.h))(Jm:MapsTo J (S D.h) (S A.h))
    (Je:∀z∈S D.h,A.P (J z)=D.P z)
    (Ji:J ''S D.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    {p q:ℂ}(Γ:Path p q){γ:ℝ → ℂ}
    (γc:ContinuousOn γ Ipar)(γm:MapsTo γ Ipar (S D.h))
    (hγ:∀t∈Ipar,D.P (γ t)=Γ.extend t)
    {w:ℂ}(hw:w∈S A.h)(hP:A.P w=p)
    {y:ℝ}(hMark:MixedContactLabel (T:=T) A RA y w)
    (hLimit:Tendsto (E.T∘J∘γ) (𝓝[>] (0:ℝ)) (𝓝 (E.T w))):
    ContactWitness A.h D.h J y w ∧ Tendsto (J∘γ) (𝓝[>] (0:ℝ)) (𝓝 w):=
  ⟨actual_mixed_contact_witness A RA hT Ji hMark,
    actual_H4_terminal_through_common_ring hU hK A D Ao E Jd Jm Je Γ γc γm hγ hw hP hLimit⟩

end GeneralMultibrot.ActualDLRealAttachment
