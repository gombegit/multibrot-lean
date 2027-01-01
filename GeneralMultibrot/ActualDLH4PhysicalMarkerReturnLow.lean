/- Actual H4 ordinary return phase for a selected local inverse
compact component in a larger sewn cap. The return belongs to
the true low germ ONLY; no global annular covering of that
individual component is asserted. The full physical
MarkedReturn commutes with both projections, even if other
inverse bushes occur in the same cap. -/
module
public import GeneralMultibrot.ActualDLH4PhysicalMarkerReturnPhase
@[expose] public section
open Set Function Filter Topology Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1550000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_physical_marker_return_phase_low {X T U E V K W B:Set ℂ}
    (A:RingCoordinates X T)(D:RingCoordinates U E)(C:RingCoordinates V K)(Ao:RingCoordinates W B)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(Ro:ReflectedOrdinaryEnd Ao.theta Ao.P Ao.h)
    {H rho f F:ℂ→ℂ}(Esl:EndTransport A.P D.P H A.h D.h)(Es:EndTransport C.P Ao.P rho C.h Ao.h)
    (ν:ℝ→ℝ)(L:ℂ→ℂ)
    (hL:∀u:ℝ,Tendsto L (𝓝[S D.h] (u:ℂ)) (𝓝[S C.h] (ν u:ℂ)))
    (hLow:∀u:ℝ,∀ᶠ z in 𝓝[S D.h] (u:ℂ),C.P (L z)=f (D.P z))
    (hX:IsOpen X)(hT:IsCompact T)
    {γ:ℝ→ℂ}(γc:ContinuousOn γ Ipar)(γm:MapsTo γ Ipar (X\T))
    {x:ℝ}(hOrd:Tendsto (A.theta ∘ γ) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x)))
    (hComm:∀ᶠ t:ℝ in 𝓝[>] 0,rho (f (H (γ t)))=F (γ t)):
    Tendsto (Ao.theta ∘ F ∘ γ) (𝓝[>] (0:ℝ)) (𝓝 (Ro.axisPhase (Es.k (ν (Esl.k x))))):=by
  obtain ⟨ξ,ξc,ξm,ξP,ξL⟩:=actual_fine_gap_lift_from_ordinary_mark A.exteriorPair (hX.sdiff hT.isClosed)
    (fun _ hz=>hz.2) A.chart.af RA x γc γm hOrd
  have hE:Tendsto Esl.T (𝓝[S A.h] (x:ℂ)) (𝓝[S D.h] (Esl.k x:ℂ)):=
    tendsto_nhdsWithin_iff.2 ⟨Esl.low x,eventually_mem_nhdsWithin.mono Esl.m⟩
  have hζ:Tendsto (Esl.T ∘ ξ) (𝓝[>] (0:ℝ)) (𝓝[S D.h] (Esl.k x:ℂ)):=hE.comp ξL
  have hR:Tendsto (L ∘ Esl.T ∘ ξ) (𝓝[>] (0:ℝ)) (𝓝[S C.h] (ν (Esl.k x):ℂ)):=(hL _).comp hζ
  have hRm:∀ᶠ t:ℝ in 𝓝[>] 0,L (Esl.T (ξ t))∈S C.h:=hR.eventually eventually_mem_nhdsWithin
  have hRc:∀ᶠ t:ℝ in 𝓝[>] 0,C.P (L (Esl.T (ξ t)))=f (D.P (Esl.T (ξ t))):=hζ.eventually (hLow _)
  have hzL:Tendsto (Es.T ∘ L ∘ Esl.T ∘ ξ) (𝓝[>] (0:ℝ)) (𝓝[S Ao.h] (Es.k (ν (Esl.k x)):ℂ)):=
    tendsto_nhdsWithin_iff.2 ⟨(Es.low _).comp hR,hRm.mono fun _ hz=>Es.m hz⟩
  have hPhase:=(actual_reflected_general_phase Ro (Es.k (ν (Esl.k x)))).comp hzL
  apply hPhase.congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos,hComm,hRm,hRc] with t ht hc hm he
  change Ao.theta (Ao.P (Es.T (L (Esl.T (ξ t)))))=Ao.theta (F (γ t))
  rw [Es.c _ hm,he,Esl.c _ (ξm ht),ξP _ ht,hc]

theorem actual_H4_physical_marker_return_phase_filled_low {Y Y' K K' X T B W:Set ℂ}
    (A₀:FilledEnd Y K)(A₁:FilledEnd Y' K')
    {F:ℂ→ℂ}{e:ℕ}(G:MarkedReturn A₀ A₁ F e)
    (A:RingCoordinates X T)(D:RingCoordinates A₀.D (A₀.H ''T))
    (C:RingCoordinates A₁.D (A₁.H ''B))(Ao:RingCoordinates W B)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(Ro:ReflectedOrdinaryEnd Ao.theta Ao.P Ao.h)
    (Esl:EndTransport A.P D.P A₀.H A.h D.h)(Es:EndTransport C.P Ao.P A₁.Q C.h Ao.h)
    (ν:ℝ→ℝ)(L:ℂ→ℂ)
    (hL:∀u:ℝ,Tendsto L (𝓝[S D.h] (u:ℂ)) (𝓝[S C.h] (ν u:ℂ)))
    (hLow:∀u:ℝ,∀ᶠ z in 𝓝[S D.h] (u:ℂ),C.P (L z)=G.G (D.P z))
    (hX:IsOpen X)(hT:IsCompact T)(hXV:X⊆A₀.V)
    {γ:ℝ→ℂ}(γc:ContinuousOn γ Ipar)(γm:MapsTo γ Ipar (X\T))
    {x:ℝ}(hOrd:Tendsto (A.theta ∘ γ) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase x))):
    Tendsto (Ao.theta ∘ F ∘ γ) (𝓝[>] (0:ℝ)) (𝓝 (Ro.axisPhase (Es.k (ν (Esl.k x))))):=by
  apply actual_H4_physical_marker_return_phase_low A D C Ao RA Ro Esl Es ν L hL hLow hX hT γc γm hOrd
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  have hIn:γ t∈A₀.V:=hXV (γm ht).1
  have hD:A₀.H (γ t)∈A₀.D:=A₀.HV (mem_image_of_mem _ hIn)
  have he:A₀.Q (A₀.H (γ t))=γ t:=A₀.QH hIn
  rw [G.rel _ hD,he]

end GeneralMultibrot.ActualDLRealAttachment
