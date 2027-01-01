/- Source recovery: projected lagged version, fresh kernel check pending.
 The selected new physical approach, lifted in the genuine
sewn inflated one-hole ring, has its exact local real mark
pinned by the SAME selected actual periodic middle through
the common original fine physical annulus. The whole local
positive lift, not just its limiting circular phase, matches
that selected original canonical proper path. -/
module
public import GeneralMultibrot.ActualDLH4CommonPhysicalRingSquare
public import GeneralMultibrot.ActualDLH4InitialMark
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1700000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_H4_projected_selected_new_access {ι:Type*}{Y U T V B:Set ℂ}{N:ι → Filter ℂ}
    {P:ι → ℂ → ℂ}{h:ι → ℝ}(HS:Sys Y N P h)(a:Arc P h)
    (D:RingCoordinates U T)(RD:ReflectedOrdinaryEnd D.theta D.P D.h)
    (Do:RingCoordinates V B){rho sigma:ℂ → ℂ}
    (Et:EndTransport D.P Do.P rho D.h Do.h)
    (Ep:EndTransport (P a.e) Do.P sigma (h a.e) Do.h)
    (hU:IsOpen U)(hT:IsCompact T)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    {p q:ℂ}(Γ:Path p q)(hp:p∈T)(hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\T)
    {r:ℝ → ℝ}(rc:ContinuousOn r Ipar)(rm:MapsTo r Ipar Ipar)
    (r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))
    (hPhys:∀t∈Ipar,rho (Γ.extend t)=sigma (P a.e ((actualProperPath β).extend (r t)))):
    ∃η:ℝ,∃ξ:ℝ → ℂ,Et.k η=Ep.k (β.path 0).re∧
      ContinuousOn ξ Ipar ∧ MapsTo ξ Ipar (S D.h)∧
      (∀t∈Ipar,D.P (ξ t)=Γ.extend t)∧
      Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝[S D.h] (η:ℂ))∧
      ∀t∈Ipar,Et.T (ξ t)=Ep.T ((actualProperPath β).extend (r t)):=by
  obtain ⟨v,βc,βm,βlo,βhi⟩:=actual_H4_proper_marked_limits HS a β
  let z:ℝ → ℂ:=(actualProperPath β).extend∘r
  let w:ℝ → ℂ:=Ep.T∘z
  have zm:MapsTo z Ipar (S (h a.e)):=βm.comp rm
  have zc:ContinuousOn z Ipar:=βc.comp rc rm
  have zL:Tendsto z (𝓝[>] (0:ℝ)) (𝓝[S (h a.e)] ((β.path 0).re:ℂ)):=βlo.comp r0
  have wm:MapsTo w Ipar (S Do.h):=Ep.m.comp zm
  have wc:ContinuousOn w Ipar:=Ep.d.continuousOn.comp zc zm
  have wL:Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (Ep.k (β.path 0).re:ℂ)):=(Ep.low _).comp zL
  have hW:∀t∈Ipar,rho (Γ.extend t)=Do.P (w t):=by
    intro t ht;change rho (Γ.extend t)=Do.P (Ep.T (z t))
    rw [Ep.c _ (zm ht)];exact hPhys _ ht
  obtain ⟨η,hη,hOrd⟩:=actual_H4_mark_of_open_access hU hT D RD Do.chart.af Et Γ hp hΓ wm wL hW
  have Γm:MapsTo Γ.extend Ipar (U\T):=by
    intro t ht;rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact hΓ _ ht
  obtain ⟨ξ,ξc,ξm,ξP,ξL⟩:=actual_fine_gap_lift_from_ordinary_mark D.exteriorPair
    (hU.sdiff hT.isClosed) (fun _ hz=>hz.2) D.chart.af RD η Γ.continuous_extend.continuousOn Γm hOrd
  have hξL:Tendsto (Et.T∘ξ) (𝓝[>] (0:ℝ)) (𝓝 (Ep.k (β.path 0).re:ℂ)):=hη ▸ (Et.low _).comp ξL
  have hEq:=actual_H4_equal_lifts_same_lower Do.chart.af (Et.d.continuousOn.comp ξc ξm) wc
    (Et.m.comp ξm) wm (fun t ht=>by
      change Do.P (Et.T (ξ t))=Do.P (w t)
      rw [Et.c _ (ξm ht),ξP _ ht,hW _ ht]) hξL wL
  exact ⟨η,ξ,hη,ξc,ξm,ξP,ξL,hEq⟩

end GeneralMultibrot.ActualDLRealAttachment
