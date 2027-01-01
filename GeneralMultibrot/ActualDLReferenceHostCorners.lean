/- Both finite connector endpoints of the actual H4 paired
physical reference are in the originally selected whole old
host collars. The selected canonical class already pins one
interior point in each collar; the actual star intersects each
old host in one simply connected sector, so ALL such endpoints
have the exact same chosen lifted collar, including the far
coordinate (not merely its integer residue). -/
module
public import GeneralMultibrot.ActualDLReferenceExactPrefix
public import GeneralMultibrot.ActualDLReferencePhysicalStarHosts
@[expose] public section
open Set Function Topology Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1400000

theorem actual_H4_reference_host_corners {ι:Type*}{Y Z W₀ W₁:Set ℂ}
    {N:ι → Filter ℂ}{Q:ι → ℂ → ℂ}{k:ι → ℝ}(HT:Sys Y N Q k)(b:Arc Q k)
    (hW₀:IsOpen W₀)(hW₁:IsOpen W₁)(hWY₀:W₀⊆Y)(hWY₁:W₁⊆Y)
    (hC₀:IsPreconnected (Z∩W₀))(hC₁:IsPreconnected (Z∩W₁))
    {P₀ P₁:ℂ→ℂ}{r₀ r₁:ℝ}{M₀ M₁:Filter ℂ}
    (A₀:AF W₀ M₀ P₀ r₀)(A₁:AF W₁ M₁ P₁ r₁)
    (E₀:EndTransport P₀ (Q b.e) id r₀ (k b.e))(E₁:EndTransport P₁ (Q b.f) id r₁ (k b.f))
    {L:ℂ→ℂ}(Lc:ContinuousOn L Z)(Lm:MapsTo L Z (S (k b.e)))(Lp:∀z∈Z,Q b.e (L z)=z)
    {a₀ a₁ u₀ u₁:ℂ}(ha₀:a₀∈Z∩W₀)(ha₁:a₁∈Z∩W₁)(hu₀:u₀∈Z∩W₀)(hu₁:u₁∈Z∩W₁)
    (h₀:L a₀∈E₀.T ''S r₀)(h₁:L a₁∈(b.T' ∘ E₁.T) ''S r₁):
    ∃w∈S r₀,∃z∈S r₁,P₀ w=u₀∧P₁ z=u₁∧E₀.T w=L u₀∧E₁.T z=b.T (L u₁):=by
  obtain ⟨u,hu,he⟩:=h₀
  obtain ⟨w,hw,hwe,hwP⟩:=actual_H4_selected_star_host_lift HT hW₀ hWY₀ hC₀ A₀ E₀ Lc Lm Lp hu ha₀ he.symm u₀ hu₀
  let L':ℂ→ℂ:=b.T ∘ L
  have L'c:ContinuousOn L' Z:=b.L.d.continuousOn.comp Lc Lm
  have L'm:MapsTo L' Z (S (k b.f)):=b.L.m.comp Lm
  have L'p:∀z∈Z,Q b.f (L' z)=z:=fun z hz=>by change Q b.f (b.T (L z))=z;rw [b.L.c _ (Lm hz),Lp _ hz]
  obtain ⟨v,hv,hvE⟩:=h₁
  have hAnchor:L' a₁=E₁.T v:=by
    dsimp [L']
    rw [←hvE]
    exact b.L.r _ (E₁.m hv)
  obtain ⟨z,hz,hze,hzP⟩:=actual_H4_selected_star_host_lift HT hW₁ hWY₁ hC₁ A₁ E₁ L'c L'm L'p hv ha₁ hAnchor u₁ hu₁
  exact ⟨w,hw,z,hz,hwP,hzP,hwe,hze⟩

end GeneralMultibrot.ActualDLRealAttachment
