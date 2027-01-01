/-
Exact H4 completed earlier contact for a literal lagged good leaf.
The first essential middle in the genuine source canonical end
forces its actual inflated compact contact. The complete
second-sewn earlier prefix ends at the cap image of that same
physical point; it supplies its exact old ordinary mark. A small
actual physical middle access is built in the earlier cap, then
the true common-ring square and aligned selected middle pin its
new ordinary mark and full compact contact witness.
Source recovery, kernel revalidation pending.
-/
module
public import GeneralMultibrot.ActualDLH4LaggedSelectedContactNative
public import GeneralMultibrot.ActualDLH4LiteralFullContactFamily
public import GeneralMultibrot.ActualDLH4DoubleSewnPrefixMark
public import GeneralMultibrot.ActualDLH4ProjectedSpiralPrefix
public import GeneralMultibrot.ActualDLH4ProjectedPrefixCommonPin
public import GeneralMultibrot.ActualDLH4ProjectedSelectedCompleteContact
public import GeneralMultibrot.ActualDLH4LiteralGapStart
public import GeneralMultibrot.ActualDLH4EmbeddedTerminalAccess
public import GeneralMultibrot.ActualDLLaggedPhysicalRecord
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S bx_pt)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.CanonicalJointOpenLift GeneralMultibrot.ActualDLMaximalInitialLift
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLDoubleSewnEmbedding
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLLaggedPhysicalRecord GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLExactMiddleCore
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
set_option autoImplicit false
set_option maxHeartbeats 4300000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_H4_completed_contact_uses_raw_labels
    {p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}(hB:B⊆K i∩L)
    {Y' K' B₀:Set ℂ}
    (R:FilledEnd (V\⋃j,K j) (K i))(T:FilledEnd Y' K')(I₀:NestedInclusion R T)
    (C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B))
    (A₀:FilledEnd (V\L) B)(E:DoubleEmbedding i R C A₀)
    {ι κ:Type*}{YS YT:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys YS N P h)(HT:Sys YT N' Q k)(a:Arc P h)(b:Arc Q k){f:ℂ→ℂ}
    (C₁:MarkedCoverIso (P a.e) (Q b.e) f (h a.e) (k b.e))
    (M:MarkedFlower HT b){q:ℂ→ℂ}
    (A:PrefixSeed (r:=M.R.W-2) (q:=q) (B₀:=B₀) R T I₀ C)
    (qi:InjOn q (Bx (M.R.W-2)))(hBase:∀w∈Bx (M.R.W-2),q w=Q b.e (M.R.Φ (w+1)))
    {JIdx:Type*}(G:JIdx→SelectedLaggedPrefix R T I₀ C A)(J:∀j,LiteralSecondPrefix (G j))
    (j:JIdx)(hPB:(G j).p∈B)(hFull:Full G J j)
    (Mid:LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G j).v) C₁ M (G j).s)
    {Bbase Ephys Vp Vp':Set ℂ}(hBaseB:Bbase⊆B)(hBaseK':Bbase⊆K')
    (hY'Dis:Disjoint Y' K')(hYT:YT⊆T.D\T.H ''Bbase)
    (hEB:Ephys⊆B)(hBaseE:Bbase⊆Ephys)(hBc:IsCompact Bbase)(hEc:IsCompact Ephys)
    (hStart:(G j).p∈Bbase)
    (hYS:YS⊆R.D\R.H ''Ephys)(hN:N a.e=𝓝ˢ (R.H ''Ephys))
    (Aold:RingCoordinates A₀.D (A₀.H ''Bbase))(Rold:ReflectedOrdinaryEnd Aold.theta Aold.P Aold.h)
    (Anew:RingCoordinates A₀.D (A₀.H ''Ephys))(Rnew:ReflectedOrdinaryEnd Anew.theta Anew.P Anew.h)
    (Ao:RingCoordinates Vp Bbase)(Do:RingCoordinates Vp' Ephys)
    (Es:EndTransport Aold.P Ao.P A₀.Q Aold.h Ao.h)
    (Eg:EndTransport (Q b.e) Ao.P T.Q (k b.e) Ao.h)
    (Et:EndTransport Anew.P Do.P A₀.Q Anew.h Do.h)
    (Ep:EndTransport (P a.e) Do.P R.Q (h a.e) Do.h)
    {Jn Jg ℒ:ℂ→ℂ}(Jnd:DifferentiableOn ℂ Jn (S Anew.h))(Jnm:MapsTo Jn (S Anew.h) (S Aold.h))
    (Jne:∀z∈S Anew.h,Aold.P (Jn z)=Anew.P z)(Jnp:∀z∈S Anew.h,Jn (z+1)=Jn z+1)
    (hSq₀:∀z∈S (h a.e),Eg.T (Jg z)=ℒ (Ep.T z))
    (hSq₁:∀z∈S Anew.h,Es.T (Jn z)=ℒ (Et.T z))
    (hMidPin:∀r∈Ipar,Eg.T (Jg ((actualProperPath Mid.β).extend r))=
      Eg.T (M.R.Φ (linePt (G j).x ((G j).s+r*(Mid.t-(G j).s))+1)))
    {uRaw xRaw ηRaw:ℝ}(hRaw:M.lower uRaw=(G j).x+1)
    (hRawX:Es.k xRaw=Eg.k uRaw)(hRawη:Et.k ηRaw=Ep.k (Mid.β.path 0).re)
    (hRegions:∀z∈(A₀.H ''Ephys)\(A₀.H ''Bbase),
      ∃D:PhysicalAttachment (A₀.H ''Ephys) (A₀.H ''Bbase) (A₀.D\A₀.H ''Bbase),z∈D.B):
    ∃Z:SpiralCompletedPrefix (T:=A₀.H ''Ephys) Aold Rold
      (smoothCurve (E.G∘(J j).L.g) (E.Gd.continuousOn.comp (J j).L.gd.continuousOn (J j).L.gm)),
      ∃y∈Ephys,y∉Bbase∧(G j).v (G j).s=R.H y∧Aold.P (Z.g 1)=A₀.H y∧Z.g 1∈S Aold.h∧Z.x=xRaw∧
      ∃g₁ ξ₁:ℝ→ℂ,ContinuousOn g₁ (Icc 0 1)∧g₁ 0=Z.g 1∧g₁ 0∈S Aold.h∧
        (∀t∈Ipar,ξ₁ t∈S Anew.h∧g₁ t=Jn (ξ₁ t))∧
        ContactWitness Aold.h Anew.h Jn Z.y (g₁ 0)∧Tendsto ξ₁ (𝓝[>] (0:ℝ)) (𝓝 (ηRaw:ℂ)):=by
  obtain ⟨Z,y,hy,hyoff,hV,hY,hZ,u,η,g₁,ξ₁,hu,hx,hη,gc,hg₀,hZ₀,hPair,hC,hLim⟩:=
    actual_lagged_selected_complete_contact_native hB R T I₀ C A₀ E HS HT a b C₁ M A qi hBase G J
      j hPB hFull Mid hBaseB hBaseK' hY'Dis hYT hEB hBaseE hBc hEc hStart hYS hN
      Aold Rold Anew Rnew Ao Do Es Eg Et Ep Jnd Jnm Jne Jnp hSq₀ hSq₁ hMidPin hRegions
  have hU:u=uRaw:=M.lowerMono.injective (hu.trans hRaw.symm)
  have hX:Z.x=xRaw:=Es.km.injective (hx.trans (by rw [hU,hRawX]))
  have hη':η=ηRaw:=Et.km.injective (hη.trans hRawη.symm)
  exact ⟨Z,y,hy,hyoff,hV,hY,hZ,hX,g₁,ξ₁,gc,hg₀,hZ₀,hPair,hC,hη' ▸ hLim⟩

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
