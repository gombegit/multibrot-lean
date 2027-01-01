/-
Actual projected completed prefix carries the exact real foot
in the ordinary earlier sewn one-hole ring. Its complete
physical endpoints are first recovered from the double-sewn
projection and the exact cap identity. Absence of the old mark
in its interior follows from the genuine target compact
preimage, not merely from projection injectivity.
Source recovery, kernel revalidation pending.
-/
module
public import GeneralMultibrot.ActualDLH4ProjectedCommonRing
public import GeneralMultibrot.ActualDLDoubleSewnCompleteEndpoints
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
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLExactMiddleCore
namespace GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
set_option autoImplicit false
set_option maxHeartbeats 3300000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_projected_complete_prefix_calibration
    {p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}(hB:B⊆K i∩L)
    {Y' K' B₀:Set ℂ}
    (R:FilledEnd (V\⋃j,K j) (K i))(T:FilledEnd Y' K')(I₀:NestedInclusion R T)
    (C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B))
    (A₀:FilledEnd (V\L) B)(E:DoubleEmbedding i R C A₀)
    {κ:Type*}{YT:Set ℂ}{N:κ→Filter ℂ}{Q:κ→ℂ→ℂ}{k:κ→ℝ}
    {HT:Sys YT N Q k}{b:Arc Q k}(M:MarkedFlower HT b)
    {q:ℂ→ℂ}(A:PrefixSeed (r:=M.R.W-2) (q:=q) (B₀:=B₀) R T I₀ C)
    (qi:InjOn q (Bx (M.R.W-2)))(hBase:∀w∈Bx (M.R.W-2),q w=Q b.e (M.R.Φ (w+1)))
    {ι:Type*}(P:ι→SelectedLaggedPrefix R T I₀ C A)(F:∀j,LiteralSecondPrefix (P j))
    (j:ι)(hPB:(P j).p∈B)(hFull:Full P F j)
    {Bbase Ephys Vp:Set ℂ}(hBaseB:Bbase⊆B)(hBaseK':Bbase⊆K')
    (hY'Dis:Disjoint Y' K')(hYT:YT⊆T.D\T.H ''Bbase)
    (hEB:Ephys⊆B)(hBaseE:Bbase⊆Ephys)(hBc:IsCompact Bbase)
    (hStart:(P j).p∈Bbase){y:ℂ}(hy:y∈Ephys)(hY:(P j).v (P j).s=R.H y)
    (Aold:RingCoordinates A₀.D (A₀.H ''Bbase))(RA:ReflectedOrdinaryEnd Aold.theta Aold.P Aold.h)
    (Ao:RingCoordinates Vp Bbase)
    (Es:EndTransport Aold.P Ao.P A₀.Q Aold.h Ao.h)
    (Eg:EndTransport (Q b.e) Ao.P T.Q (k b.e) Ao.h)
    (hRegions:∀z∈(A₀.H ''Ephys)\(A₀.H ''Bbase),
      ∃D:PhysicalAttachment (A₀.H ''Ephys) (A₀.H ''Bbase) (A₀.D\A₀.H ''Bbase),z∈D.B):
    ∃W:PhysicalPrefix A₀.D
      (smoothCurve (E.G∘(F j).L.g) (E.Gd.continuousOn.comp (F j).L.gd.continuousOn (F j).L.gm)),
      W.g 0=A₀.H ((P j).p)∧W.g 1=A₀.H y∧
      ∃u v:ℝ,M.lower u=(P j).x+1∧Es.k v=Eg.k u∧
        ∃g:ℝ→ℂ,Continuous g∧DifferentiableOn ℝ g Ipar∧MapsTo g Ipar (S Aold.h)∧
          (∀t∈Ipar,Aold.P (g t)=W.g t)∧g 0=(v:ℂ)∧
          ∃w:ℝ,MixedContactLabel (T:=A₀.H ''Ephys) Aold RA w (g 1):=by
  obtain ⟨W,hW0,hW1,hWg,hWproj⟩:=actual_second_completed_original_prefix P F A₀ E qi j hPB hFull
  have hEnd:W.g 1=A₀.H y:=hW1.trans
    (actual_second_prefix_terminal_cap P F A₀ E hB j hFull (hEB hy) hY)
  let Γ:Path (W.g 0) (W.g 1):=⟨⟨fun t=>W.g t,W.continuous.comp continuous_subtype_val⟩,rfl,rfl⟩
  have hΓ:EqOn Γ.extend W.g Ipar:=by
    intro t ht
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
    rfl
  have hp:W.g 0∈A₀.H ''Bbase:=hW0.symm ▸ mem_image_of_mem _ hStart
  have hq:W.g 1∈A₀.H ''Ephys:=hEnd.symm ▸ mem_image_of_mem _ hy
  have hED:A₀.H ''Ephys⊆A₀.D:=(image_mono (hEB.trans A₀.KV)).trans A₀.HV
  have hEq(t:ℝ)(ht:t∈Ipar):
      A₀.Q (W.g t)=T.Q (targetLeaf q (P j).x ((P j).s*t)):=by
    rw [hWg t ht,E.proj _ ((F j).L.gm ht),
      ←I₀.rel _ (A.maps ((F j).L.gm ht))]
    have hh:=(F j).L.physical t ht
    rw [hFull.1] at hh
    exact congrArg T.Q hh
  have hqY(t:ℝ)(ht:t∈Ipar):targetLeaf q (P j).x ((P j).s*t)∈YT:=by
    have hz:linePt (P j).x ((P j).s*t)∈Bx (M.R.W-2):=GeneralMultibrot.CanonicalQuadCore.bx_pt (P j).hx
      ⟨mul_pos (P j).hs.1 ht.1,(mul_lt_mul_of_pos_left ht.2 (P j).hs.1).trans_le (by simpa using (P j).hs.2.le)⟩
    change q (linePt (P j).x ((P j).s*t))∈YT
    rw [hBase _ hz]
    exact (HT.af _).maps
      (M.R.q.m (centralDomain_sub _ (central_shift_maps _ hz)))
  have hOut(t:ℝ)(ht:t∈Ipar):W.g t∉A₀.H ''Bbase:=by
    rintro ⟨z,hz,hzw⟩
    have hphys:A₀.Q (W.g t)∈Bbase:=by
      rw [←hzw,show A₀.Q (A₀.H z)=z from A₀.QH (A₀.KV (hBaseB hz))]
      exact hz
    rw [hEq t ht] at hphys
    have hqD:=hYT (hqY t ht)
    exact hqD.2 (actual_H4_filled_subcompact_preimage T hY'Dis hBaseK' ▸
      (show targetLeaf q (P j).x ((P j).s*t)∈T.D∩T.Q ⁻¹'Bbase from ⟨hqD.1,hphys⟩))
  have hPath:∀t∈Ioo (0:I) 1,Γ t∈A₀.D\A₀.H ''Bbase:=by
    intro t ht
    exact ⟨W.maps ht,hOut t ht⟩
  have hPhys:∀t∈Ipar,A₀.Q (Γ.extend t)=T.Q (Q b.e (M.R.Φ (linePt (P j).x ((P j).s*t)+1))):=by
    intro t ht
    rw [hΓ ht,hEq t ht]
    change T.Q (q (linePt (P j).x ((P j).s*t)))=_
    rw [hBase (linePt (P j).x ((P j).s*t)) (GeneralMultibrot.CanonicalQuadCore.bx_pt (P j).hx ⟨mul_pos (P j).hs.1 ht.1,
      (mul_lt_mul_of_pos_left ht.2 (P j).hs.1).trans_le (by simpa using (P j).hs.2.le)⟩)]
  obtain ⟨u,v,hu,hv,g,gc,gd,gm,hg,g0,w,hw⟩:=
    actual_H4_prefix_from_projected_common_ring M A₀.Dopen (hBc.image A₀.H.continuous)
      hED (image_mono hBaseE) Aold RA Ao Es Eg hRegions (P j).hx (P j).hs
      Γ hp hq (W.diff.congr hΓ) hPath hPhys
  exact ⟨W,hW0,hEnd,u,v,hu,hv,g,gc,gd,gm,fun t ht=>(hg t ht).trans (hΓ ht),g0,w,hw⟩

end GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
