/-
Sewn-cap version: actual endpoints of a genuine compact obstacle
have different ORDINARY directions, verified by the physical
attachment transport through the actual cap. No assumption that
the cap image is a subset of the original dynamical filled Julia.
The standard Step2 path endpoints lie in distinct true attached
ray sectors of the same physical thin obstacle. The actual completed
strip lift therefore has distinct REAL attachment marks. The standard
side is selected from the finite actual mark list, not assumed.
-/
module
public import GeneralMultibrot.ActualDLStandardSideExtraction
public import GeneralMultibrot.ActualDLMixedStripEndpointLift
public import GeneralMultibrot.ActualDLAffinePrefixSlice

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.ActualDLAttachmentSectorMarks
open GeneralMultibrot.ActualDLMaximalPruning
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_standard_side_from_marked_attachments
    {U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀r∈Ioo 0 A.h,∃ δ > 0, ∀ z ∈ S B.h,B.h - δ < z.im → r < (J z).im)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {C:Set ℂ}{m:ℕ}(r:ℕ→ℝ)(hlt:∀i<m,r i<r (i+1))(hper:r m=r 0+1)
    (hCover:∀x:ℝ,RA.axisPhase x∈C↔∃i:Fin m,∃n:ℤ,x=r i+n)
    (hC:∀q∈closure (A.theta '' (T\K)),‖q‖=1→q∈C)
    {p q:ℂ}(Γ:Path p q)(hp:p∈T\K)(hq:q∈T\K)
    (hDistinct:∀D E:LiftedAttachment T K (U\K) A.theta A.P A.h RA,
      (p∈D.sector.B) → (q∈E.sector.B) → RA.axisPhase D.mark≠RA.axisPhase E.mark)
    (Γd:DifferentiableOn ℝ Γ.extend Ipar)(Γi:InjOn Γ.extend Ipar)
    (hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K):
    Nonempty (StandardSideWitness A B RA J (m:=m) r (smoothCurve Γ.extend Γd.continuousOn)):=by
  have hpK:p∉K:=hp.2
  have hqK:q∉K:=hq.2
  obtain ⟨g,gc,gd,gm,ge,_,hpU,_,hqU⟩:=
    actual_mixed_completed_strip_lift hU hK A RA Γ (hTU hp.1) (hTU hq.1) Γd hΓ
  obtain ⟨h0,h0p⟩:=hpU hpK
  obtain ⟨h1,h1q⟩:=hqU hqK
  obtain ⟨X,hX⟩:=hRegions p hp
  obtain ⟨Y,hY⟩:=hRegions q hq
  have hYK:U\K⊆Kᶜ:=fun z hz=>hz.2
  obtain ⟨D,hD,_,hDreg⟩:=actual_lifted_attachment_exists A.exteriorPair hK
    (hU.sdiff hK.isClosed) hYK A.chart.af RA A.fibers X h0
      (h0p.symm ▸ ⟨hX,hp⟩)
  obtain ⟨D',hD',_,hDreg'⟩:=actual_lifted_attachment_exists A.exteriorPair hK
    (hU.sdiff hK.isClosed) hYK A.chart.af RA A.fibers Y h1
      (h1q.symm ▸ ⟨hY,hq⟩)
  have hDiff:=hDistinct D D' (hD.symm ▸ hX) (hD'.symm ▸ hY)
  have hReal:D.mark≠D'.mark:=fun he=>hDiff (congrArg RA.axisPhase he)
  have gi:InjOn (A.P∘g) Ipar:=by
    intro s hs t ht he
    apply Γi hs ht
    rw [←ge s hs,←ge t ht]
    exact he
  have hCur:smoothCurve Γ.extend Γd.continuousOn=
      smoothCurve (A.P∘g) (A.chart.af.diff.continuousOn.comp gd.continuousOn gm):=
    smoothCurve_eqOn (fun t ht=> (ge t ht).symm)
  rw [hCur]
  exact actual_standard_side_extraction hU hK hT hTU hKT A B RA RB Jd Jm Ji Je JImage hTop
    hRegions r hlt hper hCover hC gc gd gm gi Γ.continuous_extend (fun t ht=>(ge t ht).symm)
    (by simpa using hp.1) (by simpa using hq.1) ⟨h0,h0p.symm ▸ hp⟩
    ⟨h1,h1q.symm ▸ hq⟩ D D' hDreg hDreg' hReal

/-- Genuine standard-side extraction directly from arbitrary two
actual prefix hit times lying in distinct physical attachment
sectors. The source prefix's original measure is retained. -/
theorem actual_standard_side_from_marked_prefix_hits
    {U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
    (A:RingCoordinates U K)(B:RingCoordinates U T)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    {J:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Ji:InjOn J (S B.h))(Je:∀z∈S B.h,A.P (J z)=B.P z)
    (JImage:J '' S B.h=S A.h∩(A.P ⁻¹'T)ᶜ)
    (hTop:∀r∈Ioo 0 A.h,∃ δ > 0,∀z∈S B.h,B.h - δ < z.im → r < (J z).im)
    (hRegions:∀z∈T\K,∃D:PhysicalAttachment T K (U\K),z∈D.B)
    {C:Set ℂ}{m:ℕ}(r:ℕ→ℝ)(hlt:∀i<m,r i<r (i+1))(hper:r m=r 0+1)
    (hCover:∀x:ℝ,RA.axisPhase x∈C↔∃i:Fin m,∃n:ℤ,x=r i+n)
    (hC:∀q∈closure (A.theta '' (T\K)),‖q‖=1→q∈C)
    {g:ℝ→ℂ}(gc:Continuous g)(gd:DifferentiableOn ℝ g Ipar)
    (gm:MapsTo g Ipar U)(gi:InjOn g Ipar){u v:ℝ}(hu:u∈Icc 0 1)(hv:v∈Icc 0 1)(huv:u≠v)
    (hp:g u∈T\K)(hq:g v∈T\K)
    (hDistinct:∀D E:LiftedAttachment T K (U\K) A.theta A.P A.h RA,
      (g u∈D.sector.B) → (g v∈E.sector.B) → RA.axisPhase D.mark≠RA.axisPhase E.mark)
    (hAvoid:∀t∈Ioo (min u v) (max u v),g t∉K):
    Nonempty (StandardSideWitness A B RA J (m:=m) r (smoothCurve g gd.continuousOn)):=by
  obtain ⟨β,βd,βi,hSub,hl,hEq⟩:=actual_affine_prefix_path gc gd gi hu hv huv
  have hβ:∀t∈Ioo (0:I) 1,β t∈U\K:=by
    intro t ht
    have ht':(t:ℝ)∈Ipar:=ht
    have he:β t=g (u+(t:ℝ)*(v-u)):=by
      rw [←hEq _ ht',Path.extend_apply _ t.2]
    rw [he]
    have hlt:=hl _ ht'
    exact ⟨gm ⟨(le_min hu.1 hv.1).trans_lt hlt.1,hlt.2.trans_le (max_le hu.2 hv.2)⟩,hAvoid _ hlt⟩
  obtain ⟨W⟩:=actual_standard_side_from_marked_attachments hU hK hT hTU hKT A B RA RB
    Jd Jm Ji Je JImage hTop hRegions r hlt hper hCover hC
    β hp hq hDistinct βd βi hβ
  exact ⟨⟨W.g,W.gd,W.gm,W.gSimple,actual_subcurve_chain hSub W.gSub,
    W.i,W.n,W.b,W.mono,W.back,W.free,W.arc⟩⟩

end GeneralMultibrot.ActualDLRealAttachment
