/-
The standard Step2 path endpoints lie in distinct true attached
ray sectors of the same physical thin obstacle. The actual completed
strip lift therefore has distinct REAL attachment marks. The standard
side is selected from the finite actual mark list, not assumed.
-/
module
public import GeneralMultibrot.ActualDLStandardSideExtraction
public import GeneralMultibrot.ActualDLMixedStripEndpointLift
public import GeneralMultibrot.ActualDLAttachmentSectorMarks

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

theorem actual_standard_side_from_physical_sectors
    {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d){U K T:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(hT:IsCompact T)(hTU:T⊆U)(hKT:K⊆T)
    (hTG:T⊆filledJuliaSet d c)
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
    (L R:RaySector hd c)(hL:L.x∈K)(hR:R.x∈K)(hne:L.x≠R.x)
    (hDL:Disjoint K L.reg)(hDR:Disjoint K R.reg)
    (hCL:closure L.reg∩K={L.x})(hCR:closure R.reg∩K={R.x})
    {p q:ℂ}(Γ:Path p q)(hp:p∈T)(hq:q∈T)(hpL:p∈L.reg)(hqR:q∈R.reg)
    (Γd:DifferentiableOn ℝ Γ.extend Ipar)(Γi:InjOn Γ.extend Ipar)
    (hΓ:∀t∈Ioo (0:I) 1,Γ t∈U\K):
    Nonempty (StandardSideWitness A B RA J (m:=m) r (smoothCurve Γ.extend Γd.continuousOn)):=by
  have hpK:p∉K:=fun h=>disjoint_left.1 hDL h hpL
  have hqK:q∉K:=fun h=>disjoint_left.1 hDR h hqR
  obtain ⟨g,gc,gd,gm,ge,_,hpU,_,hqU⟩:=
    actual_mixed_completed_strip_lift hU hK A RA Γ (hTU hp) (hTU hq) Γd hΓ
  obtain ⟨h0,h0p⟩:=hpU hpK
  obtain ⟨h1,h1q⟩:=hqU hqK
  obtain ⟨X,hX⟩:=hRegions p ⟨hp,hpK⟩
  obtain ⟨Y,hY⟩:=hRegions q ⟨hq,hqK⟩
  have hYK:U\K⊆Kᶜ:=fun z hz=>hz.2
  obtain ⟨D,hD,_,hDreg⟩:=actual_lifted_attachment_exists A.exteriorPair hK
    (hU.sdiff hK.isClosed) hYK A.chart.af RA A.fibers X h0
      (h0p.symm ▸ ⟨hX,hp,hpK⟩)
  obtain ⟨D',hD',_,hDreg'⟩:=actual_lifted_attachment_exists A.exteriorPair hK
    (hU.sdiff hK.isClosed) hYK A.chart.af RA A.fibers Y h1
      (h1q.symm ▸ ⟨hY,hq,hqK⟩)
  have hDiff:=actual_distinct_attachment_sector_mark hc hTG hK (hKT.trans hTG)
    A.exteriorPair RA D D' L R hL hR hne hDL hCL hDR hCR
    ⟨hp,hpK⟩ hpL (hD.symm ▸ hX) ⟨hq,hqK⟩ hqR (hD'.symm ▸ hY)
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
    (by simpa using hp) (by simpa using hq) ⟨h0,h0p.symm ▸ ⟨hp,hpK⟩⟩
    ⟨h1,h1q.symm ▸ ⟨hq,hqK⟩⟩ D D' hDreg hDreg' hReal

end GeneralMultibrot.ActualDLRealAttachment
