/- Actual H4 zero exclusion at the LONG depth. The selected
raw proper lower access alone supplies its genuine physical
ordinary mark and terminal window; an already positive old
prefix is NOT assumed. The deepest window is disjoint from
the entire original bush, by the actual first contact and
the true disjointness of R0 from every deeper window.
SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualDLOriginalLongMarkerWindow
public import GeneralMultibrot.ActualDLH4NativeLongWindow
public import GeneralMultibrot.ActualALTopologicalEndTransport
public import GeneralMultibrot.ActualDLPhysicalRegistryCohort
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualDLPhysicalExactWindowBand
open GeneralMultibrot.ActualDLPhysicalWindowTerminal GeneralMultibrot.ActualALTopologicalEndTransport
open GeneralMultibrot.ExteriorWinding GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualALMeasuredSelection GeneralMultibrot.ActualDLContextFatBundle
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualDynamicalSectorSeparation (completedRay)
open GeneralMultibrot.ActualGRLocalReturnShrink (MarkedReturnData)
namespace GeneralMultibrot.ActualDLRealAttachment
set_option autoImplicit false
set_option maxHeartbeats 2700000

/-- A raw completed physical access with the true lower proper
strip representative has the ordinary lower limit through the
genuine end transport. No earlier prefix or physical boundary
extension is assumed. The access may begin at original time 0. -/
theorem actual_H4_raw_proper_lower_window
    {U E W:Set ℂ}(A:RingCoordinates U E)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    {h:ℝ}{P F:ℂ→ℂ}(C:EndTransport P A.P F h A.h)
    {J K:Set ℝ}{H:ℝ}(β:ProperIdealPath h 0 H J K)(γ:C(I,ℂ))
    (hTrace:∀r∈Ioo (0:I) 1,γ r=F (P (β.path r)))
    (hBand:∀w:ℝ→ℂ,Tendsto w (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase (C.k (β.path 0).re)))→
      (∀ᶠ t in 𝓝[>] (0:ℝ),w t∈exterior)→∀ᶠ t in 𝓝[>] (0:ℝ),A.phi (w t)∈W):
    γ 0∈closure W:=by
  let pr:ℝ→I:=Set.projIcc 0 1 zero_le_one
  let z:ℝ→ℂ:=β.path∘pr
  let v:ℝ→ℂ:=γ∘pr
  let x:ℝ:=(β.path 0).re
  have hpr:pr 0=(0:I):=projIcc_of_mem _ (by norm_num)
  have hzc:Continuous z:=β.path.continuous.comp continuous_projIcc
  have hvc:Continuous v:=γ.continuous.comp continuous_projIcc
  have hz0:z 0=(x:ℂ):=by
    change β.path (pr 0)=(x:ℂ)
    rw[hpr]
    apply Complex.ext <;> simp[x,β.start.2]
  have hInt:∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),pr t∈Ioo (0:I) 1:=by
    filter_upwards[Ioo_mem_nhdsGT one_pos] with t ht
    rw [show pr t=(⟨t,ht.1.le,ht.2.le⟩:I) from projIcc_of_mem _ ⟨ht.1.le,ht.2.le⟩]
    exact ht
  have hzi:∀ᶠ t in 𝓝[>] (0:ℝ),z t∈S h:=hInt.mono fun t ht=>β.interior _ ht
  have hz:Tendsto z (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,hzi⟩
    rw [←hz0]
    exact hzc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hC:Tendsto (C.T∘z) (𝓝[>] (0:ℝ)) (𝓝[S A.h] (C.k x:ℂ)):=
    tendsto_nhdsWithin_iff.2 ⟨(C.low x).comp hz,hzi.mono (fun _ ht=>C.m ht)⟩
  have hMark:Tendsto (A.theta∘v) (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase (C.k x))):=by
    have hlim: Tendsto (fun t:ℝ=>exp (RA.l (C.T (z t)))) (𝓝[>] (0:ℝ))
        (𝓝 (RA.axisPhase (C.k x))):=
      (continuous_exp.tendsto _).comp ((actual_reflected_ordinary_log_limit RA (C.k x)).comp hC)
    apply hlim.congr'
    filter_upwards [hInt] with t ht
    have hz':z t∈S h:=β.interior _ ht
    change exp (RA.l (C.T (z t)))=A.theta (γ (pr t))
    rw [RA.le _ (C.m hz'),C.c _ hz',hTrace _ ht];rfl
  have hExt:∀ᶠ t in 𝓝[>] (0:ℝ),v t∈Eᶜ:=by
    filter_upwards [hInt] with t ht
    have hz':z t∈S h:=β.interior _ ht
    change γ (pr t)∈Eᶜ
    rw [hTrace _ ht]
    change F (P (z t))∈Eᶜ
    rw [←C.c _ hz']
    exact (A.chart.af.maps (C.m hz')).2
  have hLim:Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (γ 0)):=by
    simpa [v,hpr] using (hvc.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  exact actual_window_band_terminal A RA hLim hExt hMark hBand

/-- True original bush has no point in a deep closed fat window.
First contact with the first closed window is one marked vertex
in R0; the actual deeper windows (depth≥2) miss R0 entirely.
This works for the WHOLE bush, not just one little fill. -/
theorem actual_DL_original_deep_window_disjoint_base
    {d p q:ℕ}{hd:2≤d}{c:ℂ}
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)(t:ℕ)(ht:2≤t):
    Disjoint (actualFlower N.L k) (closure ((F.fat k).W t).S.reg):=by
  let C:=F.C k
  let Fat:=F.fat k
  let M:=⋃j:Fin q,(criticalIter d F.a)^[j.val] ''littleFill F.L.L
  have hCi:C.i=k:=(F.ctx k).2.2.2
  have hImg:C.H ''actualFlower N.L k=M:=by rw[show actualFlower N.L k=actualFlower N.L C.i by rw[hCi]];exact Fat.bushImage
  have hMG:M⊆filledJuliaSet d F.a:=by
    apply iUnion_subset
    intro j w hw
    exact littleCycle_subset_filled (show 0<q from C.hq) F.L.L (mem_littleCycle.2 ⟨j.val,j.isLt,hw⟩)
  have hBK:actualFlower N.L k⊆C.K:=by
    intro z hz
    have hy:C.H z∈M:=hImg ▸ mem_image_of_mem _ hz
    obtain ⟨w,hw,he⟩:=C.Himg.symm ▸ hMG hy
    exact C.H.injective he ▸ hw
  have hMono:Antitone (fun n=>closure (Fat.V n).reg∩filledJuliaSet d F.a):=
    antitone_nat_of_succ_le Fat.Vnest
  refine disjoint_left.2 ?_
  intro z hz hzW
  have hzM:C.H z∈M:=hImg ▸ mem_image_of_mem _ hz
  have hzV:C.H z∈filledJuliaSet d F.a∩closure (Fat.V t).reg:=
    Fat.Wclosed t ▸ mem_image_of_mem _ ⟨hBK hz,hzW⟩
  have hV1:=hMono (show 1≤t by omega) (show C.H z∈closure (Fat.V t).reg∩filledJuliaSet d F.a from ⟨hzV.2,hzV.1⟩)
  have hFirst:C.H z=(Fat.V 1).x:=mem_singleton_iff.1 (Fat.firstContact ▸ ⟨hV1.1,hzM⟩)
  have hR0:C.H z∈Fat.R 0:=by rw [hFirst,Fat.Rzero];exact Fat.firstLittle
  exact disjoint_left.1 (Fat.Rbehind 0 t ht) hR0 ⟨hzV.2,hzV.1⟩

/-- Actual long chosen marker palette + real return band on
the raw selected lower access. The raw terminal is outside
the entire original bush. Consequently, if that terminal
were the actual original starting point (split=0), the
physical zero case would contradict this theorem. -/
theorem actual_H4_original_raw_long_no_base_contact
    {d p q s:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    {O:MarkedReturnData d p c}{N:MarkedReturnData d (p*q) c}
    (F:OriginalFatStagePacket (hd:=hd) O N)(k:Fin p)
    {Ephys U V:Set ℂ}(hD:36<d^s)(Win:OriginalLongWindow (s:=s) F k Ephys hD)
    (hEc:IsCompact Ephys)(hEG:Ephys⊆filledJuliaSet d c)
    (hBc:IsCompact (actualFlower N.L k))(hBG:actualFlower N.L k⊆filledJuliaSet d c)
    (hU:IsOpen U)(hEU:Ephys⊆U)
    (A:RingCoordinates U Ephys)(B:RingCoordinates V (actualFlower N.L k))
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (R:ActualWaveReturnCover A B ((criticalIter d c)^[p*s]) (d^s))
    {a₀:ℝ}(hZero:Tendsto (A.theta∘completedRay hd c (Win.P ⟨0,by omega⟩).A (Win.P ⟨0,by omega⟩).x)
      (𝓝[>] (0:ℝ)) (𝓝 (RA.axisPhase a₀)))
    {h H:ℝ}{P ρ:ℂ→ℂ}(C:EndTransport P A.P ρ h A.h)
    {J K:Set ℝ}(β:ProperIdealPath h 0 H J K)(γ:C(I,ℂ))
    (hTrace:∀r∈Ioo (0:I) 1,γ r=ρ (P (β.path r)))(hE:γ 0∈Ephys)
    (hBand:|R.ν (C.k (β.path 0).re)-R.ν a₀|≤(18:ℝ)):
    γ 0∉actualFlower N.L k:=by
  obtain ⟨a,ha,_,hW⟩:=actual_exact_physical_integer_window_band (M:=18) hc (by omega) (by omega)
    hEc hEG hBc hBG hU hEU A B RA RB R Win.Base Win.baseMember Win.P Win.W
    Win.pinj Win.marks Win.pW Win.Wmem Win.material Win.ordered Win.oneTurn Win.right Win.left Win.power
  have hp:RA.axisPhase a=RA.axisPhase a₀:=tendsto_nhds_unique ha hZero
  have hW':=actual_window_band_shift_anchor A B RA R hp hW
  have hWin:γ 0∈closure Win.W.reg:=actual_H4_raw_proper_lower_window A RA C β γ hTrace (hW' _ hBand)
  exact fun h=>disjoint_left.1 (actual_DL_original_deep_window_disjoint_base F k (2*q+2) (by omega))
    h (Win.deepest _ hE hWin)

end GeneralMultibrot.ActualDLRealAttachment
