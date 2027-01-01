/-
Private general-degree Multibrot.
Actual open marked chart of EVERY positive parent phase, obtained by
the genuine one-to-one noncritical tail on its physical full source,
not merely a homeomorphism of the filled set. This supplies local
backward fill and exact shifted marked ray limits for all residues.
-/
module
public import GeneralMultibrot.ActualArbitraryChildPhaseNoncut
public import GeneralMultibrot.ActualHybridMarkedInverseSectors
public import GeneralMultibrot.ActualRegularAttachmentSides
public import GeneralMultibrot.ActualHybridExcludedAttachment

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualLittlePhaseHomeomorph GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.ActualArbitraryChildPhaseNoncut GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.ActualHybridMarkedInverseSectors GeneralMultibrot.ActualRegularAttachmentSides
open GeneralMultibrot.ActualOldAttachmentTransport
noncomputable section
namespace GeneralMultibrot.ActualHybridPositivePhaseChart
set_option maxHeartbeats 2000000

/-- A genuine positive intermediate phase carries the same exact
hybrid chart on an actual open neighborhood. The chosen old tail
is one-to-one on the FULL physical phase source. -/
theorem actual_positive_phase_chart {d n i:ℕ} (hd:2≤d) (hn:0<n) (hi : 0 < i) (hiN : i < n)
    {c a:ℂ} (L:LittleReturn d c n)
    (hU:L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc:IsPreconnected L.V) (hVb:Bornology.IsBounded L.V) (hVf:IsPreconnected L.Vᶜ)
    (hSkip:∀z∈L.U,∀ k:ℕ,0<k→k<n→(criticalIter d c)^[k] z≠0)
    (h0:(0:ℂ)∈littleFill L)
    {J:ℂ→ℂ} {V0:Set ℂ}
    (hJc:ContinuousOn J L.V) (hJi:InjOn J L.V)
    (hOpen:∀ W:Set ℂ,IsOpen W→W⊆L.V→IsOpen (J '' W))
    (hVo:IsOpen V0) (hKV:littleFill L⊆V0) (hVU:V0⊆L.U)
    (hConj:∀z∈V0,J ((criticalIter d c)^[n] z)=criticalIter d a (J z))
    (hImg:J '' littleFill L=filledJuliaSet d a) :
    let F:=(criticalIter d c)^[n]
    let G:=(criticalIter d c)^[n-i]
    let C:=(criticalIter d c)^[i] '' littleFill L
    let W:=(criticalIter d c)^[i] '' L.U
    let J':=J∘G
    let V':=W∩G⁻¹' L.V
    let V0':=W∩G⁻¹' V0
    G '' C=littleFill L∧IsOpen W∧InjOn G W∧C⊆W∧
    IsCompact C∧C⊆filledJuliaSet d c∧
    IsOpen V'∧IsOpen V0'∧C⊆V0'∧V0'⊆V'∧
    ContinuousOn J' V'∧InjOn J' V'∧(∀ U:Set ℂ,IsOpen U→U⊆V'→IsOpen (J' '' U))∧
    J' '' C=filledJuliaSet d a∧
    (∀z∈V0',J' (F z)=criticalIter d a (J' z))∧
    (∀z∈C,∀ᶠ w in 𝓝 z,F w∈C→w∈C) := by
  dsimp only
  let f:=criticalIter d c
  let F:=f^[n]
  let G:=f^[n-i]
  let K:=littleFill L
  let C:=f^[i] '' K
  let W:=f^[i] '' L.U
  let J':=J∘G
  let V':=W∩G⁻¹' L.V
  let V0':=W∩G⁻¹' V0
  have h0V:F 0∈L.V:=L.maps (littleFill_subset_U L h0)
  have hW:W=connectedComponentIn (G⁻¹' L.V) (f^[i] 0):=by
    change (criticalIter d c)^[i] '' L.U=connectedComponentIn (((criticalIter d c)^[n-i])⁻¹' L.V) ((criticalIter d c)^[i] 0)
    rw [hU];exact phase_image_component hd c hiN.le L.Vopen hVb h0V
  have hBase:G (f^[i] 0)∈L.V:=by
    dsimp [G];rw [←iterate_add_apply,Nat.sub_add_cancel hiN.le];exact h0V
  have hAvoid:∀z∈connectedComponentIn (G⁻¹' L.V) (f^[i] 0),∀ k<n-i,f^[k] z≠0:=by
    intro z hz k hk
    rw [←hW] at hz
    obtain ⟨w,hw,rfl⟩:=hz
    rw [←iterate_add_apply]
    exact hSkip w hw (k+i) (by omega) (by omega)
  have hInj:InjOn G W:=by rw [hW];exact actual_full_noncritical_iterate_inj hd c L.Vopen hVb hVf hBase hAvoid
  have hCW:C⊆W:=image_mono (littleFill_subset_U L)
  have hGC:G '' C=K:=by
    rw [show G '' C=F '' K from by
      dsimp [G,C,F];rw [image_image];congr 1
      funext z;rw [←iterate_add_apply,Nat.sub_add_cancel hiN.le]]
    exact actual_return_image_little_fill hd L hU hVc hVb h0
  have hCcomp:IsCompact C:=(littleFill_isCompact L).image (return_continuous d c i)
  have hCglob:C⊆filledJuliaSet d c:=by
    rintro z ⟨w,hw,rfl⟩
    exact littleCycle_subset_filled hn L (mem_littleCycle.2 ⟨i,hiN,w,hw,rfl⟩)
  have hWo:IsOpen W:=iterate_isOpenMap hd c i _ L.Uopen
  have hGc:Continuous G:=return_continuous d c (n-i)
  have hV'o:IsOpen V':=hWo.inter (L.Vopen.preimage hGc)
  have hV0'o:IsOpen V0':=hWo.inter (hVo.preimage hGc)
  have hCV0':C⊆V0':=by
    intro z hz
    have hg:G z∈K:=by rw [←hGC];exact mem_image_of_mem G hz
    exact ⟨hCW hz,hKV hg⟩
  have hV0sub:V0'⊆V':=fun z hz=>⟨hz.1,L.closureIn (subset_closure (hVU hz.2))⟩
  have hJ'c:ContinuousOn J' V':=hJc.comp hGc.continuousOn (fun z hz=>hz.2)
  have hJ'i:InjOn J' V':=fun z hz w hw he=>hInj hz.1 hw.1 (hJi hz.2 hw.2 he)
  have hImgComp(U:Set ℂ):(J∘G) '' U=J '' (G '' U):=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩;exact ⟨G w,⟨w,hw,rfl⟩,rfl⟩
    · rintro ⟨y,⟨w,hw,rfl⟩,rfl⟩;exact ⟨w,hw,rfl⟩
  have hJ'o:∀U:Set ℂ,IsOpen U→U⊆V'→IsOpen (J' '' U):=by
    intro U hUo hUS
    change IsOpen ((J∘G) '' U)
    rw [hImgComp U]
    apply hOpen _ (iterate_isOpenMap hd c (n-i) _ hUo)
    exact image_subset_iff.mpr (fun z hz=>(hUS hz).2)
  have hJ'img:J' '' C=filledJuliaSet d a:=by
    change (J∘G) '' C=_
    rw [hImgComp C,hGC]
    exact hImg
  have hComm(z:ℂ):G (F z)=F (G z):=by
    dsimp [G,F];rw [←iterate_add_apply,←iterate_add_apply,Nat.add_comm]
  have hJ'Conj:∀z∈V0',J' (F z)=criticalIter d a (J' z):=by
    intro z hz
    change J (G (F z))=criticalIter d a (J (G z))
    rw [hComm z];exact hConj _ hz.2
  have hBack:∀z∈C,∀ᶠ w in 𝓝 z,F w∈C→w∈C:=by
    intro z hz
    filter_upwards [hV0'o.mem_nhds (hCV0' hz)] with w hw hFw
    have hGFK:G (F w)∈K:=by rw [←hGC];exact mem_image_of_mem G hFw
    have hFGK:F (G w)∈K:=hComm w ▸ hGFK
    have hGwK:G w∈K:=by
      intro j
      cases j with
      | zero=>simpa using hVU hw.2
      | succ j=>rw [iterate_succ_apply];exact hFGK j
    obtain ⟨y,hy,he⟩:G w∈G '' C:=hGC.symm ▸ hGwK
    exact (hInj (hCW hy) hw.1 he) ▸ hy
  exact ⟨hGC,hWo,hInj,hCW,hCcomp,hCglob,hV'o,hV0'o,hCV0',hV0sub,hJ'c,hJ'i,hJ'o,hJ'img,hJ'Conj,hBack⟩

/-- Exact equivalence of full phase limits after shifting an actual
ray by any finite iterate. Both rescalings are positive and preserve
the punctured limit direction. -/
theorem actual_shifted_phase_limit_iff {d k:ℕ} (hd:2≤d) {c a v:ℂ}
    (hc:c∈multibrotSet d) (J:ℂ→ℂ) (A:ℝ) :
    Tendsto (fun t=>globalPhi d hd a (J ((criticalIter d c)^[k] (physicalStrip hd c (t,A))))) (𝓝[>] 0) (𝓝 v) ↔
      Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,(d:ℝ)^k*A)))) (𝓝[>] 0) (𝓝 v) := by
  let D:ℝ:=(d:ℝ)^k
  let P:=fun t=>globalPhi d hd a (J ((criticalIter d c)^[k] (physicalStrip hd c (t,A))))
  let Q:=fun t=>globalPhi d hd a (J (physicalStrip hd c (t,D*A)))
  have hD:0<D:=by dsimp [D];positivity
  have hMap (r:ℝ) (hr:0<r):Tendsto (fun t:ℝ=>r*t) (𝓝[>] 0) (𝓝[>] 0):=by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using (show Tendsto (id:ℝ→ℝ) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul r
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hr ht
  have he:∀ t>0,P t=Q (D*t):=by
    intro t ht
    dsimp [P,Q,D]
    rw [physicalStrip_iterate hd hc (q:=(t,A)) ht k]
  constructor
  · intro hP
    have h:=hP.comp (hMap D⁻¹ (inv_pos.mpr hD))
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change P (D⁻¹*t)=Q t
    rw [he _ (mul_pos (inv_pos.mpr hD) ht),show D*(D⁻¹*t)=t by field_simp]
  · intro hQ
    have h:=hQ.comp (hMap D hD)
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (he t ht).symm

end GeneralMultibrot.ActualHybridPositivePhaseChart
