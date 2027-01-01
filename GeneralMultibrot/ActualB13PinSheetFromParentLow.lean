/- SOURCE ONLY. The exact normalized sheet field in B8CrossData
is forced by the selected parent lower approach and the actual
child pin. We do not identify universal deck integers from a
normalized sheet equality. -/
module
public import GeneralMultibrot.ActualB13RetainedPinUniformBound
public import GeneralMultibrot.ActualB8OwnRingCalibration
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualFilledReturnCommutation GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualJordanRingHeight (RingCoordinates)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000
local notation "𝔻" => ball (0:ℂ) 1

/-- Two normalized physical approaches meet in the common actual
cap neighborhood. This pins their *normalized* lifts on the whole
strip by local regularity, without assuming the folded Q injective
on any large region. -/
theorem actual_B13_normalized_sheet_from_low {Y K:Set ℂ}
    (A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (R:RingCoordinates 𝔻 (D.ψ '' A.C))(hR:R.h=A.h)
    (hProj:∀z∈S R.h,A.Q (D.φ (R.P z))=A.P z)
    {P ρ F:ℂ→ℂ}{h:ℝ}(τ:EndTransport P A.P ρ h A.h)
    (hFc:ContinuousOn F (S h))(hFm:MapsTo F (S h) 𝔻)
    (hPhys:∀z∈S h,A.Q (D.φ (F z))=ρ (P z))
    {ζ:ℝ→ℂ}(hζ:∀ᶠ t in 𝓝[>] (0:ℝ),ζ t∈S h)
    (hLow:∀ε>0,∀ᶠ t in 𝓝[>] (0:ℝ),(ζ t).im<ε)
    {v:ℂ}(hv:v∈D.ψ '' A.C)
    (hCap:Tendsto (F∘ζ) (𝓝[>] (0:ℝ)) (𝓝 v)):
    EqOn F (R.P∘τ.T) (S h):=by
  let W:=D.ψ '' (A.H '' A.V)
  let σ:=A.Q∘D.φ
  have hWo:IsOpen W:=TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (A.H.isOpenMap _ A.Vjordan.isOpen) (D.ψd.mono A.HV) (D.ψb.injOn.mono A.HV)
  have hXW:D.ψ '' A.C⊆W:=by dsimp[W];rw[←A.HC];exact image_mono (image_mono A.KV)
  have hWi:InjOn σ W:=by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩ _ ⟨_,⟨w,hw,rfl⟩,rfl⟩ he
    change A.Q (D.φ (D.ψ (A.H u)))=A.Q (D.φ (D.ψ (A.H w))) at he
    rw[D.left _ (A.HV (mem_image_of_mem _ hu)),D.left _ (A.HV (mem_image_of_mem _ hw)),
      show A.Q (A.H u)=u from A.QH hu,show A.Q (A.H w)=w from A.QH hw] at he
    rw[he]
  have hτm:MapsTo τ.T (S h) (S R.h):=by rw[hR];exact τ.m
  have hRlow:=actual_end_transport_uniform_low τ
  obtain ⟨δ,hδ,hRδ⟩:=R.chart.af.low W (hWo.mem_nhdsSet.2 hXW)
  obtain ⟨ε,hε,hτε⟩:=hRlow δ hδ
  have hFnear:∀ᶠ t in 𝓝[>] (0:ℝ),F (ζ t)∈W:=hCap.eventually (hWo.mem_nhds (hXW hv))
  have hTnear:∀ᶠ t in 𝓝[>] (0:ℝ),R.P (τ.T (ζ t))∈W:=by
    filter_upwards[hζ,hLow ε hε] with t ht ht'
    exact hRδ _ (hτm ht) (hτε _ ht ht')
  have hSame:∀z∈S h,σ (F z)=σ (R.P (τ.T z)):=by
    intro z hz
    change A.Q (D.φ (F z))=A.Q (D.φ (R.P (τ.T z)))
    rw[hPhys _ hz,hProj _ (hτm hz),τ.c _ hz]
  obtain ⟨t,⟨ht,hF⟩,hT⟩:=((hζ.and hFnear).and hTnear).exists
  have hPin:F (ζ t)=R.P (τ.T (ζ t)):=hWi hF hT (hSame _ ht)
  have hReg:=actual_normalized_filled_projection_regular A D
  exact actual_filled_lift_eq (convex_S h).isPreconnected isOpen_ball hReg.1 hReg.2
    hFc (R.chart.af.diff.continuousOn.comp τ.d.continuousOn hτm) hFm hSame ht hPin

/-- Conditional ONLY on the exact parent lower approach to prove
the hSheet field for the already chosen pin G. The child-side
cap convergence is a consequence of the same square; it is not a
separate geometric assumption or a new comparison map. -/
theorem actual_B13_retained_pin_hasSheet_of_parent_low
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    {n:ℕ}{ϑ Emax:ℝ}(R:RetainedActualB10PinTuple X n ϑ Emax)
    (i:Fin (T.p n))(j:Fin (T.q n))
    {J J' G G₀:ℂ→ℂ}
    (hJm:MapsTo J 𝔻 𝔻)(hJ'd:DifferentiableOn ℂ J' 𝔻)(hJ'0:J' 0=0)
    (hGd:DifferentiableOn ℂ G 𝔻)(hGm:MapsTo G 𝔻 𝔻)
    (hLowG₀:Tendsto (fun t=>G₀ (R.returned (R.β,t))) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hPhys:∀z∈𝔻,(V.W (n+1) (T.child n i j)).Φ (G z)=(V.W n i).Φ z)
    (hSquare:EqOn (G∘J∘R.D) (J'∘G₀) 𝔻)
    (hParentLow:∀ε>0,∀ᶠ t in 𝓝[>] (0:ℝ),
      (((V.W n i).g j).T (J (R.D (R.returned (R.β,t))))).im<ε):
    ∀z∈S ((V.W n i).childH j),
      (V.W (n+1) (T.child n i j)).p (G (((V.W n i).g j).T' z))=
      (V.W (n+1) (T.child n i j)).R.P ((X.cross.τ n i j).T z):=by
  let A:=V.W n i
  let k:=T.child n i j
  let N:=V.W (n+1) k
  let L:=A.g j
  let τ:=X.cross.τ n i j
  let zret:=fun t:ℝ=>R.returned (R.β,t)
  let u:=fun t:ℝ=>J (R.D (zret t))
  let ζ:=L.T∘u
  let F:=N.p ∘ G ∘ L.T'
  have ht:∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1:=Ioo_mem_nhdsGT one_pos
  have hret:∀ᶠ t in 𝓝[>] (0:ℝ),zret t∈𝔻:=ht.mono fun t h=>R.returnedMap ⟨R.betaI,h⟩
  have hu:∀ᶠ t in 𝓝[>] (0:ℝ),u t∈𝔻:=hret.mono fun t h=>hJm (R.Dmaps h)
  have hζ:∀ᶠ t in 𝓝[>] (0:ℝ),ζ t∈S (A.childH j):=hu.mono fun t h=>L.maps h
  have hFc:ContinuousOn F (S (A.childH j)):=
    N.cover.diff.continuousOn.comp (hGd.continuousOn.comp L.diff'.continuousOn L.maps') (hGm.comp L.maps')
  have hFm:MapsTo F (S (A.childH j)) 𝔻:=fun z hz=>(N.cover.maps (hGm (L.maps' hz))).1
  have hRel:∀z∈S (A.childH j),N.A.Q (N.D.φ (F z))=A.σ (A.childP j z):=by
    intro z hz
    change N.Φ (G (L.T' z))=_
    rw[hPhys _ (L.maps' hz)]
    exact congrArg A.σ (A.child_proj j z hz)
  let y:=(criticalIter d c)^[k.val] (T.cell (n+2)).y
  have hy:y∈T.K (n+1) k:=(actual_state_next_flowers hd (T.qBound (n+1)).1 hc (T.yPeriod (n+1))
    (show (0:ℝ)<1 by norm_num) (T.L (n+1)) (T.L (n+2)) (T.G (n+1)) (T.G (n+2))
    (T.cell (n+1)) (T.cell (n+2)) (T.nest (n+1)) k).2.2.1
  have hv0:N.p 0=N.D.ψ (N.A.H y):=(V.full (n+1) k).data.hp0
  have hv:N.p 0∈N.D.ψ '' N.A.C:=by
    rw[hv0,←N.A.HC]
    exact mem_image_of_mem _ (mem_image_of_mem _ hy)
  have h0:(0:ℂ)∈𝔻:=by simp
  have hJ'Low:Tendsto (fun t=>J' (G₀ (zret t))) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have H:=((hJ'd.differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt.tendsto).comp hLowG₀
    rwa[hJ'0] at H
  have hCap:Tendsto (F∘ζ) (𝓝[>] (0:ℝ)) (𝓝 (N.p 0)):=by
    have H:=((N.cover.diff.differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt.tendsto).comp hJ'Low
    apply H.congr'
    filter_upwards[hret,hu] with t ht' hu'
    change N.p (J' (G₀ (zret t)))=N.p (G (L.T' (L.T (u t))))
    rw[L.left _ hu']
    exact congrArg N.p (hSquare ht').symm
  exact actual_B13_normalized_sheet_from_low N.A N.D N.R N.hR N.hProj τ hFc hFm hRel hζ hParentLow hv hCap

end GeneralMultibrot.ActualNormalizedFilledEnd
