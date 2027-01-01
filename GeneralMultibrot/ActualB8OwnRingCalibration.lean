/- The two low sheet calibrations use actual local immersion
uniqueness and the true embedded cap. In particular projection
to the physical plane is NEVER taken to be globally injective. -/
module
public import GeneralMultibrot.ActualB8OrdinaryNearAnchor
public import GeneralMultibrot.ActualFilledReturnCommutation
public import GeneralMultibrot.ActualNestedEndUniformLow
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualB10BoundedPathClass GeneralMultibrot.ActualFilledReturnCommutation
namespace GeneralMultibrot.ActualPhaseAB10
set_option maxHeartbeats 5000000
local notation "𝔻"=>ball (0:ℂ) 1

theorem actual_regular_open_image {U:Set ℂ}{f:ℂ→ℂ}
    (hU:IsOpen U)(hd:DifferentiableOn ℂ f U)(hn:∀z∈U,deriv f z≠0):IsOpen (f '' U):=by
  rw[isOpen_iff_mem_nhds]
  rintro _ ⟨z,hz,rfl⟩
  have hS:HasStrictDerivAt f (deriv f z) z:=(hd.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt
  let e:OpenPartialHomeomorph ℂ ℂ:=(hS.hasStrictFDerivAt_equiv (hn z hz)).toOpenPartialHomeomorph f
  have hze:z∈e.source:=(hS.hasStrictFDerivAt_equiv (hn z hz)).mem_toOpenPartialHomeomorph_source
  have hV:IsOpen (U∩e.source):=hU.inter e.open_source
  have hVo:IsOpen (f '' (U∩e.source)):=TauCeti.isOpen_image_of_differentiableOn_of_injOn
    hV (hd.mono inter_subset_left) (e.injOn.mono inter_subset_right)
  exact mem_of_superset (hVo.mem_nhds (mem_image_of_mem _ ⟨hz,hze⟩)) (image_mono inter_subset_left)

theorem actual_ring_lower_open {D K:Set ℂ}(hD:IsOpen D)(hKD:K⊆D)
    (R:RingCoordinates D K){s:ℝ}(hs:0<s)(hsh:s≤R.h):
    IsOpen (Lower K R.P s)∧K⊆Lower K R.P s∧Lower K R.P s⊆D:=by
  have hS:S s⊆S R.h:=S_mono hsh
  have hRing:MapsTo R.P (S s) (D\K):=R.chart.af.maps.mono_left hS
  have hOut:IsOpen (R.P '' S s):=actual_regular_open_image (isOpen_S s)
    (R.chart.af.diff.mono hS) (fun z hz=>R.chart.af.deriv_ne z (hS hz))
  obtain ⟨O,hO,hOs⟩:=R.chart.onto s hs
  obtain ⟨W,hWo,hKW,hWO⟩:=mem_nhdsSet_iff_exists.1 hO
  have hSub:W∩D⊆Lower K R.P s:=by
    intro z hz
    by_cases hK:z∈K
    · exact Or.inl hK
    · have H:=hOs ⟨hWO hz.1,⟨hz.2,hK⟩⟩
      rw[min_eq_left hsh] at H
      exact Or.inr H
  refine ⟨?_,subset_union_left,union_subset hKD (image_subset_iff.2 (fun _ hz=>(hRing hz).1))⟩
  rw[isOpen_iff_mem_nhds]
  intro z hz
  rcases hz with hz|hz
  · exact mem_of_superset ((hWo.inter hD).mem_nhds ⟨hKW hz,hKD hz⟩) hSub
  · exact mem_of_superset (hOut.mem_nhds hz) subset_union_right

/-- Same two actual normalized ring approaches in one physical
sheet. Both approach the actual cap: the common physical map
then fixes their relative deck, even when it folds elsewhere. -/
theorem actual_calibrated_child_own_ring {Y K:Set ℂ}
    (A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (R Q:RingCoordinates 𝔻 (D.ψ '' A.C))(hR:R.h=A.h)
    (hRing:∀z∈S R.h,A.Q (D.φ (R.P z))=A.P z)
    {P ρ:ℂ→ℂ}{h:ℝ}(hh:0<h)(τ:EndTransport P A.P ρ h A.h)
    {ξ:ℂ→ℂ}(hξd:DifferentiableOn ℂ ξ (S h))(hξm:MapsTo ξ (S h) (S Q.h))
    (hξlow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(ξ z).im<ε)
    (hProj:∀z∈S h,A.Q (D.φ (Q.P (ξ z)))=ρ (P z)):
    ∀z∈S h,Q.P (ξ z)=R.P (τ.T z):=by
  let X:=D.ψ '' A.C
  let σ:=A.Q∘D.φ
  have hτm:MapsTo τ.T (S h) (S R.h):=by rw[hR];exact τ.m
  have hRlow:∀δ>0,∃ε>0,∀z∈S h,z.im<ε→(τ.T z).im<δ:=
    ActualNormalizedFilledEnd.actual_end_transport_uniform_low τ
  let W:=D.ψ '' (A.H '' A.V)
  have hWo:IsOpen W:=TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (A.H.isOpenMap _ A.Vjordan.isOpen) (D.ψd.mono A.HV) (D.ψb.injOn.mono A.HV)
  have hXW:X⊆W:=by dsimp[X,W];rw[←A.HC];exact image_mono (image_mono A.KV)
  have hWsub:InjOn σ W:=by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩ _ ⟨_,⟨v,hv,rfl⟩,rfl⟩ he
    change A.Q (D.φ (D.ψ (A.H u)))=A.Q (D.φ (D.ψ (A.H v))) at he
    rw[D.left _ (A.HV (mem_image_of_mem _ hu)),D.left _ (A.HV (mem_image_of_mem _ hv)),
      show A.Q (A.H u)=u from A.QH hu,show A.Q (A.H v)=v from A.QH hv] at he
    rw[he]
  obtain ⟨δ,hδ,hRδ⟩:=R.chart.af.low W (hWo.mem_nhdsSet.2 hXW)
  obtain ⟨δ',hδ',hQδ⟩:=Q.chart.af.low W (hWo.mem_nhdsSet.2 hXW)
  obtain ⟨ε,hε,hRt⟩:=hRlow δ hδ
  obtain ⟨ε',hε',hQt⟩:=hξlow δ' hδ'
  let t:=min h (min ε ε')/2
  have ht:0<t:=half_pos (lt_min hh (lt_min hε hε'))
  have htH:t<h:=by dsimp[t];have H:=min_le_left h (min ε ε');linarith
  have htR:t<ε:=by dsimp[t];have H:=(min_le_right h (min ε ε')).trans (min_le_left ε ε');linarith
  have htQ:t<ε':=by dsimp[t];have H:=(min_le_right h (min ε ε')).trans (min_le_right ε ε');linarith
  let z₀:ℂ:=(t:ℝ)*I
  have hz₀:z₀∈S h:=by simp[z₀,S,ht,htH]
  have h₀:Q.P (ξ z₀)=R.P (τ.T z₀):=hWsub
    (hQδ _ (hξm hz₀) (hQt _ hz₀ (by simpa[z₀] using htQ)))
    (hRδ _ (hτm hz₀) (hRt _ hz₀ (by simpa[z₀] using htR)))
    ((hProj _ hz₀).trans (by change ρ (P z₀)=A.Q (D.φ (R.P (τ.T z₀)));rw[hRing _ (hτm hz₀),τ.c _ hz₀]))
  have hReg:=actual_normalized_filled_projection_regular A D
  exact actual_filled_lift_eq (convex_S h).isPreconnected isOpen_ball hReg.1 hReg.2
    (Q.chart.af.diff.continuousOn.comp hξd.continuousOn hξm)
    (R.chart.af.diff.continuousOn.comp τ.d.continuousOn hτm)
    (fun z hz=>(Q.chart.af.maps (hξm hz)).1)
    (fun z hz=>(hProj _ hz).trans (by change ρ (P z)=A.Q (D.φ (R.P (τ.T z)));rw[hRing _ (hτm hz),τ.c _ hz]))
    hz₀ h₀

/-- A continuous approach whose physical projection is in the
literal lower funnel stays in its OWN lower normalized component
if anchored there once. The inverse of the physical projection
is used only on its proved injective lower ring. -/
theorem actual_own_ring_lift_persistence {Y K D₀:Set ℂ}
    (A:FilledEnd Y K){b:ℂ}(D:DiskCoordinates A.D b)
    (R:RingCoordinates 𝔻 (D.ψ '' A.C))(hR:R.h=A.h)
    (hRing:∀z∈S R.h,A.Q (D.φ (R.P z))=A.P z)
    (hCap:(A.Q∘D.φ) '' (D.ψ '' A.C)=K)
    (hY:Y⊆Kᶜ)
    (hFib:∀z∈S (A.h/2),∀w∈S (A.h/2),A.P z=A.P w→∃n:ℤ,w=z+n)
    (hD₀:IsPreconnected D₀)
    {F:ℂ→ℂ}(hFc:ContinuousOn F D₀)(hFm:MapsTo F D₀ 𝔻)
    (hP:∀z∈D₀,A.Q (D.φ (F z))∈Lower K A.P (A.h/2))
    {z₀:ℂ}(hz₀:z₀∈D₀)(hF₀:F z₀∈Lower (D.ψ '' A.C) R.P (A.h/2)):
    MapsTo F D₀ (Lower (D.ψ '' A.C) R.P (A.h/2)):=by
  let X:=D.ψ '' A.C
  let σ:=A.Q∘D.φ
  let U:=Lower X R.P (A.h/2)
  have hXD:X⊆𝔻:=image_subset_iff.2 (fun z hz=>D.ψb.mapsTo (A.CD hz))
  have hHalf:0<A.h/2:=half_pos A.U.af.h_pos
  obtain ⟨hU,_,hUD⟩:=actual_ring_lower_open isOpen_ball hXD R hHalf
    (by rw[hR];linarith [A.U.af.h_pos])
  obtain ⟨hImg,hI,_⟩:=actual_own_ring_projection_transfer A D R hR hRing hCap hY hFib
  have hEq:σ '' U=Lower K A.P (A.h/2):=hImg _ (by linarith [A.U.af.h_pos])
  have hReg:=actual_normalized_filled_projection_regular A D
  let v:=invFunOn σ U
  have hvd:DifferentiableOn ℂ v (σ '' U):=(hReg.1.mono hUD).invFunOn hU hI
  have hvb:BijOn v (σ '' U) U:=hI.bijOn_image.symm hI.bijOn_image.invOn_invFunOn.symm
  have hL:MapsTo (σ∘F) D₀ (σ '' U):=fun z hz=>hEq.symm ▸ hP z hz
  have hV:MapsTo (v∘σ∘F) D₀ U:=hvb.mapsTo.comp hL
  have hσv:∀z∈D₀,σ (v (σ (F z)))=σ (F z):=fun z hz=>
    (hI.bijOn_image.invOn_invFunOn).2 (hL hz)
  have hEqF:EqOn F (v∘σ∘F) D₀:=actual_filled_lift_eq hD₀ isOpen_ball hReg.1 hReg.2
    hFc (hvd.continuousOn.comp (hReg.1.continuousOn.comp hFc hFm) hL)
    hFm (fun z hz=>(hσv z hz).symm) hz₀
    ((hI.bijOn_image.invOn_invFunOn).1 hF₀).symm
  intro z hz
  rw[hEqF hz]
  exact hV hz

end GeneralMultibrot.ActualPhaseAB10
