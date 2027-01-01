/- Match genuine occupied physical sector phases to the ordered
common contour-fan bands. Each source gap has its literal unique
left-ray index, and a common noncontact ray proves the same target
gap. No cyclic permutation of source-target bands is postulated. -/
module
public import GeneralMultibrot.ActualAKLSAlignedMarkedGap
public import GeneralMultibrot.ActualAKLSContactCanonicalSew
public import GeneralMultibrot.ActualAKLSPairedContactFans

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualFixedSectorComplements
open GeneralMultibrot.ActualCFreeGapPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualAKLSRelativeCircleOrder GeneralMultibrot.ActualShortestPortraitSector
open GeneralMultibrot.ActualAKLSContactGapAssignment GeneralMultibrot.ActualAKLSContactFanOrder
open GeneralMultibrot.ActualAKLSPairedContactFans GeneralMultibrot.ActualAKLSAlignedMarkedGap
open GeneralMultibrot.ActualAKLSBandContactPatch GeneralMultibrot.ActualAKLSContactCanonicalSew
open GeneralMultibrot.ActualAKLSPhysicalAccessContour
namespace GeneralMultibrot.ActualAKLSActualBandFamily
set_option maxHeartbeats 5500000

structure MarkedPhaseInput (d:ℕ)(hd:2≤d)(a b x y:ℂ)(n:ℕ) where
  K : Set ℂ
  K' : Set ℂ
  H : ℂ→ℂ
  βH : NoWanderingDomains.BeltramiCoeff
  hK : IsCompact K
  hKa : K⊆filledJuliaSet d a
  hKb : K'⊆filledJuliaSet d b
  hx : x∈K
  hy : y∈K'
  hConn : IsPreconnected (K\{x})
  hConn' : IsPreconnected (K'\{y})
  hFull' : IsPreconnected K'
  hInv : MapsTo ((criticalIter d a)^[n]) K K
  hQC : NoWanderingDomains.IsQCAnalytic H βH
  hHy : H x=y
  hHK : H '' K=K'
  hConj : ∀ᶠ z in 𝓝 x,(criticalIter d b)^[n] (H z)=H ((criticalIter d a)^[n] z)
  A : ℝ
  B : ℝ
  hGap : NextGap (landingAngles d hd a x) A B
  hB1 : B<A+1
  hSector : K\{x}⊆gapSector hd a x A B
  z : ℂ
  w : ℂ
  hZ : z∈K\{x}
  hW : w∈K'\{y}
  u : ℂ
  hu : ‖u‖=1
  hMarkA : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) a u) (𝓝[>]0) (𝓝 z)
  hMarkB : Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b u) (𝓝[>]0) (𝓝 w)

theorem actual_marked_phase_band_family {d n m:ℕ}{hd:2≤d}{a b x y lamA lamB:ℂ}{θ:ℝ}
    (hn:0<n)(ha:a∈multibrotSet d)(hb:b∈multibrotSet d)
    (D:MatchedContactFans d hd a b x y n lamA lamB θ)
    (P:Fin m→MarkedPhaseInput d hd a b x y n)
    (hInj:Injective (fun i=>phaseAngle ((P i).A))):
    ∃H:ℂ→ℂ,∃β:NoWanderingDomains.BeltramiCoeff,
      NoWanderingDomains.IsQCAnalytic H β∧H x=y∧
      (∀j≤D.q,∃T:ℝ,∀t≤T,H (realRayTime d hd a (phaseAngle (D.Da.R j).angle) n t)=
        realRayTime d hd b (phaseAngle (D.Db.R j).angle) n t)∧
      (∀j≤D.q,∃T:ℝ,∀t≤T,H=ᶠ[𝓝 (realRayTime d hd a (phaseAngle (D.Da.R j).angle) n t)]
        (fun z=>globalChi d hd b (globalPhi d hd a z)))∧
      ∀i:Fin m,∃δ>0,∀z∈((P i).K\{x})∩ball x δ,H=ᶠ[𝓝 z](P i).H:=by
  classical
  have hSel(i:Fin m):∃j:Fin D.q,phaseAngle (D.Da.R j.val).angle=phaseAngle (P i).A∧
      (P i).K\{x}⊆gapSector hd a x (D.Da.R j.val).angle (D.Da.R (j.val+1)).angle:=by
    let S:=P i
    obtain ⟨k,hk₀,hk₁⟩:=normalize_angle_interval θ S.A
    have hL:S.A+(k:ℝ)∈landingAngles d hd a x:=landingAngles_add_int S.hGap.1 k
    obtain ⟨j,hj,hjEq⟩:=D.hACover _ ⟨hL,hk₀,hk₁⟩
    have hGG:=nextGap_shift (fun z hz l=>landingAngles_add_int hz l) S.hGap k
    rw [←hjEq] at hGG
    have he:=nextGap_upper_unique (D.hGapA j hj).1 hGG
    refine ⟨⟨j,hj⟩,?_,?_⟩
    · rw [hjEq,phaseAngle_add_int]
    · change S.K\{x}⊆gapSector hd a x (D.Da.R j).angle (D.Da.R (j+1)).angle
      rw [hjEq,he,gapSector_int_shift]
      exact S.hSector
  choose j hPhase hSector using hSel
  have hjInj:Injective j:=by
    intro i i' he
    apply hInj
    exact (hPhase i).symm.trans ((congrArg (fun j:Fin D.q=>phaseAngle (D.Da.R j.val).angle) he).trans (hPhase i'))
  have hSectorB(i:Fin m):(P i).K'\{y}⊆gapSector hd b y (D.Db.R (j i).val).angle (D.Db.R ((j i).val+1)).angle:=by
    let S:=P i
    let k:=j i
    have hGapA:=(D.hGapA k.val k.isLt)
    have hGapB:=(D.hGapB k.val k.isLt)
    have hEq:(D.Da.R k.val).angle= (D.Db.R k.val).angle:=D.hLabels _ k.isLt.le
    have hEq':(D.Da.R (k.val+1)).angle=(D.Db.R (k.val+1)).angle:=D.hLabels _ k.isLt
    rw [←hEq,←hEq'] at hGapB ⊢
    exact actual_aligned_noncontact_mark_gap hd ha hb hGapA.1.2.2.1 hGapA.2
      hGapA.1.1 hGapA.1.2.1 hGapB.1.1 hGapB.1.2.1 S.hKa S.hKb S.hZ S.hW
      (hSector i) S.hConn' S.hu S.hMarkA S.hMarkB
  let Input(i:Fin m):BandInput D.Da D.Db (j i):=
    let S:=P i
    {K:=S.K,K':=S.K',H:=S.H,βH:=S.βH,hK:=S.hK,hKsub:=S.hKa,hK'sub:=S.hKb,hx:=S.hx,hy:=S.hy,
      hKc:=S.hConn,hKn:=⟨S.z,S.hZ⟩,hK'c:=S.hFull',hK'n:=⟨S.w,S.hW⟩,
      hInv:=S.hInv,hH:=S.hQC,hHy:=S.hHy,hHK:=S.hHK,hConj:=S.hConj,
      hGa:=(D.hGapA _ (j i).isLt).1,hGb:=(D.hGapB _ (j i).isLt).1,
      ha1:=(D.hGapA _ (j i).isLt).2,hb1:=(D.hGapB _ (j i).isLt).2,hKa:=hSector i,hKb:=hSectorB i}
  let s:=range j
  let I(k:Fin D.q)(hk:k∈s):BandInput D.Da D.Db k:=by
    let i:=Classical.choose hk
    have he:j i=k:=Classical.choose_spec hk
    let S:=P i
    refine { K:=S.K,K':=S.K',H:=S.H,βH:=S.βH,hK:=S.hK,hKsub:=S.hKa,hK'sub:=S.hKb,hx:=S.hx,hy:=S.hy,
             hKc:=S.hConn,hKn:=⟨S.z,S.hZ⟩,hK'c:=S.hFull',hK'n:=⟨S.w,S.hW⟩,
             hInv:=S.hInv,hH:=S.hQC,hHy:=S.hHy,hHK:=S.hHK,hConj:=S.hConj,
             hGa:=(D.hGapA _ k.isLt).1,hGb:=(D.hGapB _ k.isLt).1,
             ha1:=(D.hGapA _ k.isLt).2,hb1:=(D.hGapB _ k.isLt).2,hKa:=?_,hKb:=?_ }
    · rw [←he];exact hSector i
    · rw [←he];exact hSectorB i
  obtain ⟨H,β,hQC,hXY,hRay,hCanon,hMatch⟩:=actual_finite_contact_quotient_sew_canonical D.Da D.Db hn ha hb
    D.hCa D.hCb D.βA D.βB D.hA D.hB D.hLA D.hLB D.hSA D.hSB D.hLabels s I
  refine ⟨H,β,hQC,hXY,hRay,hCanon,?_⟩
  intro i
  have hi:j i∈s:=mem_range_self _
  have hChoice:Classical.choose hi=i:=hjInj (Classical.choose_spec hi)
  obtain ⟨δ,hδ,hδMatch⟩:=hMatch (j i) hi
  change ∀z∈((P (Classical.choose hi)).K\{x})∩ball x δ,H=ᶠ[𝓝 z](P (Classical.choose hi)).H at hδMatch
  rw [hChoice] at hδMatch
  exact ⟨δ,hδ,hδMatch⟩

end GeneralMultibrot.ActualAKLSActualBandFamily
