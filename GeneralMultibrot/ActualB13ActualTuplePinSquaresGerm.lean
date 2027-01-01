/- SOURCE ONLY. Assemble all physical pin squares from one literal
retained B10 round and the same selected returned-beta access.
Neither a finite cover endpoint match nor an unmarked deck relabel
is used to infer equality of universal lifts. -/
module
public import GeneralMultibrot.ActualB13RetainedB10ActualTuple
public import GeneralMultibrot.ActualB13RetainedPinSquareKept
public import GeneralMultibrot.ActualB13ParentLowAllPhases
public import GeneralMultibrot.ActualB13PinSheetFromParentLow
public import GeneralMultibrot.ActualB13PinExactSelectedGerm
public import GeneralMultibrot.CanonicalActualFanPrefixExtraction
public import GeneralMultibrot.ActualB13ShiftedRayOrbitCoverage
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualFilledEndData
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualDynamicalRayOrder (phaseAngle)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 6500000
local notation "𝔻" => ball (0:ℂ) 1

/-- For every actual retained round, choose G0 once; its whole beta
germ is the original selected child mark, not a new access lift.
Every other absolute phase has a physical disk lift compatible with
this same G0, D and literal based inverse factors. -/
theorem actual_B13_squares_sheet_germ_of_retained_tuple {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    {T:Tower hd c b B}{hc:c∈RepellingInfinite d}{Hphys m H C Hlink C' Cx:ℝ}
    {V:RetainedB8Tower T hc Hphys m H C}(X:RetainedB8Cross V Hlink C' Cx)
    {n:ℕ}{ϑ Emax:ℝ}(R:RetainedActualB10PinTuple X n ϑ Emax):
    let i₀:=b13PinZero T n
    let j₀:=b13PinIndex T n 0
    let k₀:=b13PinZero T (n+1)
    ∃G₀:ℂ→ℂ,DifferentiableOn ℂ G₀ 𝔻∧MapsTo G₀ 𝔻 𝔻∧dd 0 (G₀ 0)≤Emax+Emax∧
      (∀z∈𝔻,(V.W (n+1) k₀).Φ (G₀ z)=(V.W n i₀).Φ z)∧
      EqOn (G₀∘((V.W n i₀).g j₀).T') (R.selected 0 (Nat.zero_le _)).B (S ((V.W n i₀).childH j₀))∧
      Tendsto (fun t=>G₀ (R.returned (R.β,t))) (𝓝[>] (0:ℝ)) (𝓝 0)∧
      ∀(i:Fin (T.p n))(j:Fin (T.q n)),∃J J' G:ℂ→ℂ,
        DifferentiableOn ℂ J 𝔻∧MapsTo J 𝔻 𝔻∧J 0=0∧
        DifferentiableOn ℂ J' 𝔻∧MapsTo J' 𝔻 𝔻∧J' 0=0∧
        DifferentiableOn ℂ G 𝔻∧MapsTo G 𝔻 𝔻∧
        dd 0 (G 0)≤Emax+Emax+2*(max C C')+Real.pi*(d:ℝ)/m∧
        (∀z∈S ((V.W n i).childH j),
          (V.W (n+1) (T.child n i j)).p (G (((V.W n i).g j).T' z))=
          (V.W (n+1) (T.child n i j)).R.P ((X.cross.τ n i j).T z))∧
        (∀z∈𝔻,(V.W (n+1) (T.child n i j)).Φ (G z)=(V.W n i).Φ z)∧
        EqOn (G∘J∘R.D) (J'∘G₀) 𝔻∧
        let M:=(V.full (n+1) (T.child n i j)).data.outer
        ∃u:Fin (T.q (n+1)),∃ell:ℤ,
          phaseAngle ((d:ℝ)^i.val*((d:ℝ)^(T.p n*j.val)*R.α))=phaseAngle (M.Θ u)∧
          ∀z∈S ((V.W n i).childH j),
            G (((V.W n i).g j).T' z)=M.l u ((X.link n i j).ξ (z+ell)):=by
  intro i₀ j₀ k₀
  let zret:=fun t:ℝ=>R.returned (R.β,t)
  let zraw:=fun t:ℝ=>R.raw (R.β,t)
  have ht:∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1:=Ioo_mem_nhdsGT one_pos
  have hret:∀ᶠ t in 𝓝[>] (0:ℝ),zret t∈𝔻:=ht.mono fun t h=>R.returnedMap ⟨R.betaI,h⟩
  have hRaw:∀ᶠ t in 𝓝[>] (0:ℝ),R.D (zret t)=zraw t:=ht.mono fun t h=>R.Dfirst t h
  have hΓ:∀ᶠ t in 𝓝[>] (0:ℝ),R.round.γ 0 t∈S ((V.W n i₀).childH j₀):=
    ht.mono fun t h=>R.gammaMem 0 (Nat.zero_le _) t h
  have hΓret:∀ᶠ t in 𝓝[>] (0:ℝ),R.round.γ 0 t=((V.W n i₀).g j₀).T (zret t):=
    ht.mono fun t h=>R.gammaZero t h
  obtain ⟨w,hw,hwi,hA,hB⟩:=R.middle 0 (Nat.zero_le _)
  obtain ⟨G₀,hGd,hGm,hGN,hGphys,hGgerm,hOwn,hGLow⟩:=
    actual_B13_retained_beta_cross_once V n i₀ j₀ (X.pinLink n j₀)
      (R.selected 0 (Nat.zero_le _)) hΓ hret hΓret hw ⟨hA,hB⟩
  have hZero:T.child n i₀ j₀=k₀:=actual_B13_pin_zero_child T n
  have hGphys₀:∀z∈𝔻,(V.W (n+1) k₀).Φ (G₀ z)=(V.W n i₀).Φ z:=by
    rw[←hZero]
    exact hGphys
  refine ⟨G₀,hGd,hGm,hGN,hGphys₀,hGgerm,hGLow,?_⟩
  intro i j
  let r:=T.q n-j.val
  have hr:r≤T.q n:=Nat.sub_le _ _
  have hrpos:0<r:=Nat.sub_pos_of_lt j.isLt
  have hIndex:b13PinIndex T n r=j:=b13_pin_reverse_exact T n j
  let θ:=if r=0 then R.β else (d:ℝ)^(T.p n*(T.q n-r))*R.α
  let σ:=fun t:ℝ=>if r=0 then t else (d:ℝ)^(T.p n*(T.q n-r))*(t/(d:ℝ)^(T.p n*T.q n))
  have hRay:∀ᶠ t in 𝓝[>] (0:ℝ),(V.W n i₀).Φ
      (((V.full n i₀).data.Dyn.G^[r]) (zraw t))=physicalStrip hd c (σ t,θ):=by
    filter_upwards[ht] with t ht'
    rw[←R.lift r hr hrpos.ne' t ht']
    exact R.ray r hr t ht'
  have hAngle:θ∈landingAngles d hd c ((criticalIter d c)^[j.val*T.p n] (T.cell (n+2)).y):=by
    have hA:=R.angle r hr
    rw[hIndex] at hA
    simpa only[θ, show (T.child n (b13PinZero T n) j).val=j.val*T.p n from Nat.add_zero _] using hA
  have hσ:Tendsto σ (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=R.sigma r hr
  have hDphys:∀z∈𝔻,(V.W n i₀).Φ (R.D z)=(V.W n i₀).Φ z:=by
    intro z hz
    change (V.W n i₀).σ ((V.W n i₀).p (R.D z))=(V.W n i₀).σ ((V.W n i₀).p z)
    rw[R.Ddeck _ hz]
  obtain ⟨J,J',G,Sshort,hJd,hJm,hJ0,hJ'd,hJ'm,hJ'0,hSd,hSm,hS0,hJS,hS,hForward,hJ,hJ',
    hGd',hGm',hGPhys,hSquare⟩:=
    actual_B13_retained_pin_square_kept_at_phase V n i j hGd hGm R.Ddiff R.Dmaps hret hRaw hGLow
      hDphys hGphys₀ hRay hAngle hσ
  have hParentLow:=actual_B13_parent_low_all_phases X R i j hSd hSm hS0 hJS hS hForward
  have hSheet:=actual_B13_retained_pin_hasSheet_of_parent_low X R i j hJm hJ'd hJ'0 hGd' hGm'
    hGLow hGPhys hSquare hParentLow
  have hNear:=actual_pin_square_zero_bound hGm R.Dmaps hJd hJm hJ0 hJ'd hJ'm hJ'0 hGd' hGm' hSquare
  let A:=V.W n i
  let L:=A.g j
  let γ:=fun t:ℝ=>J (R.D (zret t))
  let ζ:=L.T∘γ
  have hγ:∀ᶠ t in 𝓝[>] (0:ℝ),γ t∈𝔻:=hret.mono fun _ ht=>hJm (R.Dmaps ht)
  have hζ:∀ᶠ t in 𝓝[>] (0:ℝ),ζ t∈S (A.childH j):=hγ.mono fun _ ht=>L.maps ht
  have h0:(0:ℂ)∈𝔻:=by simp
  have hJ'Low:Tendsto (fun t=>J' (G₀ (zret t))) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have H:=((hJ'd.differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt.tendsto).comp hGLow
    rwa[hJ'0] at H
  have hLand:Tendsto (fun t=>G (L.T' (ζ t))) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply hJ'Low.congr'
    filter_upwards[hret,hγ] with t ht' hgt
    change J' (G₀ (zret t))=G (L.T' (L.T (γ t)))
    rw[L.left _ hgt]
    exact (hSquare ht').symm
  let θ':=(d:ℝ)^i.val*θ
  let σ':=fun t:ℝ=>(d:ℝ)^i.val*σ t
  have hσ':Tendsto σ' (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=
    (CanonicalFullContinuum.actual_positive_scale_lower_nhds (show 0<(d:ℝ)^i.val by positivity)).comp hσ
  have hAngle':θ'∈landingAngles d hd c ((criticalIter d c)^[(T.child n i j).val] (T.cell (n+2)).y):=by
    have H:=actual_direct_shifted_landing_ray (k:=i.val) hd hc.1 hAngle
    rw[←iterate_add_apply,Nat.add_comm i.val] at H
    exact H
  have hσpos:∀ᶠ t in 𝓝[>] (0:ℝ),0<σ t:=hσ.eventually self_mem_nhdsWithin
  have hPhys:∀ᶠ t in 𝓝[>] (0:ℝ),(V.W (n+1) (T.child n i j)).Φ (G (L.T' (ζ t)))=
      physicalStrip hd c (σ' t,θ'):=by
    filter_upwards[hret,hγ,hRaw,hRay,hσpos] with t ht' hgt hraw hray hpos
    change (V.W (n+1) (T.child n i j)).Φ (G (L.T' (L.T (γ t))))=_
    rw[L.left _ hgt,hGPhys _ hgt]
    change A.Φ (J (R.D (zret t)))=_
    rw[hForward _ (R.Dmaps ht'),hraw]
    exact (congrArg ((criticalIter d c)^[i.val]) hray).trans
      (physicalStrip_iterate hd hc.1 (q:=(σ t,θ)) hpos i.val)
  obtain ⟨u,ell,hPhase,hGerm⟩:=actual_B13_pin_exact_selected_germ X n i j hGd' hGm'
    hSheet hζ hLand hσ' hAngle' hPhys
  have hθ':θ'=(d:ℝ)^i.val*((d:ℝ)^(T.p n*j.val)*R.α):=by
    dsimp[θ',θ,r]
    rw[if_neg hrpos.ne',show T.q n-(T.q n-j.val)=j.val by have:=j.isLt;omega]
  rw[hθ'] at hPhase
  exact ⟨J,J',G,hJd,hJm,hJ0,hJ'd,hJ'm,hJ'0,hGd',hGm',by linarith [R.Dnear],hSheet,hGPhys,hSquare,u,ell,hPhase,hGerm⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
