/- A vector zero of the SAME actual moved projector has the required
high comparison identity by applying the idempotence theorem to its
own true hybrid chart twice. The inverse convergence follows from the
literal affine normalization and uniform displacement of D. -/
module
public import GeneralMultibrot.ActualPrimitiveCommonDiagonalFormulaJoint
public import GeneralMultibrot.ActualPrimitiveMovingLabelIdempotenceHigh
public import GeneralMultibrot.ActualPrimitiveMovingFilledImageUpper
@[expose] public section
noncomputable section
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open Set Filter Topology Metric Complex Function MeasureTheory
open GeneralMultibrot NoWanderingDomains GeneralMultibrot.RigidityGlobalTransfer
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveCanonicalBoundaryChartAfterFiniteLimits
open GeneralMultibrot.ActualPrimitiveCommonMovedBoundaryFamily
open GeneralMultibrot.ActualPrimitiveCommonDiagonalFormulaJoint
open GeneralMultibrot.ActualPrimitiveMovingLabelIdempotenceHigh
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveExteriorMating
open GeneralMultibrot.ActualPrimitiveMovingPositiveCollarRoom
open GeneralMultibrot.ActualPrimitiveMovingFilledImageUpper
namespace GeneralMultibrot.ActualPrimitiveMovedFixedDiagonalHigh
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_moved_fixed_diagonal_high
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    {X:Set ℂ}{q₀:Tan d X}{S:CanonicalBoundaryChart d y H X q₀}
    {labels:ℕ→ℂ}(hl:∀j,labels j∈multibrotSet d)(hll:Tendsto labels atTop (𝓝 y))
    (M:CommonMovedFamily hd S labels)
    {q:ℕ→Tan d (cap d y H S.s)}
    (hq:∀j,q j∈ball (tanRestrict S.sub q₀) M.r)
    (hqLim:Tendsto q atTop (𝓝 (tanRestrict S.sub q₀)))
    (hFixed:∀j,M.g j (q j)=tanRestrict S.P.sub (q j)):
    ∀ᶠ j in atTop,∀z,S.c/(d:ℝ)<greenPotential d (labels j) z→
      S.P.Φ (q j) (H (cross d hd (labels j) y z))=
        M.u (j,q j)*(M.D (j,q j) (M.R j z)-M.D (j,q j) (M.R j 0)):=by
  choose J γ L hJ hJ0 hFormula hAE hEq hL hHol using fun j=>M.data j (q j) (hq j)
  have hJR:∀z,Joint (fun j=>⇑(J j)) M.G z:=by
    intro z
    apply (actual_common_diagonal_formula_joint M hqLim z).congr'
    exact Eventually.of_forall (fun w=>(hFormula w.1 w.2).symm)
  have hJI:∀z,Joint (fun j=>⇑((J j).symm)) M.G.symm z:=by
    intro z
    let l:Filter (ℕ × ℂ):=atTop×ˢ𝓝 z
    let idx:ℕ × ℂ→ℕ × Tan d (cap d y H S.s):=fun w=>(w.1,q w.1)
    have hIdx:Tendsto idx l (atTop×ˢ𝓝 (tanRestrict S.sub q₀)):=
      tendsto_fst.prodMk (hqLim.comp tendsto_fst)
    have hU:Tendsto (fun w=>M.u (idx w)) l (𝓝 1):=M.uLim.comp hIdx
    have hD0:Tendsto (fun w=>M.D (idx w) (M.R w.1 0)) l (𝓝 0):=by
      have hR0: Tendsto (fun w=>M.R w.1 0) l (𝓝 0):=by
        have hh:=(M.RJ 0).pt
        rw [M.G0] at hh
        exact hh.comp tendsto_fst
      have hE:Tendsto (fun w=>M.D (idx w) (M.R w.1 0)-M.R w.1 0) l (𝓝 0):=by
        rw[Metric.tendsto_nhds]
        intro ε hε
        filter_upwards[hIdx.eventually (M.Dsmall ε hε)] with w hw
        simpa[dist_zero_right,dist_eq_norm] using hw (M.R w.1 0)
      simpa[sub_add_cancel,zero_add] using hE.add hR0
    let Z:ℕ × ℂ→ℂ:=fun w=>w.2/M.u (idx w)+M.D (idx w) (M.R w.1 0)
    have hZ:Tendsto Z l (𝓝 z):=by
      simpa[Z,div_one,add_zero] using (tendsto_snd.div hU (one_ne_zero: (1:ℂ)≠0)).add hD0
    let W:ℕ × ℂ→ℂ:=fun w=>(M.D (idx w)).symm (Z w)
    have hW:Tendsto W l (𝓝 z):=by
      have hE:Tendsto (fun w=>W w-Z w) l (𝓝 0):=by
        rw[Metric.tendsto_nhds]
        intro ε hε
        filter_upwards[hIdx.eventually (M.Dsmall ε hε)] with w hw
        have he:=hw (W w)
        change dist (M.D (idx w) ((M.D (idx w)).symm (Z w))) (W w)<ε at he
        rw[(M.D (idx w)).apply_symm_apply,dist_comm] at he
        simpa[dist_zero_right,dist_eq_norm] using he
      simpa[sub_add_cancel] using hE.add hZ
    have hR: Tendsto (fun w=>(M.R w.1).symm (W w)) l (𝓝 (M.G.symm z)):=
      (M.RI z).at tendsto_fst hW
    apply hR.congr'
    filter_upwards[hU.eventually_ne (one_ne_zero:(1:ℂ)≠0)] with w hw
    apply (J w.1).injective
    rw[(J w.1).apply_symm_apply,hFormula,(M.R w.1).apply_symm_apply]
    change M.u (idx w)*(M.D (idx w) ((M.D (idx w)).symm (Z w))-M.D (idx w) (M.R w.1 0))=w.2
    rw[(M.D (idx w)).apply_symm_apply]
    dsimp[Z]
    field_simp
    <;> ring
  have hFill:=actual_equal_filled_image_from_exterior M.G H M.GExt
  have hqP:∀j,q j∈ball (tanRestrict S.sub q₀) S.P.ε:=fun j=>M.room (hq j)
  obtain ⟨_,hΦJ,_,_,_⟩:=S.P.seq q hqP hqLim
  have hC₀:∀j z,J j z∈cap d y H S.e→
      fn (M.g j (q j)) (J j z)=J j (criticalIter d (labels j) z):=by
    intro j z hz
    rw[hEq j (subset_closure hz)]
    change J j (criticalIter d (labels j) ((J j).symm (J j z))) = _
    rw [(J j).symm_apply_apply]
  have hC₁:∀j z,J j z∈cap d y H S.e→
      fn (q j) (J j z)=J j (criticalIter d (labels j) z):=by
    intro j z hz
    rw[←fn_tanRestrict_eq S.P.sub (q j) (subset_closure hz),←hFixed j]
    exact hC₀ j z hz
  let t:ℝ:=(S.c/(d:ℝ)+S.e)/2
  have hct:S.c/(d:ℝ)<t:=by dsimp[t];linarith[S.cde]
  have hte:t<S.e:=by dsimp[t];linarith[S.cde]
  have htb:t<S.b:=hte.trans (S.eh.trans S.hB)
  have hAll:=actual_moving_label_idempotence_high hd hy hl hll hH hH0
    S.aPos S.lower S.aCd S.bC hct hte htb S.P.sub (S.base.mono subset_closure)
    (fun j=>S.P.Φqc _ (hqP j)) hJ hJ hJ0 hJ0 hAE hAE hJR hJR hJI hFill hFill
    M.GExt M.GExt hΦJ (fun j z hz=>(S.P.matching _ (hqP j) z hz).2.1)
    (fun j=>S.P.Φeq _ (hqP j)) S.low S.plateau S.high hL hHol hC₀ hC₁
  filter_upwards[hAll] with j hj z hz
  rw[←hL j z hz,hj.2.1 z hz,hFormula]
end GeneralMultibrot.ActualPrimitiveMovedFixedDiagonalHigh
