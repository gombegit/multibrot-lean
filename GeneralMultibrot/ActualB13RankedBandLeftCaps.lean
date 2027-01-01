/- Complete simultaneous d-channel lift in ONE prechosen physical
full value-band sheet. The rank tips have a single actual disk
coordinate and a uniform deck-displacement bound. Reconstructed
extension; fresh checking required. -/
module
public import GeneralMultibrot.ActualB13RawRankCensus
public import GeneralMultibrot.ActualRawBandCalibratedInverse
public import GeneralMultibrot.ActualBasedDeckTurnBound
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualOrbitPortraitUnlink (physicalStrip_eq_angle_ray)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3600000
local notation "𝔻" => ball (0:ℂ) 1

structure RankedBandLeftCaps {d n:ℕ} {hd:2≤d}{c a:ℂ}{α β H:ℝ}{Q W:Set ℂ}
    (C:RawRankCensus hd c n a α β H Q W)
    {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    (R G:ℂ→ℂ)(zret:ℝ×ℝ→ℂ)(m B:ℝ) where
  j:Fin d→ℤ
  jBounds:∀i,-(d:ℤ)≤j i∧j i≤0
  v:Fin d→ℂ
  vExact:∀i,v i=G (L.T' (L.T 0+j i))
  vMem:∀i,v i∈𝔻
  vNear:∀i,dd 0 (v i)≤2*B+π*(d:ℝ)/m
  vPhysical:∀i,R (v i)=C.v i
  vLim:∀i,Tendsto (fun t:ℝ=>zret (C.Uall i,t)) (𝓝[>]0) (𝓝 (v i))
  bandBack:∀i,∀z∈Icc α β×ˢIoo (0:ℝ) 1,
    G (L.T' (L.T (zret z)+j i))=
      zret ((z.1+C.k i)/(d:ℝ)^n,z.2/(d:ℝ)^n)

theorem actual_simultaneous_ranked_left_caps {d n:ℕ}(hd:2≤d){c a:ℂ}
    (hc:c∈multibrotSet d){α β H:ℝ}{W Q U:Set ℂ}
    (C:RawRankCensus hd c n a α β H Q W)
    (hQ:IsCompact Q)(hQG:Q⊆filledJuliaSet d c)
    (A:RingCoordinates U Q)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (hαβ:α < β)(hβ1:β < α+1)
    (hαfix:(phaseAngle α)^(d^n)=phaseAngle α)
    (hα:α∈landingAngles d hd c a)(hβ:β∈landingAngles d hd c a)(ha:a∈Q)
    {V:ℝ×ℝ→ℂ}(hVc:ContinuousOn V (Icc α β×ˢIoo 0 1))
    (hVm:MapsTo V (Icc α β×ˢIoo 0 1) (S A.h))
    (hVP:∀z∈Icc α β×ˢIoo 0 1,A.P (V z)=physicalStrip hd c (z.2,z.1))
    {p P:ℂ→ℂ}{h:ℝ}(L:ActualLiftedEnd p P h)
    {J R G:ℂ→ℂ}
    (hJd:DifferentiableOn ℂ J (S A.h))(hJm:MapsTo J (S A.h) (S h))
    (hJp:∀z∈S A.h,J (z+1)=J z+1)
    (hJP:∀z∈S A.h,R (L.T' (J z))=A.P z)
    (hRd:DifferentiableOn ℂ R 𝔻)(hRreg:∀z∈𝔻,deriv R z≠0)
    (hGd:DifferentiableOn ℂ G 𝔻)(hGm:MapsTo G 𝔻 𝔻)(hG0:G 0=0)
    (hBack:∀z∈𝔻,(criticalIter d c)^[n] (R (G z))=R z)
    (hRef:Tendsto (fun t:ℝ=>L.T' (J (V (α,t)))) (𝓝[>]0) (𝓝 0))
    {ε:ℝ}(hε:0 < ε)(hεh:ε≤A.h){T:ℂ→ℂ}
    (hTd:DifferentiableOn ℂ T (S ε))(hTm:MapsTo T (S ε) (S A.h))
    (hTe:∀z∈S ε,A.P (T z)=((criticalIter d c)^[n]) (A.P z))
    (hTp:∀z∈S ε,T (z+1)=T z+(d:ℂ))
    {μ:ℝ→ℝ}(hμm:StrictMono μ)(hμp:∀x,μ (x+1)=μ x+(d:ℝ))
    (hLim:∀x:ℝ,Tendsto T (𝓝[S A.h] (x:ℂ)) (𝓝[S A.h] (μ x:ℂ)))
    {m B:ℝ}(hm:0 < m)(hmh:m≤h){w:ℂ}(hw:w∈S h)
    (hwi:w.im=h/2)(hNear:dd 0 (L.T' w)≤B):
    Nonempty (RankedBandLeftCaps C L R G (fun z=>L.T' (J (V z))) m B):=by
  classical
  let D:ℝ:=(d:ℝ)^n
  let S₀:=Icc α β×ˢIoo (0:ℝ) 1
  let zret:=fun z:ℝ×ℝ=>L.T' (J (V z))
  have hD:0 < D:=by dsimp[D];positivity
  have hDm:1≤D:=one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hvQ:∀i:Fin d,C.v i∈Q:=fun i=>(show C.v i∈{z|z∈Q∧(criticalIter d c)^[n] z=a} from C.vFiber ▸ mem_range_self i).1
  have hCal:∀i:Fin d,∃j:ℤ,-(d:ℤ)≤j∧j≤0∧
      ∀z∈S₀,G (L.T' (J (V z)+j))=
        zret ((z.1+C.k i)/D,z.2/D):=fun i=>
    actual_raw_band_calibrated_full_inverse hd hc hQ hQG A RA hαβ hβ1
      (C.left i) (C.right i) (C.bounds i).1 (C.bounds i).2.2 hαfix hα hβ ha
      (C.vLand i) (hvQ i) hVc hVm hVP L hJd hJm hJp hJP hRd hRreg hGd hGm hG0
      hBack hRef hε hεh hTd hTm hTe hTp hμm hμp hLim
  choose j hj hj0 hCal using hCal
  let v:=fun i:Fin d=>G (L.T' (L.T 0+j i))
  have h0:(0:ℂ)∈𝔻:=by simp
  have hvMem:∀i,v i∈𝔻:=fun i=>hGm (L.maps' (add_mem (L.maps h0) _))
  have hRetP:∀z∈S₀,R (zret z)=physicalStrip hd c (z.2,z.1):=fun z hz=>
    (hJP _ (hVm hz)).trans (hVP _ hz)
  have hvLim:∀i:Fin d,Tendsto (fun t:ℝ=>zret (C.Uall i,t)) (𝓝[>]0) (𝓝 (v i)):=by
    intro i
    let P₀:=fun z:ℂ=>G (L.T' (L.T z+j i))
    have hPm:MapsTo P₀ 𝔻 𝔻:=fun z hz=>hGm (L.maps' (add_mem (L.maps hz) _))
    have hPd:DifferentiableOn ℂ P₀ 𝔻:=hGd.comp
      (L.diff'.comp (L.diff.add_const _) (fun z hz=>add_mem (L.maps hz) _))
      (fun z hz=>L.maps' (add_mem (L.maps hz) _))
    have hT:=((hPd.differentiableAt (isOpen_ball.mem_nhds h0)).continuousAt.tendsto.comp hRef)
    have hScale:Tendsto (fun s:ℝ=>D*s) (𝓝[>]0) (𝓝[>]0):=by
      convert (actual_tendsto_positive_rescale (inv_pos.mpr hD)) using 1
      funext s
      rw[div_inv_eq_mul,mul_comm]
    have hU:(α+(C.k i:ℝ))/D=C.Uall i:=by
      apply (div_eq_iff hD.ne').2
      rw[mul_comm]
      exact (C.left i).symm
    refine (hT.comp hScale).congr' ?_
    filter_upwards[hScale.eventually (Ioo_mem_nhdsGT one_pos)] with t ht
    have hz:(α,D*t)∈S₀:=⟨left_mem_Icc.2 hαβ.le,ht⟩
    change P₀ (zret (α,D*t))=zret (C.Uall i,t)
    dsimp[P₀,zret] at ⊢
    rw[L.right _ (hJm (hVm hz)),hCal i _ hz]
    congr 1
    rw[hU,show D*t/D=t by field_simp]
  have hvP:∀i:Fin d,R (v i)=C.v i:=by
    intro i
    have H:=((hRd.differentiableAt (isOpen_ball.mem_nhds (hvMem i))).continuousAt.tendsto.comp (hvLim i))
    have H':Tendsto (fun t:ℝ=>physicalStrip hd c (t,C.Uall i)) (𝓝[>]0) (𝓝 (C.v i)):=by
      simp only[physicalStrip_eq_angle_ray]
      exact C.vLand i
    exact tendsto_nhds_unique (H.congr' ((show ∀ᶠ t:ℝ in 𝓝[>]0,t∈Ioo 0 1 from Ioo_mem_nhdsGT one_pos).mono
      fun t ht=>hRetP _ ⟨⟨(C.bounds i).1,(C.bounds i).2.1.le.trans (C.bounds i).2.2⟩,ht⟩)) H'
  refine ⟨⟨j,fun i=>⟨hj i,hj0 i⟩,v,fun _=>rfl,hvMem,?_,hvP,hvLim,?_⟩⟩
  · intro i
    have H:=actual_based_deck_inverse_shift_bound hm hmh L hw hwi hNear hGd hGm hG0 (j i)
    have hjd:|(j i:ℝ)|≤d:=by
      rw[abs_of_nonpos (by exact_mod_cast hj0 i)]
      have H:(-(d:ℝ))≤(j i:ℝ):=by exact_mod_cast hj i
      linarith
    exact H.trans (by gcongr)
  · intro i z hz
    change G (L.T' (L.T (zret z)+j i))=_
    rw[show L.T (zret z)=J (V z) from L.right _ (hJm (hVm hz))]
    exact hCal i z hz

end GeneralMultibrot.ActualNormalizedFilledEnd
