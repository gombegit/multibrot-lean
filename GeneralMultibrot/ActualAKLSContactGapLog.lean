/- Exact globally continuous physical slit-gap log, calibrated
on the true connected local gap to the UNIQUE bounded fundamental
quotient representative. Thus disconnected child traces inherit
one branch choice from the actual full punctured sector. -/
module
public import GeneralMultibrot.ActualAKLSPhaseLogAlignment
public import GeneralMultibrot.ActualAKLSContactGapAssignment

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualSectorSimplyConnected GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualAKLSHomotheticLogLift GeneralMultibrot.ActualAKLSContactQuotientGeometry
open GeneralMultibrot.ActualAKLSPhysicalQuotientRep GeneralMultibrot.ActualAKLSContactGapAssignment
open GeneralMultibrot.ActualAKLSPhaseLogAlignment GeneralMultibrot.ActualAKLSLogCollarCalibration
namespace GeneralMultibrot.ActualAKLSContactGapLog
set_option maxHeartbeats 4500000

theorem actual_calibrated_gap_log {d:ℕ}{hd:2≤d}{a x:ℂ}{n q:ℕ}{C:ContactCoordinate d hd a x n}
    (D:ContactFan C q)(hn:0<n)(ha:a∈multibrotSet d)(hx:x∈filledJuliaSet d a)
    {A B:ℝ}(hG:NextGap (landingAngles d hd a x) A B)(hB1:B<A+1)
    {i:ℕ}(hi:i<q)(hA:(D.R i).angle=A):
    ∃L:ℂ→ℂ,ContinuousOn L (gapSector hd a x A B)∧
      (∀z∈gapSector hd a x A B,exp (L z)=C.ψ z)∧
      ∃δ>0,δ≤C.R∧∀z∈gapSector hd a x A B∩ball x δ,
        quotient C.v (L z)=D.rep z∧quotient C.v (L z)∈band D.F i:=by
  let U:=gapSector hd a x A B
  have hAB:=hG.2.2.1
  have hAL:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>]0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.1
  have hBL:Tendsto (fun t=>physicalStrip hd a (t,B)) (𝓝[>]0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hG.2.1
  have hPair:=dynamical_ray_pair_two_components hd ha hAB hB1 hAL hBL
  have hUo:IsOpen U:=hPair.1
  have hExt:exteriorSector hd a A B⊆U:=hPair.2.2.2.2.1
  have hMid:physicalStrip hd a (1,(A+B)/2)∈U:=hExt
    ⟨(1,(A+B)/2),⟨one_pos,by constructor <;> linarith⟩,rfl⟩
  have hUs:IsSimplyConnected U:=actual_ray_pair_sector_simplyConnected hd ha hAL hBL
    (connectedComponentIn_subset _ _ hMid)
  obtain ⟨L,hLc,hLE⟩:=actual_slit_coordinate_log hUo hUs ⟨_,hMid⟩
    C.ψ.continuous.continuousOn (fun z hz he=>D.gap_not_vertex ha hG hB1 hz (C.ψ.injective (he.trans C.ψ0.symm)))
  obtain ⟨δ,hδ,S,hS,hSc,hCover⟩:=actual_sector_local_approach hd ha hAB hB1 hAL hBL C.Rpos
  have hSn:S.Nonempty:=by
    obtain ⟨⟨z,l,hz,hzs,_,_⟩,_⟩:=(D.R i).sample_both hn ha hx hδ (sub_pos.2 hAB) isOpen_univ
      (subset_univ _)
    rw [hA,add_sub_cancel] at hzs
    exact ⟨z,hCover ⟨hExt hzs,ball_subset_ball (min_le_left _ _) hz⟩⟩
  have hPc:ContinuousOn D.rep S:=(D.gap_rep_cont hn ha hG hB1).mono hS
  let Q:ℂ→ℂ:=fun z=>quotient C.v (L z)
  have hQc:ContinuousOn Q S:=(quotient_continuous C.v).continuousOn.comp (hLc.mono (hS.trans inter_subset_left)) (mapsTo_univ _ _)
  have hQ0(z:ℂ)(hz:z∈S):Q z≠0:=exp_ne_zero _
  have hP0(z:ℂ)(hz:z∈S):D.rep z≠0:=by
    obtain ⟨_,l,_,hq⟩:=representative_has (D.gap_rep_domain hn ha hG hB1 (hS hz))
    rw [show D.rep z=quotient C.v l from hq.symm]
    exact exp_ne_zero _
  have hDeck(z:ℂ)(hz:z∈S):∃m:ℤ,D.rep z=transverse C.v^m*Q z:=by
    obtain ⟨_,l,hl,hq⟩:=representative_has (D.gap_rep_domain hn ha hG hB1 (hS hz))
    obtain ⟨m,hm⟩:=exp_eq_exp_iff_exists_int.1 (hl.trans (hLE z (hS hz).1).symm)
    change l=L z+(m:ℂ)*angularDeck at hm
    refine ⟨m,?_⟩
    rw [hm,quotient_int_add,mul_comm] at hq
    change transverse C.v^m*Q z=D.rep z at hq
    exact hq.symm
  have ht:=transverse_norm_lt_one C.vpos
  obtain ⟨m,hm⟩:=actual_constant_scale_on_connected_gap ht.1 ht.2 hSc hSn hPc hQc hP0 hQ0 hDeck
  let L'(z:ℂ):ℂ:=L z+(m:ℂ)*angularDeck
  have hL'c:ContinuousOn L' U:=hLc.add continuousOn_const
  have hL'E(z:ℂ)(hz:z∈U):exp (L' z)=C.ψ z:=by dsimp [L'];rw [exp_add,exp_int_deck,mul_one,hLE _ hz]
  have hL'Q(z:ℂ)(hz:z∈S):quotient C.v (L' z)=D.rep z:=by
    dsimp [L'];rw [quotient_int_add,mul_comm]
    exact (hm z hz).symm
  obtain ⟨ε,hε,hBand⟩:=D.actual_positive_gap_band hn ha hx hG hB1 hi hA
  let b:=min C.R (min δ ε)
  have hb:0<b:=lt_min C.Rpos (lt_min hδ hε)
  refine ⟨L',hL'c,hL'E,b,hb,min_le_left _ _,?_⟩
  intro z hz
  have hzS:z∈S:=hCover ⟨hz.1,ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz.2⟩
  have hzBand:D.rep z∈band D.F i:=hBand ⟨hz.1,ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz.2⟩
  refine ⟨hL'Q z hzS,?_⟩
  rw [hL'Q z hzS];exact hzBand

end GeneralMultibrot.ActualAKLSContactGapLog
