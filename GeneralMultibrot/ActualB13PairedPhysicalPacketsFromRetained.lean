/- Simultaneous actual physical choices for BOTH shifted model
towers. Native strips are built first, one ordinary height fits
both providers and a fixed root radius, one hole coefficient fits
both terminal/geometry margins, and one stride exceeds every
actual physical threshold. The result is a pair of real physical
packets, not an assumed Side or metric comparison. -/
module
public import GeneralMultibrot.ActualB13PhysicalPacketFromSelectedPlans
public import GeneralMultibrot.ActualB13PairedHeightStrideSynchronization
@[expose] public section
noncomputable section
open Set Function Topology Metric Complex Real
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAB10
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualCircleEnergySeparation
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualRayReturnOrder (landingAngles)
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 13000000

theorem actual_paired_physical_packets_from_retained
    {d:ℕ}{hd:2≤d}{a b:ℂ}{bound:ℕ}{Ba Bb Hphys m H C Hlink C' Cx:ℝ}
    {Ta:Tower hd a bound Ba}{Tb:Tower hd b bound Bb}{ha:a∈RepellingInfinite d}{hb:b∈RepellingInfinite d}
    {Va:RetainedB8Tower Ta ha Hphys m H C}{Vb:RetainedB8Tower Tb hb Hphys m H C}
    {XA:RetainedB8Cross Va Hlink C' Cx}{XB:RetainedB8Cross Vb Hlink C' Cx}
    {EmaxA KshiftA EmaxB KshiftB:ℝ}{Aa Ab:ℕ→ℕ→ℝ}
    (Sa:StableRankTerminalFamily Va)(Sb:StableRankTerminalFamily Vb)
    (RA:∀n κ,CommonAngleNativeRankStage XA EmaxA KshiftA n (Aa n κ))
    (RB:∀n κ,CommonAngleNativeRankStage XB EmaxB KshiftB n (Ab n κ))
    (hKA:0≤KshiftA)(hKB:0≤KshiftB)
    (TA:∀n,CommonAngleNativeRankStage XA EmaxA KshiftA n (Sa.seedAngle n))
    (TB:∀n,CommonAngleNativeRankStage XB EmaxB KshiftB n (Sb.seedAngle n))
    (hPhase:∀n,phaseAngle (Sa.seedAngle n)=phaseAngle (Sb.seedAngle n))
    {δmA δmB R₀A R₀B γA γB:ℝ}
    (MA:Metrics Ta δmA R₀A γA)(MB:Metrics Tb δmB R₀B γB)
    (hBA:0<Ba)(hBB:0<Bb)(hδA:0<δmA)(hδB:0<δmB)(hRA:1<R₀A)(hRB:1<R₀B)(hγA:0<γA)(hγB:0<γB)
    (hm:0<m)(hH:0<H)(hC:0≤C)(hCx:0≤Cx)
    {Ls:ℝ}(hLs0:0≤Ls)(hLs:∀x:ℝ,‖deriv Real.smoothTransition x‖≤Ls)
    {ARoot:ℝ}(hRa:ARoot∈landingAngles d hd a (Ta.cell 1).y)
    (hRb:ARoot∈landingAngles d hd b (Tb.cell 1).y)
    {Rcap δ:ℝ}(hCap:1<Rcap)(hCapA:Rcap≤R₀A)(hCapB:Rcap≤R₀B)(hδ:0<δ)
    (hSibA:Pairwise (Disjoint on fun i:Fin (Ta.p 0)=>roundInside (Ta.K 0 i) (Ta.θ 0 i) Rcap))
    (hSibB:Pairwise (Disjoint on fun i:Fin (Tb.p 0)=>roundInside (Tb.K 0 i) (Tb.θ 0 i) Rcap))
    (hGreenA:∀i:Fin (Ta.p 0),∀z∈roundInside (Ta.K 0 i) (Ta.θ 0 i) Rcap,greenPotential d a z<δ)
    (hGreenB:∀i:Fin (Tb.p 0),∀z∈roundInside (Tb.K 0 i) (Tb.θ 0 i) Rcap,greenPotential d b z<δ):
    ∃(l:ℕ)(r Λ ya ye r₀ Rχ c₁:ℝ),
      1<r∧r≤Λ∧0<Rχ∧0<ya∧ya≤ye∧heightRadius ya=Rχ/Λ∧heightRadius ye=Rχ∧
        r₀≤heightRadius ya∧r₀≤heightRadius ye∧
      Nonempty (ActualRetainedPhysicalSideInput RA hKA Sa TA l r Λ δ ya ye r₀ Rχ c₁ ARoot Sa.seedAngle)∧
      Nonempty (ActualRetainedPhysicalSideInput RB hKB Sb TB l r Λ δ ya ye r₀ Rχ c₁ ARoot Sa.seedAngle):=by
  classical
  obtain ⟨NA⟩:=actual_native_strip_packet_from_retained Va XA hBA hm hH hC hCx hLs0 hLs hRa
  obtain ⟨NB⟩:=actual_native_strip_packet_from_retained Vb XB hBB hm hH hC hCx hLs0 hLs hRb
  obtain ⟨y1A,hy1A,hMidA⟩:=actual_physical_middle_plan_family RA hKA MA hBA hδA hRA hγA NA.hθ hLs0 hLs NA.Q
  obtain ⟨y1B,hy1B,hMidB⟩:=actual_physical_middle_plan_family RB hKB MB hBB hδB hRB hγB NB.hθ hLs0 hLs NB.Q
  obtain ⟨s,hs,hsA,hsB,hsθA,hsθB,hsCap⟩:=actual_paired_side_height_choice hy1A hy1B NA.hθ NB.hθ hCap
  let ya:=2*s
  let yO:=(5/2)*s
  let yI:=(9/2)*s
  let ye:=5*s
  let r:=heightRadius s
  let Λ:=heightRadius (3*s)
  let Rχ:=heightRadius ye
  let r₀:=heightRadius (s/2)
  obtain ⟨hya,hyaO,hyI,hyIE,hr,hΛ,hr₀,hLower,hYa,hO,hI,hRad,hCut⟩:=actual_side_height_margins s hs
  have hRχ:0<Rχ:=by dsimp[Rχ,heightRadius];positivity
  have hyae:ya≤ye:=by dsimp[ya,ye];linarith
  have h0a:r₀≤heightRadius ya:=by
    unfold heightRadius
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by dsimp[ya];linarith) Real.two_pi_pos.le)
  have h0e:r₀≤heightRadius ye:=by
    unfold heightRadius
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by dsimp[ye];linarith) Real.two_pi_pos.le)
  have hYOA:yO≤y1A:=by dsimp[yO];linarith
  have hYOB:yO≤y1B:=by dsimp[yO];linarith
  have hYOθA:yO≤NA.θ:=by dsimp[yO];linarith
  have hYOθB:yO≤NB.θ:=by dsimp[yO];linarith
  obtain ⟨LastA⟩:=actual_physical_last_plan RA hKA MA hBA hδA hRA hγA NA.hθ hya hyaO hYOθA hr hLs0 hLs NA.Q
  obtain ⟨LastB⟩:=actual_physical_last_plan RB hKB MB hBB hδB hRB hγB NB.hθ hya hyaO hYOθB hr hLs0 hLs NB.Q
  obtain ⟨c₁,hc₁,hCMA,hCMB,hSepA,hSepB,hIn⟩:=actual_paired_side_hole_coefficient
    LastA.hcMax LastB.hcMax hγA hγB (zero_lt_one.trans hr) (Rχ:=Rχ) (Λ:=Λ) (L:=Ls)
  have hCap':Rχ*r≤Rcap:=by rw[hRad];exact hsCap.le
  have hColA:Pairwise (Disjoint on fun i:Fin (Ta.p 0)=>roundInside (Ta.K 0 i) (Ta.θ 0 i) (Rχ*r)):=
    fun i j hne=>(hSibA hne).mono (round_radius_mono hCap') (round_radius_mono hCap')
  have hColB:Pairwise (Disjoint on fun i:Fin (Tb.p 0)=>roundInside (Tb.K 0 i) (Tb.θ 0 i) (Rχ*r)):=
    fun i j hne=>(hSibB hne).mono (round_radius_mono hCap') (round_radius_mono hCap')
  obtain ⟨lGA,hlGA,hGeomA⟩:=actual_calibrated_geometry_packet_family Ta MA ha hδA hγA hr hΛ hr₀ hLower
    (hCap'.trans hCapA) hColA hLs0 hLs hc₁ hSepA hIn
  obtain ⟨lGB,hlGB,hGeomB⟩:=actual_calibrated_geometry_packet_family Tb MB hb hδB hγB hr hΛ hr₀ hLower
    (hCap'.trans hCapB) hColB hLs0 hLs hc₁ hSepB hIn
  obtain ⟨lMA,hlMA,hPlanA⟩:=hMidA ya yO yI ye hya hyaO hyI hyIE hYOA hsA
  obtain ⟨lMB,hlMB,hPlanB⟩:=hMidB ya yO yI ye hya hyaO hyI hyIE hYOB hsB
  obtain ⟨l,hl,hLGA,hLGB,hLMA,hLMB⟩:=actual_paired_side_stride_choice lGA lGB lMA lMB
  obtain ⟨GA⟩:=hGeomA l hLGA
  obtain ⟨GB⟩:=hGeomB l hLGB
  obtain ⟨MidA⟩:=hPlanA l hLMA
  obtain ⟨MidB⟩:=hPlanB l hLMB
  have hTrueB:∀n,Sa.seedAngle n∈landingAngles d hd b (Tb.cell (n+2)).y:=by
    intro n
    change Filter.Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) b (phaseAngle (Sa.seedAngle n))) _ _
    rw[hPhase]
    exact Sb.seedLand n
  have hPA:=actual_physical_packet_from_selected_plans RA hKA Sa TA NA MA hBA hl hδ GA MidA LastA
    hr hΛ hRχ hya hyae hsθA hYa.symm rfl h0a h0e hO.le (by simpa only [yI, div_eq_mul_inv, one_mul] using hI) hLower hc₁ hCMA
    (fun i z hz=>hGreenA i z (round_radius_mono hCap' hz)) Sa.seedAngle Sa.seedLand
  have hPB:=actual_physical_packet_from_selected_plans RB hKB Sb TB NB MB hBB hl hδ GB MidB LastB
    hr hΛ hRχ hya hyae hsθB hYa.symm rfl h0a h0e hO.le (by simpa only [yI, div_eq_mul_inv, one_mul] using hI) hLower hc₁ hCMB
    (fun i z hz=>hGreenB i z (round_radius_mono hCap' hz)) Sa.seedAngle hTrueB
  exact ⟨l,r,Λ,ya,ye,r₀,Rχ,c₁,hr,hΛ,hRχ,hya,hyae,hYa.symm,rfl,h0a,h0e,hPA,hPB⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
