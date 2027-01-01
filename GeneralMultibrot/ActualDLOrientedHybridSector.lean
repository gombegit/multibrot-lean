/- Select the actual oriented side of a marked model sector by
one genuine interior ray landing at a different point of the old
little filled set. Both endpoints and the interior witness are
matched by actual hybrid global phase labels. -/
module
public import GeneralMultibrot.ActualHybridSectorCorrespondence
public import GeneralMultibrot.ActualHybridSideNoncollapseConverse
public import GeneralMultibrot.ActualDLBetaAngularWindow
public import GeneralMultibrot.ActualDLHybridOrderedRepresentatives
public import GeneralMultibrot.ActualDLMaximalPruning
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLBetaAngularWindow
open GeneralMultibrot.ActualHybridSectorCorrespondence GeneralMultibrot.ActualHybridSideNoncollapseConverse
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualInverseSectorExact
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualFixedSectorComplements
namespace GeneralMultibrot.ActualDLOrientedHybridSector
set_option maxHeartbeats 1400000

/-- For a true third landed ray with angular position in the
specified open sector, its distinct endpoint really lies in that
sector. -/
theorem actual_interior_ray_vertex_in_sector {d:ℕ}{hd:2≤d}{c:ℂ}(hc:c∈multibrotSet d)
    (R:RaySector hd c){v:ℂ}{s:ℝ}(hne:R.x≠v)
    (hs:s∈landingAngles d hd c v)(hsI:s∈Ioo R.A R.B):
    v∈R.reg:=by
  have hA:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hB:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Bl
  have hPos:0<greenPotential d c (physicalStrip hd c (1,s)):=by rw[physicalStrip_green hd hc one_pos];norm_num
  have hSample:physicalStrip hd c (1,s)∈R.reg:=
    (exterior_mem_sector_iff hd hc R.AB R.B1 hA hB hPos).2 ⟨(1,s),⟨one_pos,hsI⟩,rfl⟩
  have hWhole:=actual_distinct_ray_whole_in_sector hd hc hne R.Al R.Bl hs
    ⟨physicalStrip hd c (1,s),⟨1,by norm_num,by simp[completedRay,extendLanding]⟩,hSample⟩
  exact hWhole ⟨0,le_rfl,by simp[completedRay,extendLanding]⟩

/-- The oriented model material side corresponds EXACTLY to the
oriented source material side, once one true interior witness
selects the alternative. The impossible empty-source-side case
is excluded by distinct actual intrinsic ray directions. -/
theorem actual_oriented_hybrid_sector_material {d:ℕ}{hd:2≤d}
    {c a:ℂ}(hc:c∈multibrotSet d)(ha:a∈multibrotSet d)
    {K V:Set ℂ}(hK:IsCompact K)(hKG:K⊆filledJuliaSet d c)(hVo:IsOpen V)(hKV:K⊆V)
    {J:ℂ→ℂ}(hJc:ContinuousOn J V)(hJi:InjOn J V)
    (hOpen:∀O:Set ℂ,IsOpen O→O⊆V→IsOpen (J '' O))
    (hImg:J ''K=filledJuliaSet d a)
    (R:RaySector hd c)(S:RaySector hd a)(hx:R.x∈K)(hJx:J R.x=S.x)
    (hAL:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,R.A)))) (𝓝[>] 0) (𝓝 (phaseAngle S.A)))
    (hBL:Tendsto (fun t=>globalPhi d hd a (J (physicalStrip hd c (t,R.B)))) (𝓝[>] 0) (𝓝 (phaseAngle S.B)))
    {v:ℂ}(hv:v∈K)(hne:R.x≠v){u w:ℝ}
    (hu:u∈landingAngles d hd c v)(huI:u∈Ioo R.A R.B)
    (hw:w∈landingAngles d hd a (J v))(hwI:w∈Ioo S.A S.B):
    J ''(K∩R.reg)=filledJuliaSet d a∩S.reg ∧
      J ''(K∩R.opp.reg)=filledJuliaSet d a∩S.opp.reg:=by
  have hRA:Tendsto (fun t=>physicalStrip hd c (t,R.A)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Al
  have hRB:Tendsto (fun t=>physicalStrip hd c (t,R.B)) (𝓝[>] 0) (𝓝 R.x):=by simp only[physicalStrip_eq_angle_ray];exact R.Bl
  have hSA:Tendsto (fun t=>physicalStrip hd a (t,S.A)) (𝓝[>] 0) (𝓝 (J R.x)):=by rw[hJx];simp only[physicalStrip_eq_angle_ray];exact S.Al
  have hSB:Tendsto (fun t=>physicalStrip hd a (t,S.B)) (𝓝[>] 0) (𝓝 (J R.x)):=by rw[hJx];simp only[physicalStrip_eq_angle_ray];exact S.Bl
  have hMat:=actual_distinct_intrinsic_phases_two_sides hd hc ha R.AB R.B1 hRA hRB hK hx hKG hVo hKV hJc hJi hOpen hImg
    (norm_phaseAngle _) (norm_phaseAngle _) (phaseAngle_ne_of_strict_turn S.AB S.B1) hAL hBL
  have hCorr:=actual_hybrid_sector_correspondence hd hc ha R.AB R.B1 S.AB S.B1 hRA hRB hK hx hKG hVo hKV
    hJc hJi hOpen hImg hSA hSB hAL hBL hMat
  have hU:v∈R.reg:=actual_interior_ray_vertex_in_sector hc R hne hu huI
  have hJne:S.x≠J v:=fun he=>hne (hJi (hKV hx) (hKV hv) (hJx.trans he))
  have hT:J v∈S.reg:=actual_interior_ray_vertex_in_sector ha S hJne hw hwI
  have heR:R.opp.reg=outside hd c R.x R.A R.B:=opposite_sector_eq hd c R.x R.A R.B
  have heS:S.opp.reg=outside hd a S.x S.A S.B:=opposite_sector_eq hd a S.x S.A S.B
  change (J ''(K∩R.reg)=filledJuliaSet d a∩inside hd a (J R.x) S.A S.B∧
    J ''(K∩outside hd c R.x R.A R.B)=filledJuliaSet d a∩outside hd a (J R.x) S.A S.B)∨
    (J ''(K∩R.reg)=filledJuliaSet d a∩outside hd a (J R.x) S.A S.B∧
      J ''(K∩outside hd c R.x R.A R.B)=filledJuliaSet d a∩inside hd a (J R.x) S.A S.B) at hCorr
  rw[hJx,←heR,←heS] at hCorr
  rcases hCorr with hh|hh
  · exact hh
  · have hz:J v∈S.opp.reg:=by
      have hz':J v∈J ''(K∩R.reg):=mem_image_of_mem _ ⟨hv,hU⟩
      rw[hh.1] at hz';exact hz'.2
    exact False.elim ((show J v∈(closure S.reg)ᶜ from S.opp_eq ha ▸ hz) (subset_closure hT))

end GeneralMultibrot.ActualDLOrientedHybridSector
