/- Actual single landed dynamical-ray slit, including connected local
approach at the endpoint and its physically calibrated logarithmic
coordinate on the unique quotient band of a one-ray complete fan. -/
module
public import GeneralMultibrot.ActualAKLSContactGapLog
public import GeneralMultibrot.SingleRayApproach

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualSectorSimplyConnected GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualAKLSPhysicalAccessContour GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSContactGapAssignment GeneralMultibrot.ActualAKLSContactQuotientGeometry
open GeneralMultibrot.ActualAKLSContactRepDomain GeneralMultibrot.ActualAKLSPhysicalQuotientRep GeneralMultibrot.ActualAKLSContactContourNesting
open GeneralMultibrot.ActualAKLSPhaseLogAlignment GeneralMultibrot.ActualAKLSLogCollarCalibration
open GeneralMultibrot.SingleRayApproach GeneralMultibrot.PrimitiveExteriorSeparation
namespace GeneralMultibrot.ActualAKLSSingleRaySlit
set_option maxHeartbeats 5000000

/-- A single actual closed ray gives an unbroken simply connected
slit, not the degenerate two-ray-sector construction. -/
theorem actual_single_ray_slit_domain {d:ℕ}(hd:2≤d){a x:ℂ}(ha:a∈multibrotSet d)
    {A:ℝ}(hA:A∈landingAngles d hd a x):
    let U:=(actualClosedRay hd a A x)ᶜ
    IsOpen U∧IsConnected U∧IsSimplyConnected U∧exteriorSector hd a A (A+1)⊆U:=by
  let G:=actualClosedRay hd a A x
  let U:=Gᶜ
  let E:=exteriorSector hd a A (A+1)
  have hLand:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>]0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hLine:CutTopology.Line (filledJuliaSet d a) G x:=by
    simpa only [G,union_self] using actual_closed_pair_line hd ha hLand hLand
  have hEU:E⊆U:=by
    rintro _ ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩ hG
    obtain ⟨j,hj⟩:=(mem_completedRay_iff_angle hd ha ht hLand).1 hG
    exact no_integer_turn hθ.1 hθ.2 j hj
  let w:=physicalStrip hd a (1,A+1/2)
  have hwE:w∈E:=⟨(1,A+1/2),⟨one_pos,by constructor<;>linarith⟩,rfl⟩
  have hw: w∈U:=hEU hwE
  have hEC:E⊆connectedComponentIn U w:=(exteriorSector_preconnected hd ha A (A+1)).subset_connectedComponentIn hwE hEU
  have hOutside(z:ℂ)(hz:z∈U)(hzK:z∉filledJuliaSet d a):z∈E:=by
    obtain ⟨p,hp,_,hpz⟩:=physicalStrip_onto hd ha (greenPotential_pos_of_not_mem_filled hd hzK)
    obtain ⟨j,hj,hj'⟩:=GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip.shifted_fundamental A p.2
    let θ:=p.2-(j:ℝ)
    have hθA:A≤θ:=by dsimp [θ];linarith
    have hθ1:θ<A+1:=by dsimp [θ];push_cast at hj';linarith
    have hz':physicalStrip hd a (p.1,θ)=z:=by
      have h:=physical_turn hd a p.1 θ j
      rw [show θ+(j:ℝ)=p.2 by dsimp [θ];ring] at h
      exact h.symm.trans hpz
    have hθA':A<θ:=by
      by_contra! h
      have he:θ=A:=le_antisymm h hθA
      apply hz
      exact ⟨p.1,hp.le,by rw [completedRay,extendLanding,ite_eq_left hp,←he,hz']⟩
    exact ⟨(p.1,θ),⟨hp,⟨hθA',hθ1⟩⟩,hz'⟩
  have hComp:connectedComponentIn U w=U:=by
    apply subset_antisymm (connectedComponentIn_subset _ _) 
    intro z hz
    obtain ⟨v,hv,hvK⟩:=one_point_cut_component_meets_outside (isCompact_filledJuliaSet hd a) hLine hz
    have hvU:v∈U:=connectedComponentIn_subset _ _ hv
    have hvC:=hEC (hOutside v hvU hvK)
    have he:connectedComponentIn U z=connectedComponentIn U w:=
      (connectedComponentIn_eq hv).trans (connectedComponentIn_eq hvC).symm
    exact he ▸ mem_connectedComponentIn hz
  have hConn:IsConnected U:=⟨⟨w,hw⟩,hComp ▸ isPreconnected_connectedComponentIn⟩
  have hS:=actual_ray_pair_sector_simplyConnected hd ha hLand hLand
    (x:=w) (by simpa only [union_self] using (show w∉actualClosedRay hd a A x from hw))
  rw [union_self] at hS
  change IsSimplyConnected (connectedComponentIn U w) at hS
  rw [hComp] at hS
  exact ⟨hLine.1.isOpen_compl,hConn,hS,hEU⟩

/-- The whole infinite physical slit retains the connected near-tip
approach of its compact initial embedded arc. Remote parts have
Green height at least one. -/
theorem actual_single_ray_slit_approach {d:ℕ}(hd:2≤d){a x:ℂ}(ha:a∈multibrotSet d)
    {A:ℝ}(hA:A∈landingAngles d hd a x):
    IsPreconnectedApproachAt (actualClosedRay hd a A x)ᶜ x:=by
  let γ:=completedRay hd a A x
  let G:=actualClosedRay hd a A x
  let S:=γ '' Icc (0:ℝ) 1
  have hLand:Tendsto (fun t=>physicalStrip hd a (t,A)) (𝓝[>]0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hγ:Continuous γ:=completedRay_continuous hd ha hLand
  have hγ0:γ 0=x:=by simp [γ,completedRay,extendLanding]
  have hγG(t:ℝ)(ht:0≤t):greenPotential d a (γ t)=t:=completedRay_green hd ha hLand t ht
  have hInj:InjOn γ (Icc 0 1):=by
    intro t ht u hu he
    have e:=congrArg (greenPotential d a) he
    rwa [hγG t ht.1,hγG u hu.1] at e
  have hS:=simple_arc_endpoint_approach one_pos hγ hInj
  rw [hγ0] at hS
  have hSub:S⊆G:=image_mono (fun _ h=>h.1)
  have hxG:greenPotential d a x=0:=by simpa only [hγ0] using hγG 0 le_rfl
  have hNear:∀ᶠ z in 𝓝 x,greenPotential d a z<1:=by
    have hC:Continuous (greenPotential d a):=(continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
    exact hC.continuousAt.eventually (Iio_mem_nhds (by rw [hxG];norm_num))
  rw [isPreconnectedApproachAt_def] at hS ⊢
  intro t ht
  let t':Set ℂ:=t∩{z:ℂ|greenPotential d a z<1}
  have ht':t'∈𝓝 x:=inter_mem ht hNear
  obtain ⟨v,hv,hvSub,hVpre⟩:=hS _ ht'
  have he:Gᶜ∩v=Sᶜ∩v:=by
    ext z
    constructor
    · rintro ⟨hz,hvz⟩;exact ⟨fun he=>hz (hSub he),hvz⟩
    · rintro ⟨hz,hvz⟩
      refine ⟨?_,hvz⟩
      rintro ⟨u,hu,rfl⟩
      have hgt:greenPotential d a (γ u)<1:=(hvSub hvz).2
      rw [hγG u hu] at hgt
      exact hz ⟨u,⟨hu,hgt.le⟩,rfl⟩
  exact ⟨v,hv,hvSub.trans inter_subset_left,he ▸ hVpre⟩

/-- The one genuine slit has a globally continuous physical log
whose quotient is exactly the unique fundamental representative on
a connected low approach. Both rays of the endpoint contour are the
same original ray, but their quotient contours are distinct translates. -/
theorem actual_calibrated_single_ray_log {d:ℕ}{hd:2≤d}{a x:ℂ}{n:ℕ}
    {C:ContactCoordinate d hd a x n}(D:ContactFan C 1)(hn:0<n)
    (ha:a∈multibrotSet d)(hx:x∈filledJuliaSet d a):
    let U:=(actualClosedRay hd a (D.R 0).angle x)ᶜ
    ∃L:ℂ→ℂ,ContinuousOn L U∧(∀z∈U,exp (L z)=C.ψ z)∧
      ∃δ>0,δ≤C.R∧∀z∈U∩ball x δ,
        quotient C.v (L z)=D.rep z∧quotient C.v (L z)∈band D.F 0:=by
  let A:ℝ:=(D.R 0).angle
  let G:=actualClosedRay hd a A x
  let U:=Gᶜ
  have hxG:x∈G:=⟨0,le_rfl,by simp [completedRay,extendLanding]⟩
  obtain ⟨hUo,hUc,hUs,hExt⟩:=actual_single_ray_slit_domain hd ha (D.R 0).land
  obtain ⟨L,hLc,hLE⟩:=actual_slit_coordinate_log hUo hUs hUc.nonempty
    C.ψ.continuous.continuousOn (fun z hz he=>hz (Eq.mpr (congrArg (fun w=>w∈G) (C.ψ.injective (he.trans C.ψ0.symm))) hxG))
  have hApproach:=actual_single_ray_slit_approach hd ha (D.R 0).land
  rw [isPreconnectedApproachAt_def] at hApproach
  obtain ⟨P,hP,hPB,hPc⟩:=hApproach (ball x C.R) (ball_mem_nhds _ C.Rpos)
  obtain ⟨δ,hδ,hδP⟩:=Metric.mem_nhds_iff.1 hP
  let S:=U∩P
  have hS:S⊆U∩ball x C.R:=inter_subset_inter_right _ hPB
  have hSn:S.Nonempty:=by
    obtain ⟨⟨z,l,hz,hzs,_,_⟩,_⟩:=(D.R 0).sample_both hn ha hx hδ (one_pos:0<(1:ℝ))
      isOpen_univ (subset_univ _)
    exact ⟨z,hExt hzs,hδP (ball_subset_ball (min_le_left _ _) hz)⟩
  have hSC:IsPreconnected S:=hPc
  have hRep(z:ℂ)(hz:z∈U∩ball x C.R):C.ψ z∈repDomain C.v D.A:=by
    rw [D.fundamental_eq]
    have hz0:C.ψ z≠0:=fun he=>hz.1 (Eq.mpr (congrArg (fun w=>w∈G) (C.ψ.injective (he.trans C.ψ0.symm))) hxG)
    refine actual_contact_member_rep_domain hd hn ha (norm_phaseAngle _) (D.R 0).per C.vpos C.rpos
      C.lin (D.R 0).LS (D.R 0).low_inverse _ (D.R 0).shift (D.R 0).circle_cal D.F0 ?_
      (C.ψmaps hz.2) hz0 ?_
    · change scale (transverse C.v) 1 (closedDisk (D.F 0))⊆disk (D.F 0)
      rw [←D.last_closed];exact D.nest 0 1 zero_lt_one le_rfl
    · intro t he
      rw [C.ψ.symm_apply_apply] at he
      apply hz.1
      let h:=Real.exp (t*Real.log ((d:ℝ)^n))
      have hh:0<h:=Real.exp_pos _
      refine ⟨h,hh.le,?_⟩
      rw [completedRay,extendLanding,ite_eq_left hh,physicalStrip_eq_angle_ray]
      exact he.symm
  have hAo:IsOpen D.A:=((D.F 0).isOpenMap _ isOpen_ball).inter
    (((isCompact_closedBall (0:ℂ) 1).image (D.F 1).continuous).isClosed.isOpen_compl)
  have hPc':ContinuousOn D.rep S:=(actual_representative_continuousOn hAo).comp
    C.ψ.continuous.continuousOn (fun z hz=>hRep z (hS hz))
  let Q:ℂ→ℂ:=fun z=>quotient C.v (L z)
  have hQc:ContinuousOn Q S:=(quotient_continuous C.v).continuousOn.comp (hLc.mono (hS.trans inter_subset_left)) (mapsTo_univ _ _)
  have hQ0(z:ℂ)(hz:z∈S):Q z≠0:=exp_ne_zero _
  have hP0(z:ℂ)(hz:z∈S):D.rep z≠0:=by
    obtain ⟨_,l,_,hq⟩:=representative_has (hRep z (hS hz))
    rw [show D.rep z=quotient C.v l from hq.symm];exact exp_ne_zero _
  have hDeck(z:ℂ)(hz:z∈S):∃m:ℤ,D.rep z=transverse C.v^m*Q z:=by
    obtain ⟨_,l,hl,hq⟩:=representative_has (hRep z (hS hz))
    obtain ⟨m,hm⟩:=exp_eq_exp_iff_exists_int.1 (hl.trans (hLE z (hS hz).1).symm)
    change l=L z+(m:ℂ)*angularDeck at hm
    refine ⟨m,?_⟩
    rw [hm,quotient_int_add,mul_comm] at hq
    change transverse C.v^m*Q z=D.rep z at hq
    exact hq.symm
  have ht:=transverse_norm_lt_one C.vpos
  obtain ⟨m,hm⟩:=actual_constant_scale_on_connected_gap ht.1 ht.2 hSC hSn hPc' hQc hP0 hQ0 hDeck
  let L'(z:ℂ):ℂ:=L z+(m:ℂ)*angularDeck
  have hL'c:ContinuousOn L' U:=hLc.add continuousOn_const
  have hL'E(z:ℂ)(hz:z∈U):exp (L' z)=C.ψ z:=by dsimp [L'];rw [exp_add,exp_int_deck,mul_one,hLE _ hz]
  have hL'Q(z:ℂ)(hz:z∈S):quotient C.v (L' z)=D.rep z:=by
    dsimp [L'];rw [quotient_int_add,mul_comm];exact (hm z hz).symm
  let δ':=min δ C.R
  have hδ':0<δ':=lt_min hδ C.Rpos
  refine ⟨L',hL'c,hL'E,δ',hδ',min_le_right _ _,?_⟩
  intro z hz
  have hzS:z∈S:=⟨hz.1,hδP (ball_subset_ball (min_le_left _ _) hz.2)⟩
  refine ⟨hL'Q z hzS,?_⟩
  rw [hL'Q z hzS]
  exact (representative_has (hRep z (hS hzS))).1

end GeneralMultibrot.ActualAKLSSingleRaySlit
