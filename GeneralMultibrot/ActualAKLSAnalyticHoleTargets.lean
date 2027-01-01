/- Every actual source-hole analytic collar has its outside side
mapped to the unbounded target side, because all source exteriors
are one connected set and the already-defined map is proper there.
The filled target disks are genuinely disjoint, so no reversed or
overlapping holes are silently sewn. -/
module
public import GeneralMultibrot.ActualAKLSPhysicalHoleCharts
public import GeneralMultibrot.ActualAKLSFiniteDiskExterior
public import GeneralMultibrot.ActualAKLSOuterSideContourFill

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open TauCeti GeneralMultibrot GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.AnnularCollarCover GeneralMultibrot.ActualAKLSHomotheticLogLift
open GeneralMultibrot.ActualAKLSAnalyticAnnularContour GeneralMultibrot.ActualAKLSContactContourNesting
open GeneralMultibrot.ActualAKLSFiniteDiskExterior GeneralMultibrot.ActualAKLSPhysicalHoleCharts
open GeneralMultibrot.ActualAKLSOuterSideContourFill GeneralMultibrot.RigidityLocalQC
namespace GeneralMultibrot.ActualAKLSAnalyticHoleTargets
set_option maxHeartbeats 5000000

lemma actual_annular_circle_image:
    (fun t:ℝ=>annularExp ((t:ℂ)*I)) '' Icc (0:ℝ) 1=sphere (0:ℂ) 1:=by
  ext w
  constructor
  · rintro ⟨t,_,rfl⟩
    change annularExp ((t:ℂ)*I)∈sphere (0:ℂ) 1
    rw [phaseCircle_formula,mem_sphere_zero_iff_norm,norm_exp]
    unfold angularDeck
    simp [mul_re,mul_im]
  · intro hw
    have hN:‖w‖=1:=mem_sphere_zero_iff_norm.1 hw
    obtain ⟨t,ht⟩:=exists_real_angle hN
    obtain ⟨k,h0,h1⟩:=normalize_angle_interval 0 t
    refine ⟨t+(k:ℝ),⟨h0,by linarith⟩,?_⟩
    change annularExp ((↑(t+(k:ℝ)):ℂ)*I)=w
    rw [phaseCircle_formula]
    have hEq:exp ((↑(t+(k:ℝ)):ℂ)*angularDeck)=phaseAngle (t+(k:ℝ)):=by
      unfold phaseAngle angularDeck
      congr 1;push_cast;ring
    rw [hEq,phaseAngle_add_int,ht]

theorem actual_closed_disk_full_hull (A:ℂ≃ₜℂ):
    filledHull (contour A)=closedDisk A:=by
  have hJ:TauCeti.IsJordanCurve (contour A):=(isJordanCurve_sphere (0:ℂ) one_pos).image
    A.continuous.continuousOn A.injective.injOn
  have hFront:frontier (disk A)=contour A:=frontier_disk A
  have hFront:frontier (closedDisk A)=contour A:=by
    change frontier (A '' closedBall (0:ℂ) 1)=_
    rw [←A.image_frontier,frontier_closedBall _ one_ne_zero];rfl
  have hInt:(interior (closedDisk A)).Nonempty:=by
    change (interior (A '' closedBall (0:ℂ) 1)).Nonempty
    rw [←A.image_interior,interior_closedBall _ one_ne_zero]
    exact ⟨A 0,mem_image_of_mem _ (mem_ball_self one_pos)⟩
  rw [←hFront]
  exact (hFront.symm ▸ hJ : TauCeti.IsJordanCurve (frontier (closedDisk A))).filledHull_frontier_eq
    ((isCompact_closedBall _ _).image A.continuous) hInt

structure TargetHole {C O:Set ℂ}(P:HoleChart C O)(J:ℂ→ℂ) where
  B : ℂ≃ₜℂ
  βB : NoWanderingDomains.BeltramiCoeff
  hB : NoWanderingDomains.IsQCAnalytic (B:ℂ→ℂ) βB
  hContour : contour B=J '' contour P.A
  h : ℝ
  hpos : 0<h
  hlt : h<P.h
  hEq : ∀w∈annularBand h,B w=J (P.A w)

theorem actual_analytic_hole_targets {m:ℕ}{C O:Set ℂ}
    (hO:IsOpen O)(P:Fin m→HoleChart C O)
    (hDis:Pairwise fun i j=>Disjoint (closedDisk (P i).A) (closedDisk (P j).A))
    (hCover:Oᶜ⊆⋃i,disk (P i).A)
    (hOuter:∀i w,w∈annularBand (P i).h→1<‖w‖→(P i).A w∈(⋃j,closedDisk (P j).A)ᶜ)
    {J:ℂ→ℂ}(hJ:DifferentiableOn ℂ J O)(hJi:InjOn J O)
    (hFar:∀R:ℝ,∃S:ℝ,∀z:ℂ,S<‖z‖→R<‖J z‖):
    ∃B:∀i:Fin m,TargetHole (P i) J,
      (∀i,J '' (⋃j,closedDisk (P j).A)ᶜ⊆(closedDisk (B i).B)ᶜ)∧
      Pairwise (fun i j=>Disjoint (closedDisk (B i).B) (closedDisk (B j).B)):=by
  let A(i:Fin m):ℂ≃ₜℂ:=(P i).A
  let X:=(⋃j,closedDisk (A j))ᶜ
  obtain ⟨hXo,hXc,hXb,hApproach⟩:=actual_finite_disk_exterior A hDis
  have hXO:X⊆O:=by
    intro z hz
    by_contra he
    obtain ⟨i,hi⟩:=mem_iUnion.1 (hCover he)
    exact hz (mem_iUnion.2 ⟨i,by rw [←closure_disk];exact subset_closure hi⟩)
  have hΓO(i:Fin m):contour (A i)⊆O:=by
    rintro _ ⟨w,hw,rfl⟩
    have hN:‖w‖=1:=mem_sphere_zero_iff_norm.1 hw
    have hw':w∈annularBand (P i).h:=by
      rw [show annularBand (P i).h={w:ℂ|_ < ‖w‖∧‖w‖<_} from rfl]
      change _<‖w‖∧‖w‖<_
      rw [hN]
      exact ⟨Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.two_pi_pos (neg_lt_zero.2 (P i).hpos)),
        Real.one_lt_exp_iff.2 (mul_pos Real.two_pi_pos (P i).hpos)⟩
    exact ((P i).hCollar hw').2
  let Γ(i:Fin m):Set ℂ:=J '' contour (A i)
  have hΓ(i:Fin m):TauCeti.IsJordanCurve (Γ i):=by
    apply ((isJordanCurve_sphere (0:ℂ) one_pos).image (A i).continuous.continuousOn (A i).injective.injOn).image
    · exact hJ.continuousOn.mono (hΓO i)
    · exact hJi.mono (hΓO i)
  have hJX:IsPreconnected (J '' X):=hXc.isPreconnected.image _ (hJ.continuousOn.mono hXO)
  have hJXb:¬IsBounded (J '' X):=by
    intro hb
    obtain ⟨R,hR⟩:=hb.subset_closedBall (0:ℂ)
    obtain ⟨S,hS⟩:=hFar R
    have hsub:X⊆closedBall (0:ℂ) S:=by
      intro z hz
      apply mem_closedBall_zero_iff.2
      by_contra hn
      exact (not_le_of_gt (hS z (lt_of_not_ge hn))) (mem_closedBall_zero_iff.1 (hR (mem_image_of_mem J hz)))
    exact hXb (isBounded_closedBall.subset hsub)
  have hJΓoff(i:Fin m):J '' X⊆(Γ i)ᶜ:=by
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    have he':w=z:=hJi (hΓO i hw) (hXO hz) he
    have hw':w∈closedDisk (A i):=image_mono sphere_subset_closedBall hw
    exact hz (mem_iUnion.2 ⟨i,he' ▸ hw'⟩)
  have hJXoutside(i:Fin m):J '' X⊆(filledHull (Γ i))ᶜ:=by
    intro z hz hHull
    have hComp:IsBounded (connectedComponentIn (Γ i)ᶜ z):=mem_filledHull_iff.1 hHull
    exact hJXb (hComp.subset (hJX.subset_connectedComponentIn hz (hJΓoff i)))
  have hP(i:Fin m):Nonempty (TargetHole (P i) J):=by
    let Q:=J∘A i
    have hQ:DifferentiableOn ℂ Q (annularBand (P i).h):=hJ.comp (P i).hAnalytic (fun z hz=>((P i).hCollar hz).2)
    have hQi:InjOn Q (annularBand (P i).h):=hJi.comp (A i).injective.injOn (fun z hz=>((P i).hCollar hz).2)
    have hE:((fun t:ℝ=>Q (annularExp ((t:ℂ)*I))) '' Icc 0 1)=Γ i:=by
      change (Q∘fun t:ℝ=>annularExp ((t:ℂ)*I)) '' Icc 0 1=_
      rw [image_comp,actual_annular_circle_image]
      change (J∘A i) '' sphere (0:ℂ) 1=_
      rw [image_comp];rfl
    have hQout(w:ℂ)(hw:w∈annularBand (P i).h)(hn:1<‖w‖):
      Q w∉filledHull ((fun t:ℝ=>Q (annularExp ((t:ℂ)*I))) '' Icc 0 1):=by
      rw [hE]
      exact hJXoutside i (mem_image_of_mem J (hOuter i w hw hn))
    obtain ⟨B,β,hB,hInside,δ,hδ,hδh,hEq⟩:=actual_outer_side_analytic_contour_fill (P i).hpos hQ hQi hQout
    have hCircle:contour B=Γ i:=by
      rw [←hE,show ((fun t:ℝ=>Q (annularExp ((t:ℂ)*I))) '' Icc 0 1)=(Q∘fun t:ℝ=>annularExp ((t:ℂ)*I)) '' Icc 0 1 from rfl,
        image_comp,actual_annular_circle_image]
      apply image_congr
      intro w hw
      have hn:‖w‖=1:=mem_sphere_zero_iff_norm.1 hw
      exact hEq (by change _<‖w‖∧‖w‖<_;rw [hn];exact
        ⟨Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.two_pi_pos (neg_lt_zero.2 hδ)),
          Real.one_lt_exp_iff.2 (mul_pos Real.two_pi_pos hδ)⟩)
    exact ⟨⟨B,β,hB,hCircle,δ,hδ,hδh,hEq⟩⟩
  let B(i:Fin m):TargetHole (P i) J:=Classical.choice (hP i)
  have hTarget(i:Fin m):filledHull (Γ i)=closedDisk (B i).B:=by
    change filledHull (J '' contour (P i).A)=closedDisk (B i).B
    rw [←(B i).hContour,actual_closed_disk_full_hull]
  have hOut(i:Fin m):J '' X⊆(closedDisk (B i).B)ᶜ:=hTarget i ▸ hJXoutside i
  have hBdry(i j:Fin m)(hne:i≠j):contour (B i).B⊆(closedDisk (B j).B)ᶜ:=by
    rw [(B i).hContour]
    rintro _ ⟨z,hz,rfl⟩ hCl
    have hClX:J z∈closure (J '' X):=by
      have hCont:ContinuousAt J z:=((hJ.continuousOn _ (hΓO i hz)).continuousAt (hO.mem_nhds (hΓO i hz)))
      exact mem_closure_image hCont (hApproach i hz)
    have hOutCl:J z∉interior (closedDisk (B j).B):=by
      change J z∈(interior (closedDisk (B j).B))ᶜ
      rw [←closure_compl]
      exact closure_mono (hOut j) hClX
    have hNo:J z∉contour (B j).B:=by
      rw [(B j).hContour]
      rintro ⟨w,hw,he⟩
      have hzr:w=z:=hJi (hΓO j hw) (hΓO i hz) he
      exact disjoint_left.1 (hDis hne) (image_mono sphere_subset_closedBall hz)
        (hzr ▸ image_mono sphere_subset_closedBall hw)
    have hF:frontier (closedDisk (B j).B)=contour (B j).B:=by
      change frontier ((B j).B '' closedBall (0:ℂ) 1)=_
      rw [←(B j).B.image_frontier,frontier_closedBall _ one_ne_zero]
      rfl
    exact hNo (hF ▸ ⟨subset_closure hCl,hOutCl⟩)
  refine ⟨B,hOut,?_⟩
  intro i j hij
  apply disjoint_left.2
  intro z hzi hzj
  have hZi:z∉contour (B i).B:=fun he=>hBdry i j hij he hzj
  have hZj:z∉contour (B j).B:=fun he=>hBdry j i hij.symm he hzi
  have hBi:disk (B i).B=filledHull (contour (B i).B)\contour (B i).B:=by
    rw [actual_closed_disk_full_hull]
    change (B i).B '' ball (0:ℂ) 1=(B i).B '' closedBall (0:ℂ) 1\(B i).B '' sphere (0:ℂ) 1
    rw [←image_sdiff (B i).B.injective,closedBall_diff_sphere]
  have hBj:disk (B j).B=filledHull (contour (B j).B)\contour (B j).B:=by
    rw [actual_closed_disk_full_hull]
    change (B j).B '' ball (0:ℂ) 1=(B j).B '' closedBall (0:ℂ) 1\(B j).B '' sphere (0:ℂ) 1
    rw [←image_sdiff (B j).B.injective,closedBall_diff_sphere]
  have hZdi:z∈disk (B i).B:=by rw [hBi,actual_closed_disk_full_hull];exact ⟨hzi,hZi⟩
  have hZdj:z∈disk (B j).B:=by rw [hBj,actual_closed_disk_full_hull];exact ⟨hzj,hZj⟩
  have hCon:IsPreconnected (disk (B i).B):=(convex_ball (0:ℂ) 1).isPreconnected.image _
    (B i).B.continuous.continuousOn
  have hSub:disk (B i).B⊆(contour (B j).B)ᶜ:=by
    intro w hw he
    exact hBdry j i hij.symm he (by rw [←closure_disk];exact subset_closure hw)
  have hCI:=hCon.subset_connectedComponentIn hZdi hSub
  have hJord:TauCeti.IsJordanCurve (contour (B j).B):=
    (isJordanCurve_sphere (0:ℂ) one_pos).image (B j).B.continuous.continuousOn (B j).B.injective.injOn
  have hTargetComp:connectedComponentIn (contour (B j).B)ᶜ z=disk (B j).B:=by
    rw [hBj]
    exact (hJord.filledHull_sdiff_eq_connectedComponentIn (hBj ▸ hZdj)).symm
  rw [hTargetComp] at hCI
  have hClSub:closedDisk (B i).B⊆closedDisk (B j).B:=by rw [←closure_disk,←closure_disk];exact closure_mono hCI
  have hPoint:(B i).B 1∈contour (B i).B:=mem_image_of_mem _ (by simp [mem_sphere_zero_iff_norm])
  exact hBdry i j hij hPoint (hClSub (image_mono sphere_subset_closedBall hPoint))

end GeneralMultibrot.ActualAKLSAnalyticHoleTargets
