/-
Exact nesting of consecutive original physical characteristic
sectors from the actual second hybrid parent. This is needed to
retain every noncentral fat neighbor in the thin pruning. In
particular we do not assume the physical raw strips nest merely
because the little fills do.

Source-only recovery; no fresh kernel claim.
-/
module
public import GeneralMultibrot.ActualDLOriginalPrunedTargetPacket
public import GeneralMultibrot.ActualDLNestedSelectedStrips
public import GeneralMultibrot.ActualPhaseARelativeAttachment
public import GeneralMultibrot.ActualPhaseANestedRefinement
public import GeneralMultibrot.ActualDLCellLevelAnchor
public import GeneralMultibrot.ActualFiniteLandingPortrait
@[expose] public section
open GeneralMultibrot.ActualOldAttachmentTransport (inside)
noncomputable section
open Set Function Topology Complex
open GeneralMultibrot GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualDLCellLevelAnchor GeneralMultibrot.ActualDLNestedSelectedStrips
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualNestedRawStripMarks
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualFiniteLandingPortrait
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualLittleFillProperties
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualParameterBoettcher
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option autoImplicit false
set_option maxHeartbeats 4500000

/-- The actual reserved boundary point at every absolute
residue is a member of the complete d-point marked fiber.
This uses the genuine filled fiber, not a choice based on a
particular quadratic ordering. -/
theorem actual_DL_level_reserved_all {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K:Set ℂ}
    (G:Level (n:=n) hd c y A B K)(hFix:(criticalIter d c)^[n] y=y)
    (i:Fin n):∃a:Fin d,(G.M i).x a=(criticalIter d c)^[i.val] y:=by
  have hMem:(criticalIter d c)^[i.val] y∈range (G.M i).x:=by
    rw [(G.M i).filled_fiber]
    refine ⟨mem_image_of_mem _ G.oldPoint,?_⟩
    rw [←iterate_add_apply,Nat.sub_add_cancel i.isLt.le,hFix]
  exact hMem

/-- Actual next characteristic inside the old one. The
nontrivial step is exclusion of the old periodic mark from
the new reserved gap, obtained by genuine hybrid attachment
geometry. -/
theorem actual_DL_original_nested_characteristic {d p q r:ℕ}{hd:2≤d}{c a x y:ℂ}
    (hc:c∈RepellingInfinite d)(ha:a∈multibrotSet d)(hq:0<q)(hr:2≤r)
    (N:MarkedReturnData d (p*q) c)(Z:MarkedReturnData d ((p*q)*r) c)
    (L:MarkedReturnData d r a)
    (hSub:littleFill Z.L⊆littleFill N.L)
    (J:ℂ≃ₜℂ)(hJ0:J 0=0)(hConj:∀z∈N.L.U,J ((criticalIter d c)^[p*q] z)=criticalIter d a (J z))
    (hImg:J ''littleFill N.L=filledJuliaSet d a)(hChild:J ''littleFill Z.L=littleFill L.L)
    {A B C D:ℝ}
    (G:Level (n:=p*q) hd c x A B (criticalIter d c ''littleFill N.L))
    (H:Level (n:=(p*q)*r) hd c y C D (criticalIter d c ''littleFill Z.L))
    (hx:ExactPeriodicPoint d c x p)(hy:ExactPeriodicPoint d c y (p*q))
    (hxy:p<p*q)
    (hCP:(phaseAngle C)^(d^((p*q)*r))=phaseAngle C)
    (hCM:∀l:ℕ,0<l→(phaseAngle C)^(d^l)=phaseAngle C→(p*q)*r≤l):
    inside hd c y C D⊆inside hd c x A B:=by
  let f:=criticalIter d c
  let n:=p*q
  have hn:0<n:=hy.1
  have hnr:0<n*r:=H.pos
  have hOldFix:f^[n] x=x:=by rw[show n=p*q from rfl,iterate_mul];exact (show IsFixedPt (f^[p]) x from hx.periodic.2).iterate q
  have hNewFix:f^[n*r] y=y:=by rw[iterate_mul];exact (show IsFixedPt (f^[n]) y from hy.periodic.2).iterate r
  have hne:x≠y:=by
    intro he
    exact (ne_of_lt hxy) (hx.2.symm.trans ((congrArg (Function.minimalPeriod f) he).trans hy.2))
  have hXc:c∈inside hd c x A B:=
    actual_level_punctured_inside hc.1 G ⟨G.critical,by simpa using G.avoidOrbit 0⟩
  have hYc:c∈inside hd c y C D:=
    actual_level_punctured_inside hc.1 H ⟨H.critical,by simpa using H.avoidOrbit 0⟩
  have hYold:y∈f ''littleFill N.L:=(image_mono hSub) H.oldPoint
  have hYinside:y∈inside hd c x A B:=
    actual_level_punctured_inside hc.1 G ⟨hYold,hne.symm⟩
  have hMu:cycleMultiplier d c y n≠0:=norm_ne_zero_iff.1 ((zero_lt_one.trans (hc.2.1 _ _ hy.periodic)).ne')
  have hDP:(phaseAngle D)^(d^(n*r))=phaseAngle D:=
    periodic_anchor_forces_every_landing_phase hd hc.1 hy hMu hnr (norm_phaseAngle C)
      (norm_phaseAngle D) H.gap.1 H.gap.2.1 hCP
  let O:ReturnGeom N.L:=⟨N.component,N.connected,N.bounded,N.full,N.skip,N.zero⟩
  let Zg:ReturnGeom Z.L:=⟨Z.component,Z.connected,Z.bounded,Z.full,Z.skip,Z.zero⟩
  let Hg:HybridGeom (a:=a) N.L J N.L.U:=
    ⟨ha,hJ0,J.continuous.continuousOn,J.injective.injOn,
      fun W ho _=>J.isOpenMap W ho,N.L.Uopen,littleFill_subset_U N.L,subset_rfl,hConj,hImg⟩
  let i0:Fin (n*r):=⟨0,hnr⟩
  let i1:Fin (n*r):=⟨(r-1)*n,by
    have ht:=Nat.mul_lt_mul_of_pos_right (show r-1<r by omega) hn
    rwa [Nat.mul_comm r n] at ht⟩
  let ilast:Fin (n*r):=⟨n-1,by
    have h:=Nat.mul_lt_mul_of_pos_left (show 1<r by omega) hn
    rw [mul_one] at h
    omega⟩
  let M(i:Fin (n*r)):MarkedStrip hd c (r*n-i.val) y C D 1
      (f^[i.val+1] ''littleFill Z.L) (H.W i):=by
    have hEq:f^[i.val] ''(f ''littleFill Z.L)=f^[i.val+1] ''littleFill Z.L:=by
      rw [image_image];rfl
    rw [Nat.mul_comm r n,←hEq];exact H.M i
  have hRes(i:Fin (n*r)):∃a:Fin d,(M i).x a=f^[i.val] y:=by
    have hMem:f^[i.val] y∈range (M i).x:=by
      rw [(M i).filled_fiber]
      refine ⟨?_,?_⟩
      · obtain ⟨z,hz,he⟩:=H.oldPoint
        rw [←he]
        exact ⟨z,hz,by rw [iterate_succ_apply]⟩
      · rw [←iterate_add_apply,Nat.mul_comm r n,Nat.sub_add_cancel i.isLt.le,hNewFix]
    exact hMem
  obtain ⟨a0,ha0⟩:=hRes i0
  obtain ⟨al,hal⟩:=hRes ilast
  let Mlast:MarkedStrip hd c (r*n-(n-1)) y C D 1 (f^[n] ''littleFill Z.L) (H.W ilast):=by
    have he:n-1+1=n:=by omega
    simpa only [ilast,he] using M ilast
  obtain ⟨aL,hAL⟩:∃a:Fin d,(Mlast.x a)=f^[n-1] y:=by
    have hMem:f^[n-1] y∈range Mlast.x:=by
      rw [Mlast.filled_fiber]
      refine ⟨?_,?_⟩
      · obtain ⟨z,hz,he⟩:=H.oldPoint
        rw [←he]
        exact ⟨z,hz,by rw [←iterate_succ_apply,show (n-1).succ=n by omega]⟩
      · rw [←iterate_add_apply,Nat.sub_add_cancel (show n-1≤r*n by rw [Nat.mul_comm]; exact ilast.isLt.le)]
        simpa only [Nat.mul_comm r n] using hNewFix
    exact hMem
  have hAttach:=actual_phaseA_relative_attachment hd hr (show 0<n from hn) hc hy N.L Z.L L.L
    O Zg hSub H.oldPoint Hg hChild (by simpa only [Nat.zero_add,iterate_one] using G.oldPoint)
    hOldFix (by simpa only [iterate_zero,id_eq] using hne) H.gap.1 H.gap.2.1
    hCP hDP hCM (M i0) (M i1)
    Mlast ha0 hAL
  have hRaw:=global_value_raw_sector_general hd hc hy H.gap H.short hYc (M i0)
    (by simpa only [i0,iterate_zero,id_eq] using ha0) (by simpa only [i0,Nat.zero_add,iterate_one] using H.critical)
  have hOldOut:x∉inside hd c y C D:=by
    have he:=hAttach.1
    simp only [iterate_zero,id_eq] at he
    rwa [hRaw.1] at he
  exact actual_nested_characteristic_sectors hd hc.1 G.gap.2.2.1 G.short H.gap.2.2.1 H.short
    G.gap.1 G.gap.2.1 H.gap.1 H.gap.2.1 hYinside hOldOut

/-- The same actual nested sectors force all raw fine strips
into their absolute old residues. A second normalized packet
is allowed to use its own neighborhood, but its physical old
and new little fills remain literally the selected N,Z. -/
theorem actual_original_pruned_nested_strips {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    {T:PhysicalTower d hd E c e b}{j:ℕ}
    (Gp:StageCyclicData T j)(Gn:StageCyclicData T (j+1))(Ga:StageCyclicData T (j+2))
    (F:OriginalFatStagePacket (hd:=hd) Gp.R Gn.R)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)
    (k:Fin (towerPeriod b T.q (j+2)))(i:Fin (towerPeriod b T.q (j+1)))
    (Tr:OriginalPrunedTargets (n:=towerPeriod b T.q (j+1)) Gp.R Gn.R Ga.R F k (actualFlower Gp.R.L i)):
    ∀l:Fin ((towerPeriod b T.q (j+2)*T.q (j+2))*T.q (j+3)),
      Tr.level.W l⊆F.level.W ⟨l.val%(towerPeriod b T.q (j+2)*T.q (j+2)),Nat.mod_lt _ F.level.pos⟩:=by
  let n:=towerPeriod b T.q (j+2)*T.q (j+2)
  let r:=T.q (j+3)
  have hq:2≤T.q (j+2):=(T.stage (j+2)).S.q_ge
  have hr:2≤r:=(T.stage (j+3)).S.q_ge
  have hlt:towerPeriod b T.q (j+2)<n:=by
    dsimp[n]
    have h:=Nat.mul_lt_mul_of_pos_left (show 1<T.q (j+2) by omega) Gn.per.1
    simpa only [mul_one] using h
  have hSub:littleFill Ga.R.L⊆littleFill Gn.R.L:=by
    rw [Ga.fill,Gn.fill]
    exact actual_arbitrary_base_zero_nested hE T (Nat.le_succ (j+2))
  obtain ⟨F'⟩:=actual_original_fat_stage_packet Gn Ga hE hc
  have hSub':littleFill Ga.R.L⊆littleFill F'.P.L:=by rw [F'.Pfill];exact hSub
  let G:Level (n:=n) hd c F.y F.xA F.xB (criticalIter d c ''littleFill F'.P.L):=by
    rw [F'.Pfill];exact F.level
  have hJ:=actual_DL_original_nested_characteristic hc F'.ha.1 (by omega:0<T.q (j+2)) hr
    F'.P Ga.R F'.L hSub' F'.J F'.J0 F'.conj F'.img F'.Limg G Tr.level F.per Tr.per hlt
    Tr.phaseFixed Tr.phaseMinimal
  have hLc:IsPreconnected (criticalIter d c ''littleFill Ga.R.L):=by
    obtain ⟨_,hC,_,_⟩:=actual_little_fill_geometry hd Tr.level.pos Ga.R.L Ga.R.component
      Ga.R.bounded Ga.R.full Ga.R.skip Ga.R.zero
    exact hC.image _ (by unfold criticalIter;fun_prop)
  exact actual_DL_nested_selected_strips hc.1 F.level Tr.level (dvd_mul_right n r) (image_mono hSub) hLc hJ

end GeneralMultibrot.ActualALMeasuredSelection
