/- Genuine outer ideal-end contour. Reconstructed after executor rollback;
   proof uses the actual compact-escape filter, not boundary extension. -/
module
public import GeneralMultibrot.CanonicalPhysicalEnds
public import GeneralMultibrot.CanonicalPhysicalDomainTopology
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.SimplyConnected
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Interval
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import GeneralMultibrot.TauCeti.Analysis.Normed.Module.FilledHull
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualALOuterFunnelContour
set_option maxHeartbeats 2300000

private theorem actual_nested_Jordan_ring_preconnected {O U:Set ℂ}
    (hO:IsOpen O)(hOc:IsPreconnected O)(hU:TauCeti.IsJordanDomain U)
    (hKO:closure U⊆O):IsPreconnected (O\closure U):=by
  have hJ:=hU.isJordanCurve_frontier
  have hEq:U=TauCeti.filledHull (frontier U)\frontier U:=
    hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hU.isOpen hU.isBounded
  have hCl:closure U=TauCeti.filledHull (frontier U):=
    (congrArg closure hEq).trans hJ.closure_filledHull_sdiff
  have hFull:IsPreconnected (closure U)ᶜ:=by
    rw [hCl]
    exact (TauCeti.isConnected_compl_filledHull (by simp [Complex.rank_real_complex])
      hJ.isCompact.isBounded).isPreconnected
  obtain ⟨x,hx⟩:=hU.nonempty
  obtain ⟨ε,hε,hB⟩:=Metric.isOpen_iff.1 hU.isOpen x hx
  have hn:(closure U).Nontrivial:=by
    refine ⟨x,subset_closure hx,x+(ε/2:ℝ),subset_closure (hB ?_),?_⟩
    · have he:x+((ε/2:ℝ):ℂ)-x=((ε/2:ℝ):ℂ):=by ring
      rw [Metric.mem_ball,dist_eq_norm,he,Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · intro h
      have h0:((ε/2:ℝ):ℂ)=0:=by linear_combination h.symm
      have hn:(ε/2:ℝ)=0:=by exact_mod_cast h0
      linarith
  obtain ⟨φ,Θ,E⟩:=exterior_pair_exists hU.isCompact_closure
      hU.isConnected.isPreconnected.closure hFull hn
  exact E.conn_sdiff isClosed_closure hO hOc hKO


theorem actual_outer_funnel_contour {U Y:Set ℂ}{P:ℂ→ℂ}{h r ε:ℝ}
    (hU:IsOpen U)(hUs:IsSimplyConnected U)(hY:Y⊆U)
    (A:AF Y (outerF U) P h)(hr:0<r)(hrh:r<h)(hrε:r<ε)
    (hInj:∀z∈S h,∀w∈S h,z.im<ε→w.im<ε→P z=P w→∃n:ℤ,w=z+n):
    ∃ V:Set ℂ,TauCeti.IsJordanDomain V∧closure V⊆U∧
      U\closure V=P '' S r∧
      frontier V=(fun t:ℝ=>P ((t:ℂ)+(r:ℂ)*I)) '' Icc 0 1:=by
  let J:ℝ→ℂ:=fun t=>P ((t:ℂ)+(r:ℂ)*I)
  have hJm(t:ℝ):((t:ℂ)+(r:ℂ)*I)∈S h:=by simp [S,hr,hrh]
  have hJc:ContinuousOn J (Icc (0:ℝ) 1):=
    A.diff.continuousOn.comp (by fun_prop) fun t _=>hJm t
  have hJp:J 0=J 1:=by
    dsimp [J]
    have hz:((r:ℂ)*I)∈S h:=by simpa using hJm 0
    simpa [add_comm] using (A.period _ hz).symm
  have hJi:InjOn J (Ico (0:ℝ) 1):=by
    intro s hs t ht he
    obtain ⟨n,hn⟩:=hInj _ (hJm s) _ (hJm t) (by simpa using hrε) (by simpa using hrε) he
    have hreal:=congrArg Complex.re hn
    simp at hreal
    have hnm:(n:ℝ)<1:=by linarith [hs.1,ht.2]
    have hnp:(-1:ℝ)<n:=by linarith [hs.2,ht.1]
    have hn1:n<1:=by exact_mod_cast hnm
    have hn0:-1<n:=by exact_mod_cast hnp
    have hnz:n=0:=by omega
    simpa [hnz] using hreal.symm
  let C:=J '' Icc (0:ℝ) 1
  have hC:TauCeti.IsJordanCurve C:=TauCeti.isJordanCurve_image_Icc zero_lt_one hJc hJp hJi
  let V:=TauCeti.filledHull C\C
  have hVo:IsOpen V:=by
    change IsOpen (TauCeti.filledHull C\C)
    rw [←hC.interior_filledHull];exact isOpen_interior
  have hVb:Bornology.IsBounded V:=(TauCeti.isBounded_filledHull.mpr hC.isCompact.isBounded).subset diff_subset
  have hVFr:frontier V=C:=hC.frontier_filledHull_sdiff
  have hV:TauCeti.IsJordanDomain V:=⟨hVo,hC.isConnected_filledHull_sdiff,hVb,hVFr.symm ▸ hC⟩
  have hCU:C⊆U:=by
    rintro _ ⟨t,ht,rfl⟩
    exact hY (A.maps (hJm t))
  have hVcl:closure V=TauCeti.filledHull C:=hC.closure_filledHull_sdiff
  have hVU:closure V⊆U:=by
    rw [hVcl]
    exact (TauCeti.filledHull_mono hCU).trans (hUs.filledHull_subset hU)
  have hLS:S r⊆S h:=fun z hz=>⟨hz.1,hz.2.trans hrh⟩
  have hLP:IsPreconnected (P '' S r):=
    ((convex_Ioo 0 r).linear_preimage Complex.imCLM.toLinearMap).isPreconnected.image P (A.diff.continuousOn.mono hLS)
  have hLoff:P '' S r⊆Cᶜ:=by
    rintro _ ⟨z,hz,rfl⟩ ⟨t,ht,he⟩
    obtain ⟨n,hn⟩:=hInj _ (hLS hz) _ (hJm t) (hz.2.trans hrε) (by simpa using hrε) he.symm
    have hi:=congrArg Complex.im hn
    simp at hi
    linarith [hz.2]
  obtain ⟨δ,hδ,hLow⟩:=A.low (closure V)ᶜ ⟨closure V,hVU,hV.isCompact_closure,subset_rfl⟩
  let z₀:ℂ:=((min δ r/2:ℝ):ℂ)*I
  have hmin:0<min δ r:=lt_min hδ hr
  have hz₀:z₀∈S r:=by simp [z₀,S,half_pos hmin,(half_lt_self hmin).trans_le (min_le_right _ _)]
  have hzδ:z₀.im<δ:=by simpa [z₀] using (half_lt_self hmin).trans_le (min_le_left _ _)
  have hz₀out:P z₀∉closure V:=hLow _ (hLS hz₀) hzδ
  have hLoutside:P '' S r⊆(closure V)ᶜ:=by
    have hcomp:=hLP.subset_connectedComponentIn (mem_image_of_mem _ hz₀) hLoff
    rcases hC.connectedComponentIn_eq_filledHull_sdiff_or_compl (hLoff (mem_image_of_mem P hz₀)) with he|he
    · rw [he] at hcomp
      exact False.elim (hz₀out (subset_closure (show P z₀∈V from hcomp (mem_image_of_mem P hz₀))))
    · rw [he,←hVcl] at hcomp
      exact hcomp
  have hLsub:P '' S r⊆U\closure V:=by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hY (A.maps (hLS hz)),hLoutside (mem_image_of_mem _ hz)⟩
  have hLo:IsOpen (P '' S r):=by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨z,hz,rfl⟩
    have hd:=((A.diff.mono hLS).analyticAt ((isOpen_S r).mem_nhds hz)).hasStrictDerivAt
    rw [←hd.map_nhds_eq (A.deriv_ne _ (hLS hz))]
    exact image_mem_map ((isOpen_S r).mem_nhds hz)
  have hLclosed:closure (P '' S r)∩(U\closure V)⊆P '' S r:=by
    intro w hw
    obtain ⟨e,he,hB⟩:=Metric.isOpen_iff.1 hU w hw.2.1
    let K:=closedBall w (e/2)
    have hKU:K⊆U:=fun x hx=>hB (closedBall_subset_ball (half_lt_self he) hx)
    obtain ⟨η,hη,hηK⟩:=A.low Kᶜ ⟨K,hKU,isCompact_closedBall _ _,subset_rfl⟩
    let b:=min η r/2
    have hb:0<b:=half_pos (lt_min hη hr)
    have hbr:b<r:=(half_lt_self (lt_min hη hr)).trans_le (min_le_right _ _)
    have hbη:b<η:=(half_lt_self (lt_min hη hr)).trans_le (min_le_left _ _)
    let T:Set ℂ:=Icc (0:ℝ) 1 ×ℂ Icc b r
    have hTc:IsCompact T:=isCompact_Icc.reProdIm isCompact_Icc
    have hTS:T⊆S h:=fun z hz=>⟨hb.trans_le hz.2.1,hz.2.2.trans_lt hrh⟩
    have hImc:IsCompact (P '' T):=hTc.image_of_continuousOn (A.diff.continuousOn.mono hTS)
    have hnear:(P '' S r∩ball w (e/2))⊆P '' T:=by
      rintro _ ⟨⟨z,hz,rfl⟩,hB⟩
      have hzη:b≤z.im:=by
        by_contra! hn
        exact hηK z (hLS hz) (hn.trans hbη) (ball_subset_closedBall hB)
      let n:ℤ:=-⌊z.re⌋
      let v:=z+(n:ℂ)
      have hvT:v∈T:=by
        change v.re∈Icc (0:ℝ) 1∧v.im∈Icc b r
        have hvre:v.re=z.re-(⌊z.re⌋:ℝ):=by simp [v,n,sub_eq_add_neg]
        have hvim:v.im=z.im:=by simp [v]
        rw [hvre,hvim]
        exact ⟨⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one _).le⟩,⟨hzη,hz.2.le⟩⟩
      exact ⟨v,hvT,A.per (hLS hz) n⟩
    have hwcl:w∈closure (P '' S r∩ball w (e/2)):=
      mem_closure_iff_frequently.mpr ((mem_closure_iff_frequently.mp hw.1).and_eventually
        (isOpen_ball.mem_nhds (mem_ball_self (half_pos he))))
    obtain ⟨z,hz,rfl⟩:=closure_minimal hnear hImc.isClosed hwcl
    have hzr:z.im<r:=lt_of_le_of_ne hz.2.2 (by
      intro he
      have hze:z=(z.re:ℂ)+(r:ℂ)*I:=Complex.ext (by simp) (by simp [he])
      have hzC:P z∈C:=⟨z.re,hz.1,congrArg P hze.symm⟩
      exact hw.2.2 (frontier_subset_closure (hVFr.symm ▸ hzC)))
    exact ⟨z,⟨hb.trans_le hz.2.1,hzr⟩,rfl⟩
  have hOutConn:=actual_nested_Jordan_ring_preconnected hU hUs.isPathConnected.isConnected.isPreconnected hV hVU
  have hLfull:U\closure V⊆P '' S r:=hOutConn.subset_of_closure_inter_subset hLo
    ⟨P z₀,hLsub (mem_image_of_mem _ hz₀),mem_image_of_mem _ hz₀⟩ hLclosed
  exact ⟨V,hV,hVU,hLfull.antisymm hLsub,hVFr⟩

end GeneralMultibrot.ActualALOuterFunnelContour
