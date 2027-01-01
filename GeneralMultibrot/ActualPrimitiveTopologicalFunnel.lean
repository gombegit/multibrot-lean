/- Actual filled Jordan funnel from a continuous open periodically
marked low collar. It does not require the low chart to be holomorphic
or the inner full compactum to be locally connected. Relative
compact-exhaustion gives the exact frontier, and Jordan separation
identifies the whole bounded component. -/
module
public import GeneralMultibrot.CanonicalQuadCore
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Jordan.Domain
public import GeneralMultibrot.TauCeti.Analysis.Complex.PlaneSeparation.Inside
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Interval
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
namespace GeneralMultibrot.ActualPrimitiveTopologicalFunnel
set_option maxHeartbeats 3500000

theorem actual_topological_funnel {K:Set ℂ}{P:ℂ→ℂ}{h y:ℝ}
    (hK:IsCompact K)(hKn:K.Nonempty)(hy:0<y)(hyh:y<h)
    (hPc:ContinuousOn P (S h))(hOff:MapsTo P (S h) Kᶜ)
    (hPer:∀z∈S h,∀n:ℤ,P (z+n)=P z)
    (hFib:∀z∈S h,∀w∈S h,z.im≤y→w.im≤y→P z=P w→∃n:ℤ,w=z+n)
    (hOpen:IsOpen (P '' S y))
    (hLow:∀O:Set ℂ,IsOpen O→K⊆O→∃δ>0,∀z∈S h,z.im<δ→P z∈O)
    (hOnto:∃O:Set ℂ,IsOpen O∧K⊆O∧O\K⊆P '' S y):
    let D:=K∪P '' S y
    TauCeti.IsJordanDomain D∧
      frontier D=(fun t:ℝ=>P ((t:ℂ)+(y:ℂ)*I)) '' Icc 0 1:=by
  let J:ℝ→ℂ:=fun t=>P ((t:ℂ)+(y:ℂ)*I)
  let C:=J '' Icc (0:ℝ) 1
  let L:=P '' S y
  let D:=K∪L
  have hLS:S y⊆S h:=fun z hz=>⟨hz.1,hz.2.trans hyh⟩
  have hJm(t:ℝ):((t:ℂ)+(y:ℂ)*I)∈S h:=by simp[S,hy,hyh]
  have hJc:ContinuousOn J (Icc (0:ℝ) 1):=hPc.comp (by fun_prop) fun t _=>hJm t
  have hJp:J 0=J 1:=by
    have hz:((y:ℂ)*I)∈S h:=by simpa using hJm 0
    simpa[J,add_comm] using (hPer _ hz 1).symm
  have hJi:InjOn J (Ico (0:ℝ) 1):=by
    intro a ha b hb he
    obtain ⟨n,hn⟩:=hFib _ (hJm a) _ (hJm b) (by simp) (by simp) he
    have hRe:=congrArg Complex.re hn
    simp at hRe
    have hn1:n<1:=by exact_mod_cast (show (n:ℝ)<1 by linarith[ha.1,hb.2])
    have hn0:-1<n:=by exact_mod_cast (show (-1:ℝ)<n by linarith[ha.2,hb.1])
    have hnz:n=0:=by omega
    simpa[hnz] using hRe.symm
  have hC:TauCeti.IsJordanCurve C:=TauCeti.isJordanCurve_image_Icc zero_lt_one hJc hJp hJi
  obtain ⟨O,hOo,hKO,hOL⟩:=hOnto
  have hOD:O⊆D:=by
    intro z hz
    by_cases h:z∈K
    · exact Or.inl h
    · exact Or.inr (hOL ⟨hz,h⟩)
  have hDo:IsOpen D:=by
    rw[show D=O∪L from subset_antisymm (union_subset (hKO.trans subset_union_left) subset_union_right)
      (union_subset hOD subset_union_right)]
    exact hOo.union hOpen
  have hCoff:Disjoint C D:=by
    apply disjoint_left.2
    rintro _ ⟨t,ht,rfl⟩ (hzK|hzL)
    · exact hOff (hJm t) hzK
    · obtain ⟨u,hu,he⟩:=hzL
      obtain ⟨n,hn⟩:=hFib _ (hLS hu) _ (hJm t) hu.2.le (by simp) he
      have hh:=congrArg Complex.im hn
      simp at hh
      linarith[hu.2]
  have hBound:Bornology.IsBounded D:=by
    obtain ⟨B,hKB⟩:=hK.isBounded.exists_norm_le
    let W:Set ℂ:=ball 0 (max 1 B+1)
    have hW:IsOpen W:=isOpen_ball
    have hKW:K⊆W:=fun z hz=>mem_ball_zero_iff.2 ((hKB z hz).trans_lt (by linarith[le_max_right (1:ℝ) B]))
    obtain ⟨δ,hδ,hL⟩:=hLow W hW hKW
    let b:=min δ y/2
    have hb:0<b:=half_pos (lt_min hδ hy)
    have hbδ:b<δ:=(half_lt_self (lt_min hδ hy)).trans_le (min_le_left _ _)
    let T:Set ℂ:=Icc (0:ℝ) 1 ×ℂ Icc b y
    have hT:IsCompact T:=isCompact_Icc.reProdIm isCompact_Icc
    have hTS:T⊆S h:=fun z hz=>⟨hb.trans_le (mem_reProdIm.1 hz).2.1,(mem_reProdIm.1 hz).2.2.trans_lt hyh⟩
    have hPT:IsCompact (P '' T):=hT.image_of_continuousOn (hPc.mono hTS)
    have hLbound:L⊆W∪P '' T:=by
      rintro _ ⟨z,hz,rfl⟩
      by_cases h:z.im<b
      · exact Or.inl (hL z (hLS hz) (h.trans hbδ))
      · let n:ℤ:=-⌊z.re⌋
        let v:=z+(n:ℂ)
        have hv:v∈T:=by
          change v∈T
          apply mem_reProdIm.2
          refine ⟨?_,by simp[v];exact ⟨le_of_not_gt h,hz.2.le⟩⟩
          have he:v.re=z.re-(⌊z.re⌋:ℝ):=by simp[v,n,sub_eq_add_neg]
          rw[he]
          exact ⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one _).le⟩
        exact Or.inr ⟨v,hv,hPer _ (hLS hz) n⟩
    exact (isBounded_ball.union hPT.isBounded).subset (union_subset (hKW.trans subset_union_left) hLbound)
  have hCcl:C⊆closure D:=by
    rintro _ ⟨t,ht,rfl⟩
    have hcl:((t:ℂ)+(y:ℂ)*I)∈closure (S y):=by
      change ((t:ℂ)+(y:ℂ)*I)∈closure (im⁻¹'Ioo 0 y)
      rw[Complex.closure_preimage_im,closure_Ioo hy.ne]
      simp[hy.le]
    have hP:=hPc.continuousAt ((isOpen_S h).mem_nhds (hJm t))
    exact closure_mono subset_union_right (mem_closure_image hP hcl)
  have hLrel:closure L∩Kᶜ⊆L∪C:=by
    intro w hw
    obtain ⟨r,hr,hDis⟩:=Metric.isOpen_iff.1 hK.isClosed.isOpen_compl w hw.2
    let V:=(closedBall w (r/2))ᶜ
    have hVo:IsOpen V:=isClosed_closedBall.isOpen_compl
    have hKV:K⊆V:=fun x hx hB=>hDis (closedBall_subset_ball (half_lt_self hr) hB) hx
    obtain ⟨δ,hδ,hL⟩:=hLow V hVo hKV
    let b:=min δ y/2
    have hb:0<b:=half_pos (lt_min hδ hy)
    have hbδ:b<δ:=(half_lt_self (lt_min hδ hy)).trans_le (min_le_left _ _)
    let T:Set ℂ:=Icc (0:ℝ) 1 ×ℂ Icc b y
    have hT:IsCompact T:=isCompact_Icc.reProdIm isCompact_Icc
    have hTS:T⊆S h:=fun z hz=>⟨hb.trans_le (mem_reProdIm.1 hz).2.1,(mem_reProdIm.1 hz).2.2.trans_lt hyh⟩
    have hPT:IsCompact (P '' T):=hT.image_of_continuousOn (hPc.mono hTS)
    have hNear:L∩ball w (r/2)⊆P '' T:=by
      rintro _ ⟨⟨z,hz,rfl⟩,hwB⟩
      have hzlo:b≤z.im:=by
        by_contra! he
        exact hL z (hLS hz) (he.trans hbδ) (ball_subset_closedBall hwB)
      let n:ℤ:=-⌊z.re⌋
      let v:=z+(n:ℂ)
      have hv:v∈T:=by
        apply mem_reProdIm.2
        refine ⟨?_,by simp[v];exact ⟨hzlo,hz.2.le⟩⟩
        have he:v.re=z.re-(⌊z.re⌋:ℝ):=by simp[v,n,sub_eq_add_neg]
        rw[he]
        exact ⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one _).le⟩
      exact ⟨v,hv,hPer _ (hLS hz) n⟩
    have hwCL:w∈closure (L∩ball w (r/2)):=by
      apply mem_closure_iff_nhds.2
      intro O hO
      obtain ⟨z,hzO,hzL⟩:=mem_closure_iff_nhds.1 hw.1 _ (inter_mem hO (ball_mem_nhds _ (half_pos hr)))
      exact ⟨z,hzO.1,⟨hzL,hzO.2⟩⟩
    have hwPT:w∈P '' T:=(hPT.isClosed.closure_subset_iff.2 hNear) hwCL
    obtain ⟨z,hz,rfl⟩:=hwPT
    rcases lt_or_eq_of_le (mem_reProdIm.1 hz).2.2 with hlt|he
    · exact Or.inl ⟨z,⟨hb.trans_le (mem_reProdIm.1 hz).2.1,hlt⟩,rfl⟩
    · refine Or.inr ⟨z.re,(mem_reProdIm.1 hz).1,?_⟩
      change P ((z.re:ℂ)+(y:ℂ)*I)=P z
      congr 1
      apply Complex.ext
      · simp
      · simpa only[add_im,ofReal_im,mul_im,I_re,I_im,mul_zero,mul_one,zero_add,add_zero,ofReal_re] using he.symm
  have hDcl:closure D⊆D∪C:=by
    intro z hz
    rw[show D=K∪L from rfl,closure_union,hK.isClosed.closure_eq] at hz
    rcases hz with hzK|hzL
    · exact Or.inl (Or.inl hzK)
    · by_cases h:z∈K
      · exact Or.inl (Or.inl h)
      · rcases hLrel ⟨hzL,h⟩ with hL|hC
        · exact Or.inl (Or.inr hL)
        · exact Or.inr hC
  have hFr:frontier D=C:=by
    rw[hDo.frontier_eq]
    refine subset_antisymm ?_ (fun z hz=>⟨hCcl hz,fun hzD=>disjoint_left.1 hCoff hz hzD⟩)
    exact fun z hz=>(hDcl hz.1).resolve_left hz.2
  have hCJ:TauCeti.IsJordanCurve (frontier D):=hFr.symm▸hC
  have hDE:D=TauCeti.filledHull C\C:=by
    simpa only[hFr] using hCJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hDo hBound
  refine ⟨⟨hDo,?_,hBound,hCJ⟩,hFr⟩
  change IsConnected D
  rw[hDE];exact hC.isConnected_filledHull_sdiff

end GeneralMultibrot.ActualPrimitiveTopologicalFunnel
