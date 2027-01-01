/-
Adapted from the independently checked ActualLowAnnularExhaustion proof to
a prescribed positive collar height below the true injectivity limit.
Private general-degree Multibrot. The actual low analytic collar
completely exhausts the genuine inside minus the inner full continuum.
No accidental loss of low annular leaves is allowed when filling.
The actual Jordan separation argument is identical to the checked
ActualLowAnnularJordanCollar; the new relative-closed exhaustion uses
the physical uniform low filter and the exact integer period.
-/
module
public import GeneralMultibrot.ActualLowAnnularExhaustion
public import GeneralMultibrot.CanonicalPhysicalDomainTopology

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
open scoped Real
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.AnalyticStripReflectionBound GeneralMultibrot.BoundedCoverWidth
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.ActualLowAnnularJordanCollar
noncomputable section
namespace GeneralMultibrot.ActualPrimitiveFixedHeightCollar
set_option maxHeartbeats 2300000

theorem actual_complete_fixed_Jordan_collar {K Y:Set ℂ}{φ θ P:ℂ→ℂ}{h:ℝ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nonempty)
    (hY:Y⊆Kᶜ)(E:ExteriorPair K φ θ)(U:UniversalEnd Y (𝓝ˢ K) θ P h)
    {ε y:ℝ}(hy:0<y)(hyh:y<h)(hyε:y<ε)
    (hInj:∀z∈S h,∀w∈S h,z.im<ε→w.im<ε→P z=P w→∃n:ℤ,w=z+n):
    ∃ a:ℝ,0<a∧a<y∧y+a<h∧∃ D:Set ℂ,
      JordanCollar K a (fun z=>P ((y:ℂ)*I+I*z)) D∧
      P '' S y=D\K∧
      frontier D=(fun t:ℝ=>P ((t:ℂ)+(y:ℂ)*I)) '' Icc 0 1∧
      (∀z∈S y,∀w∈S y,P z=P w→∃n:ℤ,w=z+n):=by
  let a:=min y (min (h-y) (ε-y))/2
  have ha:0<a:=half_pos (lt_min hy (lt_min (sub_pos.mpr hyh) (sub_pos.mpr hyε)))
  have hay:a<y:=by dsimp [a];linarith [min_le_left y (min (h-y) (ε-y))]
  have hyah:y+a<h:=by dsimp [a];linarith [min_le_right y (min (h-y) (ε-y)),min_le_left (h-y) (ε-y)]
  have hyaε:y+a<ε:=by dsimp [a];linarith [min_le_right y (min (h-y) (ε-y)),min_le_right (h-y) (ε-y)]
  let J:ℝ→ℂ:=fun t=>P ((t:ℂ)+(y:ℂ)*I)
  have hJm(t:ℝ):((t:ℂ)+(y:ℂ)*I)∈S h:=by simp [S,hy,hyh]
  have hJc:ContinuousOn J (Icc (0:ℝ) 1):=U.af.diff.continuousOn.comp (by fun_prop) fun t _=>hJm t
  have hJp:J 0=J 1:=by
    dsimp [J]
    have hz:((y:ℂ)*I)∈S h:=by simpa using hJm 0
    simpa [add_comm] using (U.af.period _ hz).symm
  have hJi:InjOn J (Ico (0:ℝ) 1):=by
    intro s hs t ht he
    obtain ⟨n,hn⟩:=hInj _ (hJm s) _ (hJm t) (by simpa using hyε) (by simpa using hyε) he
    have hr:=congrArg Complex.re hn
    simp at hr
    have hnm:(n:ℝ)<1:=by linarith [hs.1,ht.2]
    have hnp:(-1:ℝ)<n:=by linarith [hs.2,ht.1]
    have hn1:n<1:=by exact_mod_cast hnm
    have hn0:-1<n:=by exact_mod_cast hnp
    have hnz:n=0:=by omega
    simpa [hnz] using hr.symm
  let C:=J '' Icc (0:ℝ) 1
  have hC:TauCeti.IsJordanCurve C:=TauCeti.isJordanCurve_image_Icc zero_lt_one hJc hJp hJi
  let D:=TauCeti.filledHull C\C
  have hDo:IsOpen D:=by
    change IsOpen (TauCeti.filledHull C\C)
    rw [←hC.interior_filledHull];exact isOpen_interior
  have hDb:Bornology.IsBounded D:=(TauCeti.isBounded_filledHull.mpr hC.isCompact.isBounded).subset diff_subset
  have hDFr:frontier D=C:=hC.frontier_filledHull_sdiff
  have hD:TauCeti.IsJordanDomain D:=⟨hDo,hC.isConnected_filledHull_sdiff,hDb,hDFr.symm ▸ hC⟩
  have hDK:K⊆D:=by
    intro p hp
    obtain ⟨lam,hlam,hNorm⟩:=E.phi_norm
    have hwn:wind J p=(-1:ℂ):=U.physical_winding (fun w hw=>E.theta_maps (hY hw))
      (fun w hw=>E.right _ (hY hw)) E.phi_diff (fun w hw he=>E.phi_maps hw (he ▸ hp)) hlam hNorm y hy hyh
    have hOff:p∉C:=by
      rintro ⟨t,ht,rfl⟩
      exact hY (U.af.maps (hJm t)) hp
    exact actual_inside_of_nonzero_winding hJc hJp hC hOff (by rw [hwn];norm_num)
  let q:ℂ→ℂ:=fun z=>P ((y:ℂ)*I+I*z)
  let B:=stripBand (-a) a
  have hb(z:ℂ)(hz:z∈B):((y:ℂ)*I+I*z)∈S h:=by
    change 0<((y:ℂ)*I+I*z).im∧((y:ℂ)*I+I*z).im<h
    simp
    constructor <;> linarith [hz.1,hz.2,hay,hyah]
  have hbε(z:ℂ)(hz:z∈B):((y:ℂ)*I+I*z).im<ε:=by simp;linarith [hz.2,hyaε]
  have hqd:DifferentiableOn ℂ q B:=U.af.diff.comp (by fun_prop) hb
  have hqne:∀z∈B,deriv q z≠0:=by
    intro z hz
    have hd:=((U.af.diff.differentiableAt ((isOpen_S h).mem_nhds (hb z hz))).hasDerivAt.comp z
      (((hasDerivAt_id' z).const_mul I).const_add ((y:ℂ)*I)))
    change deriv (fun z=>P ((y:ℂ)*I+I*z)) z≠0
    rw [show deriv (fun z=>P ((y:ℂ)*I+I*z)) z=deriv P ((y:ℂ)*I+I*z)*I by
      simpa [Function.comp_def] using hd.deriv]
    exact mul_ne_zero (U.af.deriv_ne _ (hb z hz)) I_ne_zero
  have hqper:∀z∈B,q (z+I)=q z:=by
    intro z hz
    have he:((y:ℂ)*I+I*(z+I))=((y:ℂ)*I+I*z)+(-1:ℤ):=by push_cast;linear_combination I_sq
    change P ((y:ℂ)*I+I*(z+I))=P ((y:ℂ)*I+I*z)
    rw [he,U.af.per (hb z hz)]
  have hqfib:∀z∈B,∀w∈B,q z=q w→∃n:ℤ,w=z+(n:ℂ)*I:=by
    intro z hz w hw he
    obtain ⟨n,hn⟩:=hInj _ (hb z hz) _ (hb w hw) (hbε z hz) (hbε w hw) he
    refine ⟨-n,mul_left_cancel₀ I_ne_zero ?_⟩
    push_cast at hn ⊢
    calc
      I*w=I*z+(n:ℂ):=by linear_combination hn
      _=I*(z+(-(n:ℂ))*I):=by linear_combination (n:ℂ)*I_sq
  have hAxis:∀t:ℝ,q ((t:ℂ)*I)∈C:=by
    intro t
    let n:ℤ:=⌊-t⌋
    let s:ℝ:=-t-(n:ℝ)
    have hs:s∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one _).le⟩
    refine ⟨s,hs,?_⟩
    change P ((s:ℂ)+(y:ℂ)*I)=P ((y:ℂ)*I+I*((t:ℂ)*I))
    have he:((y:ℂ)*I+I*((t:ℂ)*I))=((s:ℂ)+(y:ℂ)*I)+(n:ℂ):=by dsimp [s];push_cast;linear_combination (t:ℂ)*I_sq
    rw [he,U.af.per (hJm s)]
  have hCq:C⊆q '' {z:ℂ|z.re=0}:=by
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨(-t:ℂ)*I,by simp,?_⟩
    change P ((y:ℂ)*I+I*((-t:ℂ)*I))=P ((t:ℂ)+(y:ℂ)*I)
    congr 1
    push_cast;linear_combination -(t:ℂ)*I_sq
  -- Work first on the entire low original strip below the contour.
  let L:=S y
  have hLS:L⊆S h:=fun z hz=>⟨hz.1,hz.2.trans hyh⟩
  have hLP: IsPreconnected (P '' L):=
    ((convex_Ioo 0 y).linear_preimage Complex.imCLM.toLinearMap).isPreconnected.image P (U.af.diff.continuousOn.mono hLS)
  have hLoff:P '' L⊆Cᶜ:=by
    rintro _ ⟨z,hz,rfl⟩ ⟨t,ht,he⟩
    obtain ⟨n,hn⟩:=hInj _ (hLS hz) _ (hJm t) (hz.2.trans hyε) (by simpa using hyε) he.symm
    have hi:=congrArg Complex.im hn
    simp at hi
    linarith [hz.2]
  have hLmeets:(P '' L∩D).Nonempty:=by
    obtain ⟨δ,hδ,hδD⟩:=U.af.low D (hDo.mem_nhdsSet.mpr hDK)
    let z:ℂ:=((min δ y/2:ℝ):ℂ)*I
    have hsmall:0<min δ y:=lt_min hδ hy
    have hz:z∈L:=by simp [z,L,S,half_pos hsmall,(half_lt_self hsmall).trans_le (min_le_right _ _)]
    have hzδ:z.im<δ:=by simpa [z] using (half_lt_self hsmall).trans_le (min_le_left _ _)
    exact ⟨P z,mem_image_of_mem _ hz,hδD z (hLS hz) hzδ⟩
  obtain ⟨u,hu,huD⟩:=hLmeets
  have hLinside:P '' L⊆D:=by
    have hcomp:=hLP.subset_connectedComponentIn hu hLoff
    rwa [←hC.filledHull_sdiff_eq_connectedComponentIn huD] at hcomp
  have hqLeft:MapsTo q (stripBand (-a) 0) D:=by
    intro z hz
    have hzL:((y:ℂ)*I+I*z)∈L:=by
      change 0<((y:ℂ)*I+I*z).im∧((y:ℂ)*I+I*z).im<y
      simp;constructor <;> linarith [hz.1,hz.2,hay]
    exact hLinside (mem_image_of_mem _ hzL)
  let R:=verticalStrip a
  have hRsub:R⊆B:=fun z hz=>⟨(neg_lt_zero.mpr ha).trans hz.1,hz.2⟩
  have hRc:IsPreconnected (q '' R):=(stripBand_convex 0 a).isPreconnected.image _ (hqd.continuousOn.mono hRsub)
  have hRoff:q '' R⊆Cᶜ:=by
    rintro _ ⟨z,hz,rfl⟩ hc
    obtain ⟨w,hw,he⟩:=hCq hc
    have hwB:w∈B:=by change w.re=0 at hw;change -a<w.re∧w.re<a;simp [hw,ha]
    obtain ⟨n,hn⟩:=hqfib _ hwB _ (hRsub hz) he
    have hr:=congrArg Complex.re hn
    have hw0:w.re=0:=hw
    simp [Complex.mul_re,hw0] at hr
    exact hz.1.ne' hr
  have hqRight:MapsTo q R (closure D)ᶜ:=by
    let z:ℂ:=((a/2:ℝ):ℂ)
    have hz:z∈R:=by simp [z,R,verticalStrip,half_pos ha,half_lt_self ha]
    have hpcomp:=hRc.subset_connectedComponentIn (mem_image_of_mem _ hz) hRoff
    rcases hC.connectedComponentIn_eq_filledHull_sdiff_or_compl (hRoff (mem_image_of_mem _ hz)) with he|he
    · rw [he] at hpcomp
      exfalso
      have hBall: q '' B⊆closure D:=by
        rintro _ ⟨w,hw,rfl⟩
        rcases lt_trichotomy w.re 0 with hn|hn|hn
        · exact subset_closure (hqLeft ⟨hw.1,hn⟩)
        · have hw':w=(w.im:ℂ)*I:=Complex.ext (by simp [hn]) (by simp)
          rw [hw']
          apply frontier_subset_closure
          rw [hDFr];exact hAxis w.im
        · exact subset_closure (hpcomp (mem_image_of_mem _ ⟨hn,hw.2⟩))
      have h0:(0:ℂ)∈B:=by simp [B,stripBand,ha]
      have hN:q '' B∈𝓝 (q 0):=by
        have hA:AnalyticAt ℂ q 0:=hqd.analyticAt ((stripBand_open _ _).mem_nhds h0)
        have hrs:=hA.hasStrictDerivAt
        rw [←hrs.map_nhds_eq (hqne _ h0)]
        exact image_mem_map ((stripBand_open _ _).mem_nhds h0)
      have hIn:q 0∈interior (closure D):=mem_interior_iff_mem_nhds.mpr (mem_of_superset hN hBall)
      have hEq:interior (closure D)=D:=by
        change interior (closure (TauCeti.filledHull C\C))=TauCeti.filledHull C\C
        rw [hC.closure_filledHull_sdiff,hC.interior_filledHull]
      rw [hEq] at hIn
      have hq0:q 0∈C:=by simpa using hAxis 0
      exact hIn.2 hq0
    · rw [he,←hC.closure_filledHull_sdiff] at hpcomp
      exact fun w hw=>hpcomp (mem_image_of_mem _ hw)

  have hLavoid:P '' L⊆D\K:=by
    rintro w ⟨z,hz,rfl⟩
    exact ⟨hLinside (mem_image_of_mem P hz),hY (U.af.maps (hLS hz))⟩
  have hLo:IsOpen (P '' L):=by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨z,hz,rfl⟩
    have hd:=((U.af.diff.mono hLS).analyticAt ((isOpen_S y).mem_nhds hz)).hasStrictDerivAt
    rw [←hd.map_nhds_eq (U.af.deriv_ne _ (hLS hz))]
    exact image_mem_map ((isOpen_S y).mem_nhds hz)
  have hLclosed:closure (P '' L)∩(D\K)⊆P '' L:=by
    intro w hw
    -- Pick an actual closed ball around w disjoint from K, then the
    -- uniform low end excludes that ball below a positive height.
    obtain ⟨r,hr,hDis⟩:=Metric.isOpen_iff.1 hK.isClosed.isOpen_compl w hw.2.2
    let V:=(closedBall w (r/2))ᶜ
    have hVo:IsOpen V:=isClosed_closedBall.isOpen_compl
    have hKV:K⊆V:=fun x hx hB=>hDis (closedBall_subset_ball (half_lt_self hr) hB) hx
    obtain ⟨δ,hδ,hδV⟩:=U.af.low V (hVo.mem_nhdsSet.mpr hKV)
    let b:=min δ y/2
    have hb:0<b:=half_pos (lt_min hδ hy)
    have hby:b<y:=(half_lt_self (lt_min hδ hy)).trans_le (min_le_right _ _)
    have hbδ:b<δ:=(half_lt_self (lt_min hδ hy)).trans_le (min_le_left _ _)
    let T:Set ℂ:=Icc (0:ℝ) 1 ×ℂ Icc b y
    have hTc:IsCompact T:=isCompact_Icc.reProdIm isCompact_Icc
    have hTS:T⊆S h:=fun z hz=>⟨hb.trans_le hz.2.1,hz.2.2.trans_lt hyh⟩
    have hImc:IsCompact (P '' T):=hTc.image_of_continuousOn (U.af.diff.continuousOn.mono hTS)
    have hnear:(P '' L∩ball w (r/2))⊆P '' T:=by
      rintro _ ⟨⟨z,hz,rfl⟩,hB⟩
      have hzδ:b≤z.im:=by
        by_contra! hn
        exact hδV z (hLS hz) (hn.trans hbδ) (ball_subset_closedBall hB)
      let n:ℤ:=-⌊z.re⌋
      let v:=z+(n:ℂ)
      have hvT:v∈T:=by
        change v.re∈Icc (0:ℝ) 1∧v.im∈Icc b y
        have hvre:v.re=z.re-(⌊z.re⌋:ℝ):=by simp [v,n,sub_eq_add_neg]
        have hvim:v.im=z.im:=by simp [v]
        rw [hvre,hvim]
        exact ⟨⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one _).le⟩,⟨hzδ,hz.2.le⟩⟩
      exact ⟨v,hvT,U.af.per (hLS hz) n⟩
    have hwcl:w∈closure (P '' L∩ball w (r/2)):=
      mem_closure_iff_frequently.mpr ((mem_closure_iff_frequently.mp hw.1).and_eventually
        (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))))
    have hwT:w∈P '' T:=closure_minimal hnear hImc.isClosed hwcl
    obtain ⟨z,hz,rfl⟩:=hwT
    have hzy:z.im<y:=lt_of_le_of_ne hz.2.2 (by
      intro he
      have hze:z=(z.re:ℂ)+(y:ℂ)*I:=Complex.ext (by simp) (by simp [he])
      have hzC:P z∈C:=⟨z.re,hz.1,congrArg P hze.symm⟩
      exact hw.2.1.2 hzC)
    exact ⟨z,⟨hb.trans_le hz.2.1,hzy⟩,rfl⟩
  have hDKconn:=E.conn_sdiff hK.isClosed hDo hD.isConnected.isPreconnected hDK
  have hLfull:D\K⊆P '' L:=hDKconn.subset_of_closure_inter_subset hLo
    ⟨u,hLavoid hu,hu⟩ hLclosed
  have hLeq:P '' S y=D\K:=hLavoid.antisymm hLfull
  refine ⟨a,ha,hay,hyah,D,⟨ha,hD,hDK,?_,hqd,hqne,hqper,hqfib,hqLeft,?_,hqRight⟩,hLeq,hDFr,?_⟩
  · exact fun z hz=>hY (U.af.maps (hb z hz))
  · intro t;rw [hDFr];exact hAxis t
  · intro z hz w hw he
    exact hInj _ (hLS hz) _ (hLS hw) (hz.2.trans hyε) (hw.2.trans hyε) he

end GeneralMultibrot.ActualPrimitiveFixedHeightCollar

namespace GeneralMultibrot.ActualPrimitiveFixedHeightCollar

/-- The entire lower half is genuinely embedded modulo the marked
period, and different marked lower halves are disjoint. -/
theorem actual_sys_half_distinct {ι:Type}{Y:Set ℂ}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h){i j:ι}{z w:ℂ}(hz:z∈S (h i/2))(hw:w∈S (h j/2))
    (he:P i z=P j w):i=j:=by
  obtain ⟨T,T',Q,hQ⟩ := (H.af i).exists_lift (H.af j) (half_sub (H.pos i) hz) (half_sub (H.pos j) hw) he
  exact (H.triv Q hz (hQ.symm ▸ hw)).1

theorem actual_sys_half_fibers {ι:Type}{Y:Set ℂ}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h)(i:ι){z w:ℂ}(hz:z∈S (h i/2))(hw:w∈S (h i/2))
    (he:P i z=P i w):∃n:ℤ,w=z+n:=by
  obtain ⟨T,T',Q,hQ⟩ := (H.af i).exists_lift (H.af i) (half_sub (H.pos i) hz) (half_sub (H.pos i) hw) he
  obtain ⟨_,n,hn⟩ := H.triv Q hz (hQ.symm ▸ hw)
  exact ⟨n,hQ.symm.trans (hn _ (half_sub (H.pos i) hz))⟩

/-- For any specified y below the actual funnel half-height the
whole physical lower collar plus its full compact core is literally
one actual Jordan domain. Its frontier is the genuine level circle. -/
theorem actual_sys_funnel_at {ι:Type}{Y K:Set ℂ}{F:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y F P h)(i:ι)(hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nonempty)
    (hY:Y⊆Kᶜ){φ θ:ℂ→ℂ}(E:ExteriorPair K φ θ)
    (U:UniversalEnd Y (𝓝ˢ K) θ (P i) (h i))
    {y:ℝ}(hy:0<y)(hyh:y<h i/2):
    ∃ D:Set ℂ,TauCeti.IsJordanDomain D∧D=K∪P i '' S y∧
      frontier D=(fun t:ℝ=>P i ((t:ℂ)+(y:ℂ)*I)) '' Icc 0 1∧K⊆D:=by
  obtain ⟨a,ha,hay,hyah,D,J,hEx,hC,hFib⟩:=actual_complete_fixed_Jordan_collar hK hKc hKn hY E U
    hy (hyh.trans (half_lt_self (H.pos i))) hyh
    (fun z hz w hw hz' hw' he=>actual_sys_half_fibers H i ⟨hz.1,hz'⟩ ⟨hw.1,hw'⟩ he)
  have hDE:D=K∪P i '' S y:=by
    rw [hEx]
    ext z
    constructor
    · intro hz
      by_cases hk:z∈K
      · exact Or.inl hk
      · exact Or.inr ⟨hz,hk⟩
    · rintro (hz|hz)
      · exact J.inner hz
      · exact hz.1
  exact ⟨D,J.jordan,hDE,hC,J.inner⟩

end GeneralMultibrot.ActualPrimitiveFixedHeightCollar

namespace GeneralMultibrot.ActualPrimitiveFixedHeightCollar

/-- Pulling a true embedded target half-annulus back through a genuine
finite cover preserves the exact lower-half source fibers. The
potential n/e ambiguity is ruled out by analytic lifting uniqueness
at sufficiently low physical points, where the source's own ideal-end
marking already has exactly its integer fibers. -/
theorem actual_return_cover_half_fibers {X Y:Set ℂ}{N M:Filter ℂ}
    {P Q F T R:ℂ→ℂ}{h k:ℝ}{e:ℤ}
    (A:AF X N P h)(B:AF Y M Q k)(hX:IsOpen X)
    (Fd:DifferentiableOn ℂ F X)(Fder:∀z∈X,deriv F z≠0)
    (Td:DifferentiableOn ℂ T (S h))(Rd:DifferentiableOn ℂ R (S k))
    (Tm:MapsTo T (S h) (S k))(Rm:MapsTo R (S k) (S h))
    (hRT:∀z∈S h,R (T z)=z)(hTR:∀z∈S k,T (R z)=z)
    (hComm:∀z∈S h,Q (T z)=F (P z))
    (Tper:∀z∈S h,∀n:ℤ,T (z+n)=T z+(e*n:ℤ))
    (Tlow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε)
    (Rlow:∀ε>0,∃δ>0,∀z∈S k,z.im<δ→(R z).im<ε)
    (hQFib:∀z∈S (k/2),∀w∈S (k/2),Q z=Q w→∃n:ℤ,w=z+n)
    {z w:ℂ}(hz:z∈S h)(hw:w∈S h)
    (hzT:T z∈S (k/2))(hwT:T w∈S (k/2))(he:P z=P w):
    ∃n:ℤ,w=z+n:=by
  obtain ⟨n,hn⟩:=hQFib _ hzT _ hwT (by rw [hComm z hz,hComm w hw,he])
  let V:ℂ→ℂ:=fun u=>R (T u+(n:ℂ))
  have hShift:MapsTo (fun u:ℂ=>T u+(n:ℂ)) (S h) (S k):=fun u hu=>
    CanonicalIdeal.add_mem (Tm hu) n
  have hVm:MapsTo V (S h) (S h):=Rm.comp hShift
  have hVd:DifferentiableOn ℂ V (S h):=Rd.comp (Td.add_const _) hShift
  have hVeq:V z=w:=by dsimp [V];rw [←hn,hRT _ hw]
  have hCoin:∀u∈S h,F (P (V u))=F (P u):=by
    intro u hu
    rw [←hComm _ (hVm hu)]
    change Q (T (R (T u+(n:ℂ))))=F (P u)
    rw [hTR _ (hShift hu),B.per (Tm hu),hComm u hu]
  have hLocal:∀u∈S h,∃O:Set ℂ,IsOpen O∧P u∈O∧InjOn F O:=by
    intro u hu
    have hx:P u∈X:=A.maps hu
    have hder:HasStrictDerivAt F (deriv F (P u)) (P u):=
      (Fd.analyticAt (hX.mem_nhds hx)).hasStrictDerivAt
    let G:=(hder.hasStrictFDerivAt_equiv (Fder _ hx)).toOpenPartialHomeomorph F
    exact ⟨G.source,G.open_source,(hder.hasStrictFDerivAt_equiv (Fder _ hx)).mem_toOpenPartialHomeomorph_source,G.injOn⟩
  have hAll:∀u∈S h,P u=P (V u):=
    local_lift_eq (GeneralMultibrot.CanonicalStripAutomorphism.convex_S h).isPreconnected A.diff.continuousOn
      (A.diff.continuousOn.comp hVd.continuousOn hVm) hLocal (fun u hu=>(hCoin u hu).symm)
      hz (hVeq.symm ▸ he)
  obtain ⟨ε,hε,hFib⟩:=A.inj
  obtain ⟨δ,hδ,hRlo⟩:=Rlow ε hε
  obtain ⟨τ,hτ,hTlo⟩:=Tlow δ hδ
  let b:=min h (min ε τ)/2
  have hb:0<b:=half_pos (lt_min A.h_pos (lt_min hε hτ))
  have hbh:b<h:=by dsimp [b];linarith [min_le_left h (min ε τ),A.h_pos]
  have hbε:b<ε:=by dsimp [b];linarith [min_le_right h (min ε τ),min_le_left ε τ]
  have hbτ:b<τ:=by dsimp [b];linarith [min_le_right h (min ε τ),min_le_right ε τ]
  let u:ℂ:=(b:ℂ)*I
  have hu:u∈S h:=by simpa [u,S] using And.intro hb hbh
  have hvlo:(V u).im<ε:=hRlo _ (hShift hu) (by simpa [u] using hTlo u hu (by simpa [u] using hbτ))
  obtain ⟨m,hm⟩:=hFib u hu (V u) (hVm hu) (by simpa [u] using hbε) hvlo (hAll u hu)
  have h1:T (V u)=T u+(n:ℂ):=hTR _ (hShift hu)
  rw [hm,Tper u hu m] at h1
  have hnm:(e*m:ℤ)=n:=by exact_mod_cast (add_left_cancel h1)
  refine ⟨m,?_⟩
  have hT1:T (z+(m:ℂ))=T w:=by rw [Tper z hz m,hnm,hn]
  rw [←hRT _ hw,←hT1,hRT _ (CanonicalIdeal.add_mem hz m)]

end GeneralMultibrot.ActualPrimitiveFixedHeightCollar
