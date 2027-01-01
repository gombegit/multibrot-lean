/- Actual parametrization of Γ_l with its entire finite set of
landing parameters and true one-sided external ray labels. -/
module
public import GeneralMultibrot.UnboundedActualCenterCurve
public import GeneralMultibrot.UnboundedActualCenterCapChart
public import GeneralMultibrot.ActualOrderedReturnRayOrbit
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.UnboundedActualCenterCurve
open GeneralMultibrot.UnboundedActualCapJordanPower
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualSectorJordanApproach
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrderedReturnRayOrbit GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualCompletedBoundaryLifts
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PullbackTailPersistence
namespace GeneralMultibrot.UnboundedActualCenterCurveLabel
set_option maxHeartbeats 3400000

/-- The physical center curve marking needed for the subsequent
actual moving-ray transport, in height coordinates rather than
artificial degree-two depth coordinates. -/
structure CenterCurve {d:ℕ} (hd:2≤d) (c:ℂ) (m:ℕ) (a b:ℝ) (q:ℂ) (U:Set ℂ) (J:ℝ→ℂ) (T:Set ℝ):Prop where
  cont:ContinuousOn J (Icc 0 1)
  closed:J 0=J 1
  inj:InjOn J (Ico 0 1)
  frontier:J '' Icc 0 1=frontier U
  fin:T.Finite
  base:T⊆Ioo 0 1
  atVertex:∀t∈T,(criticalIter d c)^[m] (J t)=q
  off:∀t∈Icc (0:ℝ) 1,t∉T→
    (∃θ∈Icc a b,(criticalIter d c)^[m] (J t)=physicalStrip hd c (1,θ))∨
    (∃σ:Bool,∃r∈Ioo (0:ℝ) 1,(criticalIter d c)^[m] (J t)=physicalStrip hd c (r,if σ then b else a))
  left:∀ t∈T,∃σ:Bool,∀ᶠ s in 𝓝[<]t,∃r>0,(criticalIter d c)^[m] (J s)=physicalStrip hd c (r,if σ then b else a)
  right:∀t∈T,∃σ:Bool,∀ᶠ s in 𝓝[>]t,∃r>0,(criticalIter d c)^[m] (J s)=physicalStrip hd c (r,if σ then b else a)

lemma phase_inj_unit_interval:InjOn phaseAngle (Ico (0:ℝ) 1):=by
  intro s hs t ht he
  obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 he
  have h0:(-1:ℝ)<m:=by linarith [hs.1,hs.2,ht.1,ht.2]
  have h1:(m:ℝ)<1:=by linarith [hs.1,hs.2,ht.1,ht.2]
  have h0':(-1:ℤ)<m:=by exact_mod_cast h0
  have h1':m<1:=by exact_mod_cast h1
  have he:m=0:=by omega
  simpa [he] using hm

/-- A genuine closed power cap chart yields the complete labeled
physical boundary with both one-sided ray approaches. -/
theorem actual_center_curve_from_chart {d:ℕ} (hd:2≤d) {c q:ℂ}
    (hc:c∈multibrotSet d) (m N:ℕ) (hN:0<N)
    {a b:ℝ} (hab:a<b) (hb1:b<a+1)
    (hA:Tendsto (fun t=>physicalStrip hd c (t,a)) (𝓝[>]0) (𝓝 q))
    (hB:Tendsto (fun t=>physicalStrip hd c (t,b)) (𝓝[>]0) (𝓝 q))
    (hqG:greenPotential d c q=0) {w:ℂ}
    (C:ClosedPowerChart
      (connectedComponentIn (((criticalIter d c)^[m])⁻¹' sectorBelow hd c a b 1 q) w)
      (sectorBelow hd c a b 1 q) ((criticalIter d c)^[m]) w N):
    ∃ J:ℝ→ℂ,∃T:Set ℝ,CenterCurve hd c m a b q
      (connectedComponentIn (((criticalIter d c)^[m])⁻¹' sectorBelow hd c a b 1 q) w) J T:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[m]
  let V:=sectorBelow hd c a b 1 q
  let U:=connectedComponentIn (F⁻¹' V) w
  have hF:Continuous F:=return_continuous d c m
  have hVJ:=actual_truncated_sector_jordan_domain hd hc one_pos hab hb1 hA hB
  have hUo:IsOpen U:=(hVJ.isOpen.preimage hF).connectedComponentIn
  have hGdistinct:C.g 1≠C.g (-1):=fun h=>by
    have h1:=C.g_closed.injOn (by simp [mem_closedBall_zero_iff]) (by simp [mem_closedBall_zero_iff]) h
    norm_num at h1
  -- A unit-circle start whose target is not the unique vertex.
  obtain ⟨u,hu,huneq⟩:∃ u:ℂ,‖u‖=1∧C.g (u^N)≠q:=by
    by_cases hh:C.g 1=q
    · obtain ⟨x,hx⟩:=IsAlgClosed.exists_pow_nat_eq (-1:ℂ) hN
      have hxN:‖x‖^N=1:=by rw [←norm_pow,hx,norm_neg,norm_one]
      refine ⟨x,(pow_eq_one_iff_of_nonneg (norm_nonneg x) hN.ne').1 hxN,?_⟩
      rw [hx]
      intro he;exact hGdistinct (hh.trans he.symm)
    · exact ⟨1,norm_one,by simpa using hh⟩
  let J:ℝ→ℂ:=fun t=>C.H (u*phaseAngle t)
  have hCircle:∀ t:ℝ,‖u*phaseAngle t‖=1:=fun t=>by rw [norm_mul,hu,norm_phaseAngle,mul_one]
  have hBall:∀t:ℝ,u*phaseAngle t∈closedBall (0:ℂ) 1:=fun t=>mem_closedBall_zero_iff.2 (hCircle t).le
  have hJc:ContinuousOn J (Icc 0 1):=C.H_cont.comp (by unfold phaseAngle;fun_prop) (fun t _=>hBall t)
  have hJ0:J 0=C.H u:=by simp [J,phaseAngle]
  have hJ1:J 1=C.H u:=by
    have h:phaseAngle 1=phaseAngle 0:=phaseAngle_eq_iff.2 ⟨1,by norm_num⟩
    rw [show J 1=C.H (u*phaseAngle 1) from rfl,h];exact hJ0
  have hClosed:J 0=J 1:=hJ0.trans hJ1.symm
  have hJi:InjOn J (Ico 0 1):=by
    intro s hs t ht he
    have hP:=C.H_closed.injOn (hBall s) (hBall t) he
    have hu0:u≠0:=norm_ne_zero_iff.1 (by rw [hu];norm_num)
    exact phase_inj_unit_interval hs ht (mul_left_cancel₀ hu0 hP)
  have hFr:∀t:ℝ,J t∈frontier U:=by
    intro t
    rw [hUo.frontier_eq]
    refine ⟨C.H_closed.mapsTo (hBall t),?_⟩
    intro h
    obtain ⟨z,hz,he⟩:=C.H_inner.surjOn h
    have hEq:=C.H_closed.injOn (ball_subset_closedBall hz) (hBall t) he
    rw [hEq,mem_ball_zero_iff,hCircle] at hz
    exact lt_irrefl 1 hz
  have hFJ:J '' Icc (0:ℝ) 1=frontier U:=by
    apply subset_antisymm
    · rintro z ⟨t,ht,rfl⟩;exact hFr t
    · intro z hz
      obtain ⟨v,hv,hvJ⟩:=C.H_closed.surjOn hz.1
      have hvN:‖v‖=1:=by
        apply le_antisymm (mem_closedBall_zero_iff.1 hv)
        by_contra! h
        exact hz.2 (hUo.interior_eq.symm ▸ (hvJ ▸ C.H_inner.mapsTo (mem_ball_zero_iff.2 h)))
      have hNorm:‖v/u‖=1:=by rw [norm_div,hvN,hu,div_one]
      obtain ⟨t,ht⟩:=exists_real_angle hNorm
      have hfr: Int.fract t∈Icc (0:ℝ) 1:=⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
      refine ⟨Int.fract t,hfr,?_⟩
      rw [show J (Int.fract t)=C.H (u*phaseAngle (Int.fract t)) from rfl,phaseAngle_fract,ht,mul_comm,div_mul_cancel₀ _ (norm_ne_zero_iff.1 (by rw [hu];norm_num)),hvJ]
  let T: Set ℝ:={t|t∈Icc (0:ℝ) 1∧F (J t)=q}
  have hJneq:F (J 0)≠q:=by
    rw [hJ0]
    change (criticalIter d c)^[m] (C.H u)≠q
    rw [C.power _ (mem_closedBall_zero_iff.2 hu.le)]
    exact huneq
  have hTbase:T⊆Ioo (0:ℝ) 1:=by
    intro t ht
    refine ⟨lt_of_le_of_ne ht.1.1 (fun he=>hJneq (he ▸ ht.2)),lt_of_le_of_ne ht.1.2 ?_⟩
    intro h
    exact hJneq (by rw [hClosed,←h];exact ht.2)
  have hTfin:T.Finite:=Set.Finite.of_injOn (f:=J) (t:=F⁻¹'{q}) (fun t ht=>ht.2)
    (hJi.mono (hTbase.trans Ioo_subset_Ico_self)) (finite_actual_iterate_fiber hd c q m)
  have hYFr:∀ t:ℝ,F (J t)∈frontier V:=fun t=>actual_component_frontier_maps hd c hVJ.isOpen (hFr t)
  have hOff:∀t∈Icc (0:ℝ) 1,t∉T→
      (∃θ∈Icc a b,F (J t)=physicalStrip hd c (1,θ))∨
      (∃ σ:Bool,∃r∈Ioo (0:ℝ) 1,F (J t)=physicalStrip hd c (r,if σ then b else a)):=
    fun t ht htn=>cap_boundary_nonvertex hd hc hab hb1 hA hB (hYFr t) (fun he=>htn ⟨ht,he⟩)
  have hSides:∀ t∈T,∃ ε>0,
      t-ε≥0∧t+ε≤1∧∀ s∈ball t ε,s≠t→∃σ:Bool,∃r>0,F (J s)=physicalStrip hd c (r,if σ then b else a):=by
    intro t ht
    have hU0:t∈Ioo (0:ℝ) 1:=hTbase ht
    have hGc:ContinuousOn (fun s=>greenPotential d c (F (J s))) (Icc 0 1):=
      ((continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)).continuousOn.comp
        (hF.continuousOn.comp hJc (mapsTo_univ _ _)) (mapsTo_univ _ _)
    have hGa:ContinuousAt (fun s=>greenPotential d c (F (J s))) t:=hGc.continuousAt (Icc_mem_nhds hU0.1 hU0.2)
    have hG0:greenPotential d c (F (J t))<1:=by rw [ht.2,hqG];norm_num
    have hGn:∀ᶠ s in 𝓝 t,greenPotential d c (F (J s))<1:=hGa.eventually (gt_mem_nhds hG0)
    have hTn:∀ᶠ s in 𝓝 t,s∉T\{t}:=(show (T\{t}).Finite from hTfin.sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨δ,hδ,hδB⟩:=Metric.mem_nhds_iff.1 ((hGn.and hTn).and (Ioo_mem_nhds hU0.1 hU0.2))
    let ε:=min δ (min (t/2) ((1-t)/2))
    have hε:0<ε:=lt_min hδ (lt_min (by linarith [hU0.1]) (by linarith [hU0.2]))
    have hε1:ε≤t/2:=(min_le_right _ _).trans (min_le_left _ _)
    have hε2:ε≤(1-t)/2:=(min_le_right _ _).trans (min_le_right _ _)
    refine ⟨ε,hε,by linarith,by linarith,?_⟩
    intro s hs hst
    have hB':s∈ball t δ:=ball_subset_ball (min_le_left _ _) hs
    have h:=hδB hB'
    have hsT:s∉T:=fun hmem=>h.1.2 ⟨hmem,hst⟩
    rcases hOff s (Ioo_subset_Icc_self h.2) hsT with ⟨θ,hθ,he⟩|⟨σ,r,hr,he⟩
    · have hGlt:greenPotential d c (F (J s))<1:=h.1.1
      rw [he,physicalStrip_green hd hc one_pos] at hGlt
      exact False.elim ((lt_irrefl 1) hGlt)
    · exact ⟨σ,r,hr.1,he⟩
  refine ⟨J,T,⟨hJc,hClosed,hJi,hFJ,hTfin,hTbase,fun t ht=>ht.2,hOff,?_,?_⟩⟩
  · intro t ht
    obtain ⟨ε,hε,hlo,hhi,hSide⟩:=hSides t ht
    let S:=Ioo (t-ε) t
    have hSI:S⊆Icc (0:ℝ) 1:=fun s hs=>⟨hlo.trans hs.1.le,hs.2.le.trans (hTbase ht).2.le⟩
    have hSray:∀s∈S,∃σ:Bool,∃r>0,F (J s)=physicalStrip hd c (r,if σ then b else a):=by
      intro s hs
      apply hSide s ?_ hs.2.ne
      rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.2 hs.2)]
      linarith [hs.1]
    obtain ⟨σ,hσ⟩:=connected_cap_side hd hc hab hb1 isPreconnected_Ioo
      (nonempty_Ioo.2 (sub_lt_self _ hε)) ((hF.continuousOn.comp hJc (mapsTo_univ _ _)).mono hSI) hSray
    have hsEv:∀ᶠ s in 𝓝[<]t,s∈S:=Ioo_mem_nhdsLT (sub_lt_self _ hε)
    exact ⟨σ,hsEv.mono (fun s hs=>hσ s hs)⟩
  · intro t ht
    obtain ⟨ε,hε,hlo,hhi,hSide⟩:=hSides t ht
    let S:=Ioo t (t+ε)
    have hSI:S⊆Icc (0:ℝ) 1:=fun s hs=>⟨(hTbase ht).1.le.trans hs.1.le,hs.2.le.trans hhi⟩
    have hSray:∀s∈S,∃σ:Bool,∃r>0,F (J s)=physicalStrip hd c (r,if σ then b else a):=by
      intro s hs
      apply hSide s ?_ hs.1.ne'
      rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.2 hs.1)]
      linarith [hs.2]
    obtain ⟨σ,hσ⟩:=connected_cap_side hd hc hab hb1 isPreconnected_Ioo
      (nonempty_Ioo.2 (lt_add_of_pos_right _ hε)) ((hF.continuousOn.comp hJc (mapsTo_univ _ _)).mono hSI) hSray
    have hsEv:∀ᶠ s in 𝓝[>]t,s∈S:=Ioo_mem_nhdsGT (lt_add_of_pos_right _ hε)
    exact ⟨σ,hsEv.mono (fun s hs=>hσ s hs)⟩

end GeneralMultibrot.UnboundedActualCenterCurveLabel
