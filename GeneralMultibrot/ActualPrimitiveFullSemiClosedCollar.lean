/- RECONSTRUCTED AFTER CLOUD RECOVERY, unverified. A true compact
full inner continuum need not be locally connected. Only the outer
actual Jordan boundary is included in this radial collar, using the
verified genuine annulus chart and outer boundary continuation. -/
module
public import GeneralMultibrot.ActualJordanAnnularUpperEnd
public import GeneralMultibrot.CanonicalActualAnnularChart
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.BoundedCoverWidth GeneralMultibrot.AnnularTurnLift
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanAnnularOuterLift GeneralMultibrot.ActualJordanAnnularUpperEnd
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
namespace GeneralMultibrot.ActualPrimitiveFullSemiClosedCollar
set_option Elab.async false
set_option maxHeartbeats 3600000

structure Collar (W K:Set ℂ) where
  rad:ℝ×ℝ→ℂ
  cont:ContinuousOn rad (univ×ˢ Ioc (0:ℝ) 1)
  interior:∀s t:ℝ,t∈Ioo 0 1→ rad (s,t)∈W\K
  interiorOnto:∀x∈W\K,∃s t:ℝ,t∈Ioo 0 1∧rad (s,t)=x
  outer:∀s:ℝ,rad (s,1)∈frontier W
  outerOnto:∀x∈frontier W,∃s:ℝ,rad (s,1)=x
  fib:∀s s' t t':ℝ,t∈Ioc 0 1→t'∈Ioc 0 1→ rad (s,t)=rad (s',t')→
    t=t'∧∃n:ℤ,s'=s+n
  low:∀O:Set ℂ,IsOpen O→K⊆O→∃δ>0,∀s t:ℝ,t∈Ioo 0 δ→ rad (s,t)∈O
  periodic:∀s t:ℝ,t∈Ioc 0 1→∀n:ℤ,rad (s+n,t)=rad (s,t)

variable {W K:Set ℂ}
theorem actual_semiclosed_collar (hW:TauCeti.IsJordanDomain W)
    (hK:IsCompact K)(hC:IsPreconnected K)(hF:IsPreconnected Kᶜ)
    (hN:K.Nontrivial)(hSub:K⊆W):Nonempty (Collar W K):=by
  obtain ⟨P,h,A,hOnto,hFib,hWind,hLow,hAll⟩:=actual_annular_chart hW.isOpen hW.isSimplyConnected hW.isBounded hK hC hF hN hSub
  obtain ⟨L⟩:=actual_jordan_outer_lift hW hK hN.nonempty hSub A hOnto hFib hWind hLow
  obtain ⟨v,hvc,hvmono,hvs,hvp,hlim,hB,hBonto⟩:=actual_jordan_annular_upper_boundary A.pos L
  let B:ℝ→ℂ:=fun s=>L.g (phaseAngle (v s))
  have hBc:Continuous B:=L.gcont.comp_continuous (by unfold phaseAngle;fun_prop)
    (fun s=>mem_closedBall_zero_iff.2 (by rw [norm_phaseAngle]))
  have hvInt(s:ℝ)(n:ℤ):v (s+n)=v s+n:=by
    induction n using Int.induction_on with
    | zero=>simp
    | succ n ih=>push_cast at ih ⊢;rw [←add_assoc,hvp,ih];ring
    | pred n ih=>
      push_cast at ih ⊢
      have hh:=hvp (s+(-n:ℤ)-1)
      push_cast at hh
      rw [show s+ -(n:ℝ)-1+1=s+ -(n:ℝ) by ring,ih] at hh
      rw [show s+(-(n:ℝ)-1)=s+ -(n:ℝ)-1 by ring]
      linarith
  have hBfib(s s':ℝ)(he:B s=B s'):∃n:ℤ,s'=s+n:=by
    have hs:phaseAngle (v s)∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 (by rw [norm_phaseAngle])
    have hs':phaseAngle (v s')∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.2 (by rw [norm_phaseAngle])
    have he':L.e ⟨phaseAngle (v s),hs⟩=L.e ⟨phaseAngle (v s'),hs'⟩:=by
      apply Subtype.ext
      rw [L.eEq,L.eEq]
      exact he
    have hePhase:=congrArg Subtype.val (L.e.injective he').symm
    obtain ⟨n,hn⟩:=phaseAngle_eq_iff.1 hePhase
    refine ⟨n,hvmono.injective ?_⟩
    rw [hvInt]
    exact hn
  let Q:ℝ×ℝ→ℂ:=fun z=>(h*z.2:ℝ)+(z.1:ℂ)*I
  have hQc:Continuous Q:=by dsimp [Q];fun_prop
  have hMem(s t:ℝ)(ht:t∈Ioo 0 1):Q (s,t)∈verticalStrip h:=by
    constructor
    · change 0<(Q (s,t)).re;simpa [Q] using mul_pos A.pos ht.1
    · change (Q (s,t)).re<h
      simpa [Q] using mul_lt_mul_of_pos_left ht.2 A.pos
  let R:ℝ×ℝ→ℂ:=fun z=>if z.2=1 then B z.1 else P (Q z)
  let U₀:Set (ℝ×ℝ):=univ×ˢ Ioo 0 1
  let U₁:Set (ℝ×ℝ):=univ×ˢ ({1}:Set ℝ)
  have hUnion:univ×ˢ Ioc (0:ℝ) 1=U₀∪U₁:=by
    ext z
    simp only [U₀,U₁,mem_union,mem_prod,mem_univ,true_and,mem_Ioc,mem_Ioo,mem_singleton_iff]
    constructor
    · intro hz
      rcases hz.2.lt_or_eq with hlt|he
      · exact Or.inl ⟨hz.1,hlt⟩
      · exact Or.inr he
    · rintro (hz|hz)
      · exact ⟨hz.1,hz.2.le⟩
      · rw [hz];exact ⟨one_pos,le_rfl⟩
  have hR0:EqOn R (P∘Q) U₀:=by intro z hz;exact if_neg hz.2.2.ne
  have hR1:EqOn R (B∘Prod.fst) U₁:=by intro z hz;exact if_pos hz.2
  have hRcont:ContinuousOn R (univ×ˢ Ioc (0:ℝ) 1):=by
    rw [hUnion]
    intro z hz
    rw [continuousWithinAt_union]
    by_cases hz1:z.2=1
    · have hZ:Q z=(h:ℂ)+(z.1:ℂ)*I:=by simp [Q,hz1]
      have hT:Tendsto Q (𝓝[U₀] z) (𝓝[verticalStrip h] (Q z)):=
        tendsto_nhdsWithin_iff.mpr ⟨hQc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          Filter.mem_of_superset (self_mem_nhdsWithin (a:=z) (s:=U₀)) (fun w hw=>hMem _ _ hw.2)⟩
      have hP:Tendsto P (𝓝[verticalStrip h] (Q z)) (𝓝 (B z.1)):=by rw [hZ];exact hlim z.1
      -- The direct limit of R, using the equality on U₀ and upper value B.
      constructor
      · change Tendsto R (𝓝[U₀] z) (𝓝 (R z))
        rw [show R z=B z.1 from if_pos hz1]
        exact (hP.comp hT).congr' (Filter.mem_of_superset (self_mem_nhdsWithin (a:=z) (s:=U₀)) (fun w hw=>(hR0 hw).symm))
      · change Tendsto R (𝓝[U₁] z) (𝓝 (R z))
        rw [show R z=B z.1 from if_pos hz1]
        exact (((hBc.comp continuous_fst).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr'
          (Filter.mem_of_superset (self_mem_nhdsWithin (a:=z) (s:=U₁)) (fun w hw=>(hR1 hw).symm))
    · have hZU:z∈U₀:=hz.resolve_right (fun h=>hz1 h.2)
      constructor
      · have h0:ContinuousOn (P∘Q) U₀:=A.holo.continuousOn.comp hQc.continuousOn (fun z hz=>hMem _ _ hz.2)
        exact (h0.congr hR0) z hZU
      · have he:𝓝[U₁] z=⊥:=by
          apply notMem_closure_iff_nhdsWithin_eq_bot.1
          intro hz
          have hc:IsClosed U₁:=isClosed_univ.prod isClosed_singleton
          rw [hc.closure_eq] at hz
          exact hz1 hz.2
        change Tendsto R (𝓝[U₁] z) (𝓝 (R z));rw [he];exact tendsto_bot
  have hInt(s t:ℝ)(ht:t∈Ioo 0 1):R (s,t)∈W\K:=by
    rw [show R (s,t)=P (Q (s,t)) from if_neg ht.2.ne]
    exact A.maps (hMem _ _ ht)
  have hOuter(s:ℝ):R (s,1)∈frontier W:=by simpa [R,B] using hB s
  refine ⟨⟨R,hRcont,hInt,?_,hOuter,?_,?_,?_,?_⟩⟩
  · intro x hx
    obtain ⟨z,hz,hzx⟩:=hOnto x hx
    let t:=z.re/h
    have ht:t∈Ioo 0 1:=⟨div_pos hz.1 A.pos,(div_lt_one A.pos).2 hz.2⟩
    have hQ:Q (z.im,t)=z:=by
      apply Complex.ext
      · simp only [Q,add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero,t]
        field_simp [A.pos.ne']
      · simp [Q]
    exact ⟨z.im,t,ht,by rw [show R (z.im,t)=P (Q (z.im,t)) from if_neg ht.2.ne,hQ,hzx]⟩
  · intro x hx
    obtain ⟨s,hs⟩:=hBonto x hx
    exact ⟨s,by simpa [R,B] using hs⟩
  · intro s s' t t' ht ht' he
    by_cases ht1:t=1
    · by_cases ht'1:t'=1
      · subst t;subst t'
        exact ⟨rfl,hBfib _ _ (by simpa [R] using he)⟩
      · have hA:=hInt s' t' ⟨ht'.1,lt_of_le_of_ne ht'.2 ht'1⟩
        have hOutside:R (s,t)∈frontier W:=by rw [ht1];exact hOuter s
        have hIn:R (s,t)∈interior W:=by rw [hW.isOpen.interior_eq];exact he.symm ▸ hA.1
        exact False.elim (hOutside.2 hIn)
    · by_cases ht'1:t'=1
      · have hA:=hInt s t ⟨ht.1,lt_of_le_of_ne ht.2 ht1⟩
        have hOutside:R (s',t')∈frontier W:=by rw [ht'1];exact hOuter s'
        have hIn:R (s',t')∈interior W:=by rw [hW.isOpen.interior_eq];exact he ▸ hA.1
        exact False.elim (hOutside.2 hIn)
      · have hS:=hMem s t ⟨ht.1,lt_of_le_of_ne ht.2 ht1⟩
        have hS':=hMem s' t' ⟨ht'.1,lt_of_le_of_ne ht'.2 ht'1⟩
        obtain ⟨n,hn⟩:=hFib _ hS _ hS' (by simpa [R,ht1,ht'1] using he)
        have hh:=congrArg Complex.re hn
        have hh':=congrArg Complex.im hn
        exact ⟨by simp [Q] at hh;exact (hh.resolve_right A.pos.ne').symm,
          ⟨n,by simpa [Q] using hh'⟩⟩
  · intro O hO hKO
    obtain ⟨ε,hε,hNear⟩:=hLow O (hO.mem_nhdsSet.2 hKO)
    let δ:=min 1 (ε/h)
    refine ⟨δ,lt_min one_pos (div_pos hε A.pos),?_⟩
    intro s t ht
    have ht1:t<1:=ht.2.trans_le (min_le_left _ _)
    rw [show R (s,t)=P (Q (s,t)) from if_neg ht1.ne]
    apply hNear _ (hMem _ _ ⟨ht.1,ht1⟩)
    have ht':t<ε/h:=ht.2.trans_le (min_le_right _ _)
    simpa [Q,mul_comm] using (lt_div_iff₀ A.pos).1 ht'
  · intro s t ht n
    by_cases he:t=1
    · subst t
      simp [R,B,hvInt,phaseAngle_add_int]
    · have hZ:Q (s+n,t)=Q (s,t)+(n:ℂ)*I:=by dsimp [Q];push_cast;ring
      rw [show R (s+n,t)=P (Q (s+n,t)) from if_neg he,show R (s,t)=P (Q (s,t)) from if_neg he,hZ]
      exact GeneralMultibrot.AnnularCollarCover.strip_period_int A.period (hMem _ _ ⟨ht.1,lt_of_le_of_ne ht.2 he⟩) n
end GeneralMultibrot.ActualPrimitiveFullSemiClosedCollar

#print axioms GeneralMultibrot.ActualPrimitiveFullSemiClosedCollar.actual_semiclosed_collar
