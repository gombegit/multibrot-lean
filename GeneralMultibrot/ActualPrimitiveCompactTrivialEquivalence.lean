/- Converse peripheral triviality on actual finite center disks.
PTriv supplies a representative missing one genuine compact separating
circle, not a disconnected abstract end. The original proper homotopy
locks its marked ends. The new representative lies entirely within
the actual disk's broad annulus, where radialized compactification
and a literal closed-square radial collapse give Kahn Trivial. -/
module
public import GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
public import GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
public import GeneralMultibrot.ActualPrimitiveCutSelectionRecovery
public import GeneralMultibrot.ActualPrimitiveCompactEndpointFrontier
@[expose] public section
noncomputable section
open Set Function Topology Metric unitInterval
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceRecovery
open GeneralMultibrot.ActualPrimitiveCompactKahnClass
open GeneralMultibrot.ActualPrimitiveCompactTrivialReflection
open GeneralMultibrot.ActualPrimitiveProperHomotopyEndRecovery
open GeneralMultibrot.ActualPrimitiveCutSelectionRecovery
open GeneralMultibrot.ActualPrimitiveCompactSpliceInjective
open GeneralMultibrot.ActualPrimitiveRawSameCompact
open GeneralMultibrot.ActualPrimitivePHomJoinRecovery
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveCompactTrivialEquivalence
set_option maxHeartbeats 4500000
variable {ι:Type*}(E:ι→ℂ≃ₜℂ)(B:ι→ℝ)(hB:∀i,1<B i)(hDis:Pairwise (Disjoint on broad E B))
variable (a:C(I₀,ℂ))(ha:Proper (⋃i,disk E i) a)
include ha in
theorem actual_compact_start_norm(i:ι)(hi:a 0∈disk E i):‖(E i).symm (a 0)‖=1:=by
  have hf:=completed_start_frontier ((isCompact_closedBall (0:ℂ) 1).image (E i).continuous).isClosed
    (show Disjoint (ext E) (disk E i) from disjoint_left.2 (fun _ he hd=>he (mem_iUnion.2 ⟨i,hd⟩)))
    hi (fun t ht h1=>ha.2.2 t ht h1)
  change a 0∈frontier (E i ''closedBall 0 1) at hf
  rw [←(E i).image_frontier,frontier_closedBall _ (by norm_num : (1:ℝ) ≠ 0)] at hf
  obtain ⟨z,hz,he⟩:=hf
  rw[←he,(E i).symm_apply_apply]
  simpa [mem_sphere,dist_zero_right] using hz
include ha in
theorem actual_compact_finish_norm(i:ι)(hi:a 1∈disk E i):‖(E i).symm (a 1)‖=1:=by
  simpa only[revp_apply,unitInterval.symm_zero] using (actual_compact_start_norm E (revp a) ha.revp i (by simpa using hi))
theorem actual_compact_low_norm(i:ι)(hi:‖(E i).symm (a 0)‖=1):
    ∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E i).symm (actualGap E a ha t:ℂ)‖<1+ε:=by
  let f:I₀→ℝ:=fun t=>‖(E i).symm (a t)‖
  have hf:Continuous f:=((E i).symm.continuous.comp a.continuous).norm
  intro ε hε
  obtain ⟨δ,hδ,hD⟩:=Metric.continuousAt_iff.1 (hf.continuousAt (x:=0)) ε hε
  refine ⟨δ,hδ,fun t ht=>?_⟩
  have h:=hD (x:=clos t) (by change dist (t:ℝ) 0<δ;rw [Real.dist_eq,sub_zero,abs_of_pos t.property.1];exact ht)
  change dist (f (clos t)) (f 0)<ε at h
  rw [show f 0=1 from hi,Real.dist_eq] at h
  change f (clos t)<1+ε
  linarith [le_abs_self (f (clos t)-1)]
theorem actual_compact_high_norm(i:ι)(hi:‖(E i).symm (a 1)‖=1):
    ∀ε>0,∃δ>0,∀t:J,1-δ<(t:ℝ)→‖(E i).symm (actualGap E a ha t:ℂ)‖<1+ε:=by
  let f:I₀→ℝ:=fun t=>‖(E i).symm (a t)‖
  have hf:Continuous f:=((E i).symm.continuous.comp a.continuous).norm
  intro ε hε
  obtain ⟨δ,hδ,hD⟩:=Metric.continuousAt_iff.1 (hf.continuousAt (x:=1)) ε hε
  refine ⟨δ,hδ,fun t ht=>?_⟩
  have h:=hD (x:=clos t) (by change dist (t:ℝ) 1<δ;rw [Real.dist_eq,abs_of_neg (sub_neg.2 t.property.2)];linarith)
  change dist (f (clos t)) (f 1)<ε at h
  rw [show f 1=1 from hi,Real.dist_eq] at h
  change f (clos t)<1+ε
  linarith [le_abs_self (f (clos t)-1)]

include ha hB hDis in
/-- Literal radial collapse of any proper compact path supported
inside a single broad center disk. No injectivity is needed. -/
theorem actual_radial_compact_trivial(i:ι)(hA:∀t,a t∈broad E B i)
    (hi:‖(E i).symm (a 0)‖=1)(hj:‖(E i).symm (a 1)‖=1):
    Trivial (⋃j,disk E j) a:=by
  let q:I₀→ℂ:=fun t=>(E i).symm (a t)
  have hq:Continuous q:=(E i).symm.continuous.comp a.continuous
  have hPos(t:I₀):0<‖q t‖:=by
    by_cases h0:t=0
    · subst t;change 0<‖(E i).symm (a 0)‖;rw[hi];norm_num
    by_cases h1:t=1
    · subst t;change 0<‖(E i).symm (a 1)‖;rw[hj];norm_num
    exact zero_lt_one.trans (norm_ext E ⟨a t,ha.2.2 t h0 h1⟩ i)
  have hne(t:I₀):q t≠0:=norm_pos_iff.1 (hPos t)
  let r:I₀×I₀→ℝ:=fun z=>1+(1-(z.1:ℝ))*(‖q z.2‖-1)
  let H:I₀×I₀→ℂ:=fun z=>E i ((r z:ℂ)*phasePart (q z.2))
  have hr:Continuous r:=by unfold r;fun_prop
  have hphase:Continuous (fun t=>phasePart (q t)):=by
    unfold phasePart
    exact ((Complex.continuous_ofReal.comp hq.norm).inv₀ (fun t=>by change (‖q t‖:ℂ)≠0;exact_mod_cast (hPos t).ne')).mul hq
  have hH:Continuous H:=(E i).continuous.comp ((Complex.continuous_ofReal.comp hr).mul (hphase.comp continuous_snd))
  have hNorm(z:I₀×I₀):‖(E i).symm (H z)‖=r z:=by
    unfold H
    rw [(E i).symm_apply_apply,norm_mul,norm_phasePart (hne _),mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    dsimp [r]
    have hQ:1≤‖q z.2‖:=by
      by_cases h0:z.2=0
      · rw[h0];exact hi.ge
      by_cases h1:z.2=1
      · rw[h1];exact hj.ge
      exact (norm_ext E ⟨a z.2,ha.2.2 _ h0 h1⟩ i).le
    linarith [mul_nonneg (sub_nonneg.2 z.1.property.2) (sub_nonneg.2 hQ)]
  refine ⟨⟨H,hH⟩,?_,?_,?_⟩
  · intro t
    change H (0,t)=a t
    have hR:r (0,t)=‖q t‖:=by simp [r]
    have he:(‖q t‖:ℂ)≠0:=by exact_mod_cast (hPos t).ne'
    unfold H
    rw[hR]
    simp [phasePart,he,q]
  · intro s hs
    refine ⟨mem_iUnion.2 ⟨i,(mem_disk_iff E i _).2 ?_⟩,mem_iUnion.2 ⟨i,(mem_disk_iff E i _).2 ?_⟩,?_⟩
    · change ‖(E i).symm (H (s,0))‖≤1
      rw[hNorm];simp [r,show ‖q 0‖=1 from hi]
    · change ‖(E i).symm (H (s,1))‖≤1
      rw[hNorm];simp [r,show ‖q 1‖=1 from hj]
    · intro t h0 h1
      have ht:1<‖q t‖:=norm_ext E ⟨a t,ha.2.2 t h0 h1⟩ i
      have hs':(s:ℝ)<1:=lt_of_le_of_ne s.property.2 (fun he=>hs (Subtype.ext he))
      have hRt:1<r (s,t):=by dsimp [r];linarith [mul_pos (sub_pos.2 hs') (sub_pos.2 ht)]
      have hRn:r (s,t)≤B i:=by
        have he:= (mem_broad_iff E B i _).1 (hA t)
        dsimp [r,q] at *
        linarith [mul_nonneg s.property.1 (sub_nonneg.2 ht.le)]
      change H (s,t)∈ext E
      rw [←(E i).apply_symm_apply (H (s,t))]
      exact exterior_of_annulus E B hB hDis i (by rw[hNorm];exact hRt) (by rw[hNorm];exact hRn)
  · intro t
    exact mem_iUnion.2 ⟨i,(mem_disk_iff E i _).2 (by change ‖(E i).symm (H (1,t))‖≤1;rw[hNorm];simp[r])⟩

include hB hDis in
theorem actual_ptriv_compact_trivial(hT:PTriv (actualGap E a ha)):
    Trivial (⋃i,disk E i) a:=by
  letI:PreconnectedSpace J:=isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  obtain ⟨i,hi⟩:=mem_iUnion.1 ha.1
  obtain ⟨j,hj⟩:=mem_iUnion.1 ha.2.1
  have hi0:=actual_compact_start_norm E a ha i hi
  have hj1:=actual_compact_finish_norm E a ha j hj
  let R:ℝ:=(1+B i)/2
  have hR:1<R:=by dsimp[R];linarith[hB i]
  have hRB:R≤B i:=by dsimp[R];linarith[hB i]
  obtain ⟨β,hClass,hAvoid⟩:=hT (contour E i R) (actual_contour_compact E B hB hDis i hR hRB)
  obtain ⟨H,hH,h0,h1⟩:=hClass
  have hLowInit:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖(E i).symm (H (0,t):ℂ)‖<1+ε:=by
    simpa only[h0] using (actual_compact_low_norm E a ha i hi0)
  have hHighInit:∀ε>0,∃δ>0,∀t:J,1-δ<(t:ℝ)→‖(E j).symm (H (0,t):ℂ)‖<1+ε:=by
    simpa only[h0] using (actual_compact_high_norm E a ha j hj1)
  have hL:=actual_uniform_low_end E B hB hDis H hH i hLowInit
  have hH' :=actual_uniform_high_end E B hB hDis H hH j hHighInit
  have hLow:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qL E β i t‖<1+ε:=by
    intro ε hε;obtain ⟨δ,hδ,hD⟩:=hL ε hε
    exact ⟨δ,hδ,fun t ht=>by simpa only[qL,h1] using hD 1 t ht⟩
  have hHigh:∀ε>0,∃δ>0,∀t:J,(t:ℝ)<δ→‖qR E β j t‖<1+ε:=by
    intro ε hε;obtain ⟨δ,hδ,hD⟩:=hH' ε hε
    exact ⟨δ,hδ,fun t ht=>by simpa only[qR,h1] using hD 1 (revJ t) (by change 1-δ<1-(t:ℝ);linarith)⟩
  have hβ:Continuous β:=(hH.continuous.comp (continuous_const.prodMk continuous_id)).congr (fun t=>h1 t)
  obtain ⟨δ,hδ,hδL⟩:=hLow (R-1) (sub_pos.2 hR)
  let t₀:J:=⟨min (δ/2) (1/2),lt_min (half_pos hδ) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hSmall:(t₀:ℝ)<δ:=by dsimp[t₀];exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hInit:‖(E i).symm (β t₀:ℂ)‖<R:=by have hh:=hδL t₀ hSmall;unfold qL at hh;linarith
  have hRange(t:J):‖(E i).symm (β t:ℂ)‖<R:=by
    let f:J→ℝ:=fun s=>‖(E i).symm (β s:ℂ)‖
    have hf:Continuous f:=((E i).symm.continuous.comp (continuous_subtype_val.comp hβ)).norm
    by_contra! hBig
    obtain ⟨s,hs⟩:R∈range f:=(isPreconnected_range hf).ordConnected.out ⟨t₀,rfl⟩ ⟨t,rfl⟩ ⟨hInit.le,hBig⟩
    exact hAvoid s hs
  have he:j=i:=by
    by_contra hne
    obtain ⟨ε,hε,hE⟩:=hHigh (B j-1) (sub_pos.2 (hB j))
    let t:J:=⟨min (ε/2) (1/2),lt_min (half_pos hε) (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
    have ht:(t:ℝ)<ε:=by dsimp[t];exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hJ:‖(E j).symm (β (revJ t):ℂ)‖≤B j:=by have hh:=hE t ht;unfold qR at hh;linarith
    exact disjoint_left.1 (hDis hne) ((mem_broad_iff E B j _).2 hJ)
      ((mem_broad_iff E B i _).2 ((hRange _).le.trans hRB))
  subst j
  have hAll(t:J):(β t:ℂ)∈broad E B i:=(mem_broad_iff E B i _).2 ((hRange t).le.trans hRB)
  let u:J:=⟨1/3,by norm_num,by norm_num⟩
  let v:J:=⟨2/3,by norm_num,by norm_num⟩
  have huv:(u:ℝ)≤v:=by norm_num[u,v]
  obtain ⟨ρ,l,r,hρ,hlu,hvr,hl,hr,hLb,hRb,_,_⟩:=actual_cut_selection E B β hB hDis hβ i i u v huv
    (fun t _=>hAll t) (fun t _=>hAll t) hLow hHigh
  have hlr:(l:ℝ)<r:=hlu.trans (huv.trans_lt hvr)
  let b:=path E B ρ β i i l r hlr hρ hl hr hβ
  have hEnds:=value_endpoints E B ρ β i i l r hlr hρ hl hr
  have hb:Proper (⋃k,disk E k) b:=⟨mem_iUnion.2 ⟨i,hEnds.1⟩,mem_iUnion.2 ⟨i,hEnds.2⟩,
    fun t ht0 ht1=>value_interior E B ρ β i i l r hlr hρ hB hDis hl hr hLb hRb ht0 ht1⟩
  have hBAll(t:I₀):b t∈broad E B i:=by
    by_cases htl:(t:ℝ)<l
    · exact (mem_broad_iff E B i _).2 ((strict_left E B ρ β i i l r hlr hρ htl).le.trans (hρ _).2)
    by_cases htr:(r:ℝ)<t
    · exact (mem_broad_iff E B i _).2 ((strict_right E B ρ β i i l r hlr hρ htr).le.trans (hρ _).2)
    let w:=inJ l r t ⟨le_of_not_gt htl,le_of_not_gt htr⟩
    have hEq:b t=(β w:ℂ):=valM E B ρ β i i l r hlr hρ hl ⟨le_of_not_gt htl,le_of_not_gt htr⟩
    rw[hEq];exact hAll w
  obtain ⟨S,hS,hS0,hS1,_⟩:=actual_compact_radial_class E B ρ β i i l r hlr hρ hB hDis hl hr hβ hLb hRb hLow hHigh
  have hComp:PHom β (actualGap E b hb):=⟨S,hS,hS0,fun t=>Subtype.ext (hS1 t)⟩
  have hHom:Hom (⋃k,disk E k) a b:=(actual_compact_kahn_open_equivalence E B hB hDis a b i i hi0 hj1 ha hb).2
    (phom_trans ⟨H,hH,h0,h1⟩ hComp)
  exact triv_congr hHom (actual_radial_compact_trivial E B hB hDis b hb i hBAll
    (actual_compact_start_norm E b hb i hEnds.1) (actual_compact_finish_norm E b hb i hEnds.2))
include hB hDis in
theorem actual_compact_trivial_iff:
    Trivial (⋃i,disk E i) a↔PTriv (actualGap E a ha):=
  ⟨actual_compact_trivial_ptriv E a ha,actual_ptriv_compact_trivial E B hB hDis a ha⟩
end GeneralMultibrot.ActualPrimitiveCompactTrivialEquivalence
#print axioms GeneralMultibrot.ActualPrimitiveCompactTrivialEquivalence.actual_compact_trivial_iff
