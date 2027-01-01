/-
Private general-degree Multibrot. Proper crosscuts between genuinely
alternating ordinary ideal flower intervals necessarily meet inside
the common star disk. The first crosscut is simple, the second may
be arbitrary; exact interior intersection, not a boundary contact.
-/
module
public import GeneralMultibrot.ActualPhaseAStarAlternation

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualCharacteristicGapWidth GeneralMultibrot.ActualCircleAlternation
open GeneralMultibrot.CanonicalFullContinuum
noncomputable section
namespace GeneralMultibrot.ActualStarDiskCrossing
set_option maxHeartbeats 1500000

theorem actual_disk_alternating_crosscut_intersection {A B C D:ℝ}
    (hAB:A<B)(hBC:B<C)(hCD:C<D)(hD1:D<A+1)
    (γ:Path (phaseAngle A) (phaseAngle C))
    (η:Path (phaseAngle B) (phaseAngle D))
    (hγ:Injective γ)
    (hγB:∀t∈Ioo (0:I) 1,γ t∈ball (0:ℂ) 1)
    (hηB:∀t∈Ioo (0:I) 1,η t∈ball (0:ℂ) 1) :
    ∃s∈Ioo (0:I) 1,∃t∈Ioo (0:I) 1,γ s=η t := by
  have hAC:=phaseAngle_ne_of_strict_turn (hAB.trans hBC) (hCD.trans hD1)
  have hBA:phaseAngle B≠phaseAngle A:=(phaseAngle_ne_of_strict_turn hAB (hBC.trans (hCD.trans hD1))).symm
  have hB_C:=phaseAngle_ne_of_strict_turn hBC (by linarith)
  have hDA:phaseAngle D≠phaseAngle A:=(phaseAngle_ne_of_strict_turn (hAB.trans (hBC.trans hCD)) hD1).symm
  have hDC:phaseAngle D≠phaseAngle C:=(phaseAngle_ne_of_strict_turn hCD (by linarith)).symm
  obtain ⟨α,β,U,V,hα,hβ,hCov,hInter,hUo,hVo,hUne,hVne,hUc,hVc,hUV,hUB,hVB,hUcomp,hVcomp,hUF,hVF,hAn,hBn⟩:=
    actual_disk_marked_crosscut_cells (mem_sphere_zero_iff_norm.2 (norm_phaseAngle A))
      (mem_sphere_zero_iff_norm.2 (norm_phaseAngle C)) hAC γ hγ hγB
  let P:Set ℂ:={phaseAngle A,phaseAngle C}
  have hAends:P⊆range α:=by
    rintro z (rfl|he)
    · exact ⟨0,α.source⟩
    · exact ⟨1,(mem_singleton_iff.1 he).symm ▸ α.target⟩
  have hBends:P⊆range β:=by
    rintro z (rfl|he)
    · exact ⟨1,β.target⟩
    · exact ⟨0,(mem_singleton_iff.1 he).symm ▸ β.source⟩
  have hArc {u v:ℂ}(ρ:Path u v)(hρ:Injective ρ)
      (hρS:range ρ⊆sphere (0:ℂ) 1)(hEnds:({u,v}:Set ℂ)=P):
      ¬ (phaseAngle B∈range ρ∧phaseAngle D∈range ρ):=by
    rintro ⟨hb,hd⟩
    let J:=ρ '' Ioo (0:I) 1
    have hJ:IsPreconnected J:=isPreconnected_Ioo.image _ ρ.continuous.continuousOn
    have hJn:J⊆sphere (0:ℂ) 1:=fun _ hz=>hρS (image_subset_range _ _ hz)
    have hIn {z:ℂ}(hz:z∈range ρ)(hzP:z∉P):z∈J:=by
      obtain ⟨t,ht⟩:=hz
      have h0:t≠0:=by
        intro he
        rw [he,ρ.source] at ht
        exact hzP (ht ▸ (hEnds ▸ (show u∈({u,v}:Set ℂ) from Or.inl rfl)))
      have h1:t≠1:=by
        intro he
        rw [he,ρ.target] at ht
        exact hzP (ht ▸ (hEnds ▸ (show v∈({u,v}:Set ℂ) from Or.inr rfl)))
      exact ⟨t,⟨lt_of_le_of_ne (unitInterval.nonneg _) h0.symm,lt_of_le_of_ne (unitInterval.le_one _) h1⟩,ht⟩
    have hNo:Disjoint J P:=by
      refine disjoint_left.2 ?_
      rintro z ⟨t,ht,rfl⟩ hz
      rw [←hEnds] at hz
      rcases hz with he|he
      · exact ht.1.ne' (hρ (he.trans ρ.source.symm))
      · exact ht.2.ne (hρ ((mem_singleton_iff.1 he).trans ρ.target.symm))
    have hAJ:phaseAngle A∉J:=fun he=>disjoint_left.1 hNo he (Or.inl rfl)
    have hCJ:phaseAngle C∉J:=fun he=>disjoint_left.1 hNo he (Or.inr rfl)
    have hA1:phaseAngle (A+1)=phaseAngle A:=by simpa only [Int.cast_one] using phaseAngle_add_int A (1:ℤ)
    exact no_connected_alternating_phases hBC hCD hD1 (by linarith) hJ hJn
      (hIn hb fun he=>he.elim hBA hB_C) (hIn hd fun he=>he.elim hDA hDC) hCJ (by rw [hA1];exact hAJ)
  have hNoA:=hArc α hα (hCov ▸ subset_union_left) rfl
  have hNoB:=hArc β hβ (hCov ▸ subset_union_right) (by ext z;simp [P,or_comm])
  have hBcov:phaseAngle B∈range α∪range β:=hCov.symm ▸ mem_sphere_zero_iff_norm.2 (norm_phaseAngle B)
  have hDcov:phaseAngle D∈range α∪range β:=hCov.symm ▸ mem_sphere_zero_iff_norm.2 (norm_phaseAngle D)
  have hSep:(phaseAngle B∈range α∧phaseAngle D∈range β)∨(phaseAngle B∈range β∧phaseAngle D∈range α):=by
    rcases hBcov with hb|hb
    · exact Or.inl ⟨hb,hDcov.resolve_left fun hd=>hNoA ⟨hb,hd⟩⟩
    · exact Or.inr ⟨hb,hDcov.resolve_right fun hd=>hNoB ⟨hb,hd⟩⟩
  by_contra! hNo
  let J:=η '' Ioo (0:I) 1
  have hJconn:IsPreconnected J:=isPreconnected_Ioo.image _ η.continuous.continuousOn
  have hJsub:J⊆ball (0:ℂ) 1\range γ:=by
    rintro z ⟨t,ht,rfl⟩
    refine ⟨hηB t ht,?_⟩
    rintro ⟨s,he⟩
    have hs0:s≠0:=by
      intro hz
      rw [hz,γ.source] at he
      have h:=mem_ball_zero_iff.1 (hηB t ht)
      rw [←he,norm_phaseAngle] at h
      linarith
    have hs1:s≠1:=by
      intro hz
      rw [hz,γ.target] at he
      have h:=mem_ball_zero_iff.1 (hηB t ht)
      rw [←he,norm_phaseAngle] at h
      linarith
    exact hNo s ⟨lt_of_le_of_ne (unitInterval.nonneg _) hs0.symm,lt_of_le_of_ne (unitInterval.le_one _) hs1⟩ t ht he
  have h01:(0:I)≠1:=by intro he;have h:=congrArg Subtype.val he;norm_num at h
  have hVisit(t:I)(ht:t∈closure (Ioo (0:I) 1)) {W:Set ℂ}
      (hNear:∃ε>0,ball (η t) ε∩ball (0:ℂ) 1⊆W): (J∩W).Nonempty:=by
    obtain ⟨ε,hε,hN⟩:=hNear
    obtain ⟨u,hu,hui⟩:=mem_closure_iff_nhds.1 ht _ (η.continuous.continuousAt.tendsto (ball_mem_nhds _ hε))
    exact ⟨η u,⟨⟨u,hui,rfl⟩,hN ⟨hu,hηB u hui⟩⟩⟩
  have h0:(0:I)∈closure (Ioo (0:I) 1):=by rw [closure_Ioo h01];simp
  have h1:(1:I)∈closure (Ioo (0:I) 1):=by rw [closure_Ioo h01];simp
  have hBnot:phaseAngle B∉P:=fun he=>he.elim hBA hB_C
  have hDnot:phaseAngle D∉P:=fun he=>he.elim hDA hDC
  have hBoth:(J∩U).Nonempty∧(J∩V).Nonempty:=by
    rcases hSep with ⟨hb,hd⟩|⟨hb,hd⟩
    · exact ⟨hVisit 0 h0 (η.source.symm ▸ hAn _ ⟨hb,hBnot⟩),hVisit 1 h1 (η.target.symm ▸ hBn _ ⟨hd,hDnot⟩)⟩
    · exact ⟨hVisit 1 h1 (η.target.symm ▸ hAn _ ⟨hd,hDnot⟩),hVisit 0 h0 (η.source.symm ▸ hBn _ ⟨hb,hBnot⟩)⟩
  obtain ⟨z,hz⟩:=hBoth.1
  obtain ⟨w,hw⟩:=hBoth.2
  have hJU:J⊆U:=(hUcomp z hz.2).symm ▸ hJconn.subset_connectedComponentIn hz.1 hJsub
  exact disjoint_left.1 hUV (hJU hw.1) hw.2

/-- Either orientation of four true ordered physical flower intervals
gives the identical forced-intersection conclusion. -/
theorem actual_disk_alternating_crosscut_intersection_either {A B C D:ℝ}
    (hAB:A<B)(hAC:A<C)(hAD:A<D)(hB1:B<A+1)(hC1:C<A+1)(hD1:D<A+1)
    (hOrder:(B<C∧C<D)∨(D<C∧C<B))
    (γ:Path (phaseAngle A) (phaseAngle C))
    (η:Path (phaseAngle B) (phaseAngle D))
    (hγ:Injective γ)
    (hγB:∀t∈Ioo (0:I) 1,γ t∈ball (0:ℂ) 1)
    (hηB:∀t∈Ioo (0:I) 1,η t∈ball (0:ℂ) 1) :
    ∃s∈Ioo (0:I) 1,∃t∈Ioo (0:I) 1,γ s=η t := by
  rcases hOrder with ⟨hBC,hCD⟩|⟨hDC,hCB⟩
  · exact actual_disk_alternating_crosscut_intersection hAB hBC hCD hD1 γ η hγ hγB hηB
  · have hSym(t:I)(ht:t∈Ioo (0:I) 1):σ t∈Ioo (0:I) 1:=by
      change (0:ℝ)<1-(t:ℝ)∧1-(t:ℝ)<1
      have h0:(0:ℝ)<(t:ℝ):=ht.1
      have h1:(t:ℝ)<1:=ht.2
      exact ⟨by linarith,by linarith⟩
    obtain ⟨s,hs,t,ht,he⟩:=actual_disk_alternating_crosscut_intersection hAD hDC hCB hB1 γ η.symm hγ hγB
      (fun t ht=>hηB _ (hSym t ht))
    exact ⟨s,hs,σ t,hSym t ht,he⟩

end GeneralMultibrot.ActualStarDiskCrossing
