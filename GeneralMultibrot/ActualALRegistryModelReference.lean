/- Actual same-index registry completion reconstruction. A chosen
trim sheet j is not reselected: two literal proper slides preserve
its actual compact endpoint labels, and the complete marked return
extends the GIVEN inverse reference over its actual filled disk.
The normalized finite iterate identity is restricted to the genuine
scaled Green domain on which the same hybrid chart conjugates.
Source pending kernel verification. -/
module
public import GeneralMultibrot.ActualALMarkedReturnCompletion
public import GeneralMultibrot.ActualALProperApproachTransfer
public import GeneralMultibrot.ActualALPhysicalLagContext
public import GeneralMultibrot.ActualALMetricStarRegistry

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALMarkedReturnCompletion GeneralMultibrot.ActualALProperApproachTransfer
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.PrimitiveActualMarkedTower
noncomputable section
namespace GeneralMultibrot.ActualALRegistryModelReference
set_option maxHeartbeats 2800000

/-- True normalized conjugacy on the open scale-H/d^t domain.
No equality of global dynamics outside the chosen PL chart is used. -/
theorem actual_normalized_iterate_scaled_domain {d:ℕ}(hd:2≤d)(a:ℂ)
    {F J:ℂ→ℂ}{H:ℝ}(hH:0<H)
    (hConj:∀z:ℂ,greenPotential d a (J z)<H/(d:ℝ)→J (F z)=criticalIter d a (J z)):
    ∀t:ℕ,∀z:ℂ,greenPotential d a (J z)<H/(d:ℝ)^t→
      J ((F^[t]) z)=(criticalIter d a)^[t] (J z):=by
  have hdR:0<(d:ℝ):=by positivity
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  intro t;induction t with
  | zero=>intro z hz;rfl
  | succ t ih=>
    intro z hz
    have hp:1≤(d:ℝ)^t:=one_le_pow₀ hd1
    have hLe:H/(d:ℝ)^(t+1)≤H/(d:ℝ):=by
      rw[pow_succ,mul_comm,←div_div]
      exact div_le_self (div_nonneg hH.le hdR.le) hp
    have hOne:=hConj z (hz.trans_le hLe)
    have hz':greenPotential d a (J (F z))<H/(d:ℝ)^t:=by
      rw[hOne,greenPotential_step d hd]
      calc
        (d:ℝ)*greenPotential d a (J z)<(d:ℝ)*(H/(d:ℝ)^(t+1)):=mul_lt_mul_of_pos_left hz hdR
        _=H/(d:ℝ)^t:=by rw[pow_succ];field_simp [hdR.ne',pow_ne_zero _ hdR.ne']
    rw[iterate_succ_apply,iterate_succ_apply,ih _ hz',hOne]

/-- Any proper homotopy avoids the actual isolating compact frontier
uniformly near either endpoint of its open time interval. -/
theorem actual_proper_region_near_end {Y U:Set ℂ}(hU:IsOpen U)
    (hFc:IsCompact (frontier U))(hFY:frontier U⊆Y)
    {H:I×J→Y}(hp:IsProperMap H){e:I}(he:e=0∨e=1)
    (hInit:∃δ>0,∀t:J,dist (t:ℝ) (e:ℝ)<δ→(H (0,t):ℂ)∈U):
    ∃δ>0,∀s:I,∀t:J,dist (t:ℝ) (e:ℝ)<δ→(H (s,t):ℂ)∈U:=by
  let C:Set Y:=Subtype.val ⁻¹'frontier U
  have hC:IsCompact C:=by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rw [show Subtype.val '' C=frontier U from by
      ext z;constructor
      · rintro ⟨w,hw,rfl⟩;exact hw
      · intro hz;exact ⟨⟨z,hFY hz⟩,hz,rfl⟩]
    exact hFc
  obtain ⟨ε,hε,hAvoid⟩:=proper_avoids_core hp hC
  obtain ⟨δ,hδ,hInit⟩:=hInit
  refine ⟨min ε δ,lt_min hε hδ,?_⟩
  intro s t ht
  have ht':(t:ℝ)<ε∨1-ε<(t:ℝ):=by
    have h:=ht.trans_le (min_le_left _ _)
    rcases he with rfl|rfl
    · left;simpa only[show ((0:I):ℝ)=0 from rfl,Real.dist_eq,sub_zero,abs_of_nonneg t.2.1.le] using h
    · right
      have h':|(t:ℝ)-1|<ε:=by simpa only[show ((1:I):ℝ)=1 from rfl,Real.dist_eq] using h
      rw [abs_of_nonpos (sub_nonpos.mpr t.2.2.le)] at h'
      linarith
  have hPath:Continuous (fun r:I=>(H (r,t):ℂ)):=
    continuous_subtypeVal.comp (hp.continuous.comp (continuous_id.prodMk continuous_const))
  have hConn:IsPreconnected (range (fun r:I=>(H (r,t):ℂ))):=isPreconnected_range hPath
  have hNo:Disjoint (range (fun r:I=>(H (r,t):ℂ))) (frontier U):=by
    refine disjoint_left.mpr ?_
    rintro z ⟨r,rfl⟩ hz
    exact hAvoid r t ht' hz
  exact hConn.subset_of_disjoint_frontier hNo
    ⟨(H (0,t):ℂ),mem_range_self (0:I),hInit t (ht.trans_le (min_le_right _ _))⟩ (mem_range_self s)

/-- The two actual proper slides transfer the exact compact label
of a completed path to another completed path. The shared middle
arc is literal, and need not separately be completed at its ends. -/
theorem actual_two_proper_slides_keep_compact_label {Y K:Set ℂ}
    (hK:IsCompact K)
    (hIso:∀O∈𝓝ˢ K,∃U:Set ℂ,IsOpen U∧K⊆U∧U⊆O∧IsCompact (frontier U)∧frontier U⊆Y)
    (γ β:C(I,ℂ)){e:I}(he:e=0∨e=1)(hγ:γ e∈K)
    (L M:I×J→Y)(hL:IsProperMap L)(hM:IsProperMap M)
    (hL0:∀t:J,(L (0,t):ℂ)=γ ⟨t.1,t.2.1.le,t.2.2.le⟩)
    (hMid:∀t:J,L (1,t)=M (0,t))
    (hM1:∀t:J,(M (1,t):ℂ)=β ⟨t.1,t.2.1.le,t.2.2.le⟩):β e∈K:=by
  by_contra hNo
  have hD:Disjoint K ({β e}:Set ℂ):=by rw[disjoint_singleton_right];exact hNo
  obtain ⟨O,V,hO,hV,hKO,hPV,hOV⟩:=normal_separation hK.isClosed (isClosed_singleton (x:=β e)) hD
  obtain ⟨U,hU,hKU,hUO,hFc,hFY⟩:=hIso O (hO.mem_nhdsSet.mpr hKO)
  obtain ⟨δ,hδ,hδ'⟩:=Metric.mem_nhds_iff.mp (γ.continuous.continuousAt (hU.mem_nhds (hKU hγ)))
  have hNear:∃δ>0,∀t:J,dist (t:ℝ) (e:ℝ)<δ→(L (0,t):ℂ)∈U:=by
    refine ⟨δ,hδ,fun t ht=>?_⟩
    rw[hL0]
    exact hδ' (show (⟨t.1,t.2.1.le,t.2.2.le⟩:I)∈ball e δ from ht)
  obtain ⟨ε,hε,hE⟩:=actual_proper_region_near_end hU hFc hFY hL he hNear
  have hMidNear:∃δ>0,∀t:J,dist (t:ℝ) (e:ℝ)<δ→(M (0,t):ℂ)∈U:=
    ⟨ε,hε,fun t ht=>hMid t ▸ hE 1 t ht⟩
  obtain ⟨η,hη,hA⟩:=actual_proper_region_near_end hU hFc hFY hM he hMidNear
  have heCl:e∈closure (Ioo (0:I) 1):=by
    rw[closure_Ioo (by norm_num:(0:I)≠1)]
    rcases he with rfl|rfl <;> norm_num
  have hNb:β⁻¹'V∩ball e η∈𝓝 e:=
    inter_mem (β.continuous.continuousAt (hV.mem_nhds (hPV (mem_singleton _)))) (ball_mem_nhds _ hη)
  obtain ⟨s,hs,hs'⟩:=mem_closure_iff_nhds.mp heCl _ hNb
  let t:J:=⟨s.1,hs'.1,hs'.2⟩
  have hβU:β s∈U:=by
    have hh:=hA 1 t (show dist (t:ℝ) (e:ℝ)<η from hs.2)
    rw[hM1] at hh
    exact hh
  exact disjoint_left.1 hOV (hUO hβU) hs.1

/-- Complete the SAME selected inverse reference of the actual marked
return, retain both physical compact labels, and retain a continuous
model projection of the complete literal path. No new choice of
sheet index or assumption of singleton prime-end impression. -/
theorem actual_AL_registry_model_reference {d n E m:ℕ}(hd:2≤d)(hE:0<E){a:ℂ}
    {Y Y' C C':Set ℂ}(A:FilledEnd Y C)(B:FilledEnd Y' C')
    (R:MarkedReturn A B ((criticalIter d a)^[n]) E)
    {K:Fin m→Set ℂ}(P:PhysicalHoles A.D K)(hDb:IsBounded A.D)
    (γ ξ:C(I,ℂ))(hξ:∀t,ξ t∈B.D){i₀ i₁:Fin m}(hi₀:γ 0∈K i₀)(hi₁:γ 1∈K i₁)
    {q:ℕ}(Q:Fin q→ℂ→ℂ)(Good:Fin q→Prop)(j:Fin q)(hj:Good j)(r:ℝ)
    (βstar:Fin q→J→physicalDomain A.D K)(hc:Continuous (βstar j))
    (hLift:∀t:J,R.G (βstar j t)=ξ ⟨t.1,t.2.1.le,t.2.2.le⟩)
    (L M:I×J→physicalDomain A.D K)(hL:IsProperMap L)(hM:IsProperMap M)
    (hL0:∀t:J,(L (0,t):ℂ)=γ ⟨t.1,t.2.1.le,t.2.2.le⟩)
    (hL1:∀t:J,(L (1,t):ℂ)=Q j ((r:ℂ)+(t.1:ℂ)*Complex.I))
    (hM0:∀t:J,(M (0,t):ℂ)=Q j ((r:ℂ)+(t.1:ℂ)*Complex.I))
    (hM1:∀t:J,M (1,t)=βstar j t)
    {Jchart:ℂ→ℂ}(hJ:Continuous Jchart):
    ∃β ψ:C(I,ℂ),Good j∧(∀t,β t∈A.D)∧(∀t,R.G (β t)=ξ t)∧
      (∀t:J,β ⟨t.1,t.2.1.le,t.2.2.le⟩=(βstar j t:ℂ))∧
      β 0∈K i₀∧β 1∈K i₁∧(∀t,ψ t=Jchart (A.Q (β t)))∧
      ψ 0∈Jchart '' (A.Q '' K i₀)∧ψ 1∈Jchart '' (A.Q '' K i₁):=by
  let g:J→A.D:=fun t=>⟨(βstar j t:ℂ),(βstar j t).2.1⟩
  have hgc:Continuous g:=(continuous_subtypeVal.comp hc).subtype_mk _
  obtain ⟨β,hβD,hβEq,hβ⟩:=actual_marked_return_complete_given_path hd hE A B R ξ hξ g hgc hLift
  have hMid:∀t:J,L (1,t)=M (0,t):=fun t=>Subtype.ext ((hL1 t).trans (hM0 t).symm)
  have hLast:∀t:J,(M (1,t):ℂ)=β ⟨t.1,t.2.1.le,t.2.2.le⟩:=fun t=>
    (congrArg Subtype.val (hM1 t)).trans (hβ t).symm
  have hi:β 0∈K i₀:=actual_two_proper_slides_keep_compact_label (P.compact i₀)
    (actual_AL_fine_palette_isolating_neighborhood P hDb i₀) γ β (Or.inl rfl) hi₀ L M hL hM hL0 hMid hLast
  have hj':β 1∈K i₁:=actual_two_proper_slides_keep_compact_label (P.compact i₁)
    (actual_AL_fine_palette_isolating_neighborhood P hDb i₁) γ β (Or.inr rfl) hi₁ L M hL hM hL0 hMid hLast
  let ψ:C(I,ℂ):=⟨Jchart∘A.Q∘β,hJ.comp (A.Qdiff.continuousOn.comp_continuous β.continuous hβD)⟩
  exact ⟨β,ψ,hj,hβD,hβEq,hβ,hi,hj',fun _=>rfl,mem_image_of_mem _ (mem_image_of_mem _ hi),
    mem_image_of_mem _ (mem_image_of_mem _ hj')⟩

end GeneralMultibrot.ActualALRegistryModelReference
