/- Physical primitive Base assembly features (literal selected class metric, canonical retained walk, actual end labels and component index). Original drafts archived exactly; all namespaces preserved. -/
module
public import GeneralMultibrot.ActualPrimitiveSelectedSourceImmersion
public import GeneralMultibrot.ActualPrimitiveAlignedMetricChain
public import GeneralMultibrot.ActualPrimitiveRetainedAssemblyRecovery
public import GeneralMultibrot.ActualPrimitiveFullLeafRefinement
public import GeneralMultibrot.PrimitiveCanonicalLeafRealization
public import GeneralMultibrot.ActualPrimitiveDiagramSetupChain
public import GeneralMultibrot.ActualPrimitiveArchContactBridge
public import GeneralMultibrot.ActualPrimitiveThinSourceHoles
public import GeneralMultibrot.ActualPrimitivePhysicalGapPaths
@[expose] public section
/- Exact original draft ActualPrimitiveSelectedClassMetric.lean; SHA archive retained. -/
section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveAlignedClassMetric
namespace GeneralMultibrot.ActualPrimitiveSelectedClassMetric
set_option maxHeartbeats 3000000
variable {ι:Type}{Y X:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(b:Arc P h)(R:Rec b)
variable (G:ℂ→ℂ)(hG:DifferentiableOn ℂ G (S (h b.e)))(hGn:∀z∈S (h b.e),deriv G z≠0)
variable (r₀ r₁ δ₀ δ₁:ℝ)(h₀:r₀<δ₀*h b.e)(h₁:r₁<δ₁*h b.f)
    (hδ:δ₀+δ₁<1)(hCost:2*(δ₀+δ₁)*(b.wid+1)≤1)
variable (g:J→X)
variable (hLift:∀g':J→X,PHom g g'→∃w:C(J,ℂ),(∀t,w t∈S (h b.e))∧
        (∀t,G (w t)=(g' t:ℂ))∧(∀ε>0,∃s>0,∀t:J,(t:ℝ)<s→(w t).im<r₀+ε)∧
        ∀ε>0,∃s>0,∀t:J,1-s<(t:ℝ)→(b.T (w t)).im<r₁+ε)
include H R hG hGn h₀ h₁ hδ hCost hLift in
/-- Every smooth actual normalized gap in this one source class has
length at least 1 in one physical plane metric with the exact selected
area bound. Arbitrarily small end-height excess suffices; no false
endpoint continuity of the conformal coordinate is presumed. -/
theorem actual_selected_source_class_metric:
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (b.wid+1)∧
      ∀(g':J→X)(hHom:PHom g g')(f v:ℝ→ℂ),(∀t:J,f t=(g' t:ℂ))→
        (∀u∈Ioo (0:ℝ) 1,HasDerivAt f (v u) u)→
        1≤∫⁻u in Ioo (0:ℝ) 1,ρ (f u)*‖v u‖ₑ:=by
  obtain ⟨ρ,hρ,hArea,hLength⟩:=actual_selected_class_test H b R G hG hGn hδ hCost
  refine ⟨ρ,hρ,hArea,?_⟩
  intro g' hHom f v hF hD
  obtain ⟨w,hw,hW,hLo,hHi⟩:=hLift g' hHom
  obtain ⟨s,hs,hS⟩:=hLo (δ₀*h b.e-r₀) (sub_pos.2 h₀)
  obtain ⟨t,ht,hT⟩:=hHi (δ₁*h b.f-r₁) (sub_pos.2 h₁)
  let c:ℝ:=min s (1/4)/2
  let d:ℝ:=1-min t (1/4)/2
  have hc:0<c:=by dsimp [c];positivity
  have hds:0<1-d:=by dsimp [d];linarith [lt_min ht (show (0:ℝ)<1/4 by norm_num)]
  have hcs:c<s:=by dsimp [c];linarith [min_le_left s (1/4:ℝ)]
  have hcd:c<d:=by dsimp [c,d];linarith [min_le_right s (1/4:ℝ),min_le_right t (1/4:ℝ)]
  have hdt:1-t<d:=by dsimp [d];linarith [min_le_left t (1/4:ℝ)]
  have hd:d<1:=by linarith
  have hSub:Icc c d⊆J:=fun u hu=>⟨hc.trans_le hu.1,hu.2.trans_lt hd⟩
  let W:ℝ→ℂ:=fun u=>if hu:u∈J then w ⟨u,hu⟩ else 0
  have hWCont:ContinuousOn W (Icc c d):=by
    rw [continuousOn_iff_continuous_domRestrict]
    let j:Icc c d→J:=fun x=>⟨x,hSub x.property⟩
    have hj:Continuous j:=continuous_subtype_val.subtype_mk _
    exact (w.continuous.comp hj).congr (fun u=>by change w (j u)=W u;dsimp [W];rw [dif_pos (hSub u.property)])
  have hWL(u:ℝ)(hu:u∈Icc c d):W u∈S (h b.e):=by dsimp [W];rw [dif_pos (hSub hu)];exact hw _
  have hProj(u:ℝ)(hu:u∈Icc c d):G (W u)=f u:=by dsimp [W];rw [dif_pos (hSub hu)];exact (hW _).trans (hF ⟨u,hSub hu⟩).symm
  have hcJ:c∈J:=hSub ⟨le_rfl,hcd.le⟩
  have hdJ:d∈J:=hSub ⟨hcd.le,le_rfl⟩
  have hC:(W c).im/h b.e≤δ₀:=by
    dsimp [W];rw [dif_pos hcJ,div_le_iff₀ (H.pos _)]
    have he:=hS ⟨c,hcJ⟩ hcs
    change (w ⟨c,hcJ⟩).im<r₀+(δ₀*h b.e-r₀) at he
    linarith
  have hD':(b.T (W d)).im/h b.f≤δ₁:=by
    dsimp [W];rw [dif_pos hdJ,div_le_iff₀ (H.pos _)]
    have he:=hT ⟨d,hdJ⟩ hdt
    change (b.T (w ⟨d,hdJ⟩)).im<r₁+(δ₁*h b.f-r₁) at he
    linarith
  have hDD:∀u∈Ioo c d,HasDerivAt f (v u) u:=fun u hu=>hD u ⟨hc.trans hu.1,hu.2.trans hd⟩
  have hL:=hLength c d W f v hcd.le hWCont hWL hProj hDD (Or.inl ⟨hC,hD'⟩)
  have hMono:(∫⁻u in Ioo c d,ρ (f u)*ENNReal.ofReal ‖v u‖)≤∫⁻u in Ioo (0:ℝ) 1,ρ (f u)*ENNReal.ofReal ‖v u‖:=
    lintegral_mono_set (Ioo_subset_Ioo hc.le hd.le)
  simpa only [ofReal_norm] using hL.trans hMono
end GeneralMultibrot.ActualPrimitiveSelectedClassMetric
end

/- Exact original draft ActualPrimitiveSelectedSegMetric.lean; SHA archive retained. -/
section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveProperLiftClasses
open GeneralMultibrot.ActualPrimitiveProperClassEquiv GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedNontrivial
open GeneralMultibrot.ActualPrimitiveOriginalEndModels GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveTrimmedTargetClasses GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveRadialJoint GeneralMultibrot.ActualPrimitiveProjectedGapExclusion
open GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift GeneralMultibrot.ActualPrimitiveSelectedSourceImmersion
open GeneralMultibrot.ActualPrimitiveSelectedClassMetric
namespace GeneralMultibrot.ActualPrimitiveSelectedSegMetric
set_option maxHeartbeats 4000000
variable {d n p:ℕ}{c:ℂ}(hd:2≤d)
variable {U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
local notation "Y₀"=>physicalDomain U K
local notation "F"=> (criticalIter d c)^[n]
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (C:PhysicalHoles U K)(Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (r:Option (Fin p)→ℝ)(hr:∀e,0≤r e∧r e<L.k e/2)
    (hY:IsOpen (physicalDomain U K))(hC:∀B:Set ℂ,IsCompact B→B⊆physicalDomain U K→∀i,Bᶜ∈physicalF U K i)
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L r}
    (hE:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (r e) (L.k e/2)) x)
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L r (fun e=>radialPull (r e) (L.k e/2)) x)
local notation "V"=>trimmed H L r
local notation "X"=>physicalSource (d:=d) (c:=c) (n:=n) V
variable {D A:Type}{Ns:Option D→Filter ℂ}{Ps:Option D→ℂ→ℂ}{hs:Option D→ℝ}
variable (Hs:Sys (physicalSource (d:=d) (c:=c) (n:=n) (trimmed H L r)) Ns Ps hs)(Ls:LowSystem Hs)
    (b:A→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))

include C Ex hr hC hE hEi in
theorem actual_selected_seg_metric (s:Seg Hs Ls)(α:A)
    (hSel:proj Hs Ls H L (q H L r (E:=E) (d:=d) (c:=c) (n:=n) hd)
       (q_proper H L r (E:=E) (d:=d) (c:=c) (n:=n) hd) b hneq hY s=some α)
    (R:Rec (b α)){K₀:Set ℂ}{e₀:ℕ}
    (M:EndModel (F ⁻¹' Y₀) K₀ (P (b α).e) F (h (b α).e) e₀)
    (O:Set ℂ)(hO:O∈Ns (some (src Hs Ls s)))
    (hSeeds:∀z∈O∩(F ⁻¹' Y₀),∃u∈S M.h,M.P u=z∧M.T u∈S (L.k (b α).e))
    (δ₀ δ₁:ℝ)(h0:r (b α).e<δ₀*h (b α).e)(h1:r (b α).f<δ₁*h (b α).f)
    (hδ:δ₀+δ₁<1)(hCost:2*(δ₀+δ₁)*((b α).wid+1)≤1):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal ((b α).wid+1)∧
      ∀(s':GenuineSegment Hs Ls)(hSame:mk Hs Ls s'=s)(f v:ℝ→ℂ),
        (∀t:J,f t=(s'.path t:ℂ))→(∀t∈Ioo (0:ℝ) 1,HasDerivAt f (v t) t)→
        1≤∫⁻u in Ioo (0:ℝ) 1,ρ (f u)*‖v u‖ₑ:=by
  let g:GenuineSegment Hs Ls:=Quotient.out s
  have hg:mk Hs Ls g=s:=Quotient.out_eq s
  have hSrc:g.src=src Hs Ls s:=by rw [←hg,mk_src]
  have hSel':rawProj Hs Ls (q H L r (E:=E) (d:=d) (c:=c) (n:=n) hd) b g=some α:=by
    rw [←hg] at hSel;exact hSel
  obtain ⟨B,hB⟩:=(rawProj_some_iff Hs Ls H L
    (q H L r (E:=E) (d:=d) (c:=c) (n:=n) hd) b hneq hY g α).1 hSel'
  let Q:=physicalProjection (d:=d) (c:=c) (n:=n) V
  have hQ:IsProperMap Q:=actual_polynomial_projection_proper hd V
  have hPath:pulledPath H L r (E:=E) (Q∘g.path)=
      q H L r (E:=E) (d:=d) (c:=c) (n:=n) hd∘g.path:=by funext t;exact Subtype.ext rfl
  obtain ⟨B',hB'⟩:=actual_marked_path_in_class H L C Ex hY (b α) B
    (pulledPath H L r (E:=E) (Q∘g.path)) (by rw [hPath];exact phom_symm hB)
  have hSub:X⊆F ⁻¹' Y₀:=fun z hz=>hz.1
  have hOpen:IsOpen (F ⁻¹' Y₀):=hY.preimage (iterate_holo d c n).continuous
  have hSeed:∃δ>0,∀t:J,(t:ℝ)<δ→∃u∈S M.h,M.P u=(g.path t:ℂ)∧M.T u∈S (L.k (b α).e):=by
    obtain ⟨ε,hε,hLow⟩:=(Hs.af (some g.src)).low O (hSrc.symm ▸ hO)
    obtain ⟨δ,hδ,hD⟩:=g.start (min ε (hs (some g.src))) (lt_min hε (Hs.pos _))
    refine ⟨δ,hδ,fun t ht=>?_⟩
    obtain ⟨u,hu,hEq⟩:=hD t ht
    have huM:u∈S (hs (some g.src)):=S_mono (min_le_right _ _) hu
    have hMem:(g.path t:ℂ)∈O:=hEq ▸ hLow u huM (hu.2.trans_le (min_le_left _ _))
    exact hSeeds _ ⟨hMem,hSub (g.path t).property⟩
  obtain ⟨G,hG,hGn,hLift⟩:=actual_selected_source_immersion H L C Ex r hr hY hC hE hEi hOpen hSub Q hQ
    (fun z=>rfl) (b α) M g.path g.proper B' hB' hSeed
  obtain ⟨ρ,hρ,hArea,hTest⟩:=actual_selected_source_class_metric H (b α) R G hG hGn
    (r (b α).e) (r (b α).f) δ₀ δ₁ h0 h1 hδ hCost g.path hLift
  refine ⟨ρ,hρ,hArea,fun s' hSame f v hf hD=>?_⟩
  have he:mk Hs Ls g=mk Hs Ls s':=hg.trans hSame.symm
  have hHom:PHom g.path s'.path:=Quotient.exact he
  exact hTest s'.path hHom f v hf hD
end GeneralMultibrot.ActualPrimitiveSelectedSegMetric
end

/- Exact original draft ActualPrimitiveCanonicalRetainedLeaf.lean; SHA archive retained. -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.RouteArcCount GeneralMultibrot.RouteOrder
open GeneralMultibrot.PrimitiveCanonicalLeafRealization GeneralMultibrot.PrimitiveCanonicalProperNontrivial
open GeneralMultibrot.ActualPrimitiveNormalizedLeaf GeneralMultibrot.ActualPrimitiveRawContactPartition
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitiveNontrivialPhysicalLeaf
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualFiniteContactWalk
namespace GeneralMultibrot.ActualPrimitiveCanonicalRetainedLeaf
set_option maxHeartbeats 4000000
variable {p m q:ℕ}{U₀ U:Set ℂ}{K₀:Fin p→Set ℂ}{K:Fin q→Set ℂ}
local notation "Y₀"=>physicalDomain U₀ K₀
local notation "X"=>physicalDomain U K
variable {P₀:Option (Fin p)→ℂ→ℂ}{h₀:Option (Fin p)→ℝ}
    (H₀:Sys (physicalDomain U₀ K₀) (physicalF U₀ K₀) P₀ h₀)(L₀:LowSystem H₀)
    (C₀:PhysicalHoles U₀ K₀)(hY:IsOpen (physicalDomain U₀ K₀))
variable {a:Fin m→Arc P₀ h₀}(D:MeasuredCanonicalFamily H₀ a)
variable (A:Arch ℂ (Option (Fin q)))(hA:∀e,A.isle e=endBoundary U K e)
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)

include L₀ C₀ hY hA Ex in
/-- A genuine inner leaf in the original physical exterior starts
and terminates in actual primary disks. Choose compact real heights
from the true end filters, enumerate the actual contacts, and trim
the nontrivial segment list at its first actual primary/outer return. -/
theorem actual_canonical_retained_leaf (Prim:Set (Fin q))(j:Fin m){x:ℝ}(hx:x∈Ioo 0 (D.X j))
    {i k:Fin p}(hStart:(a j).e=some i)(hFinish:(a j).f=some k)
    {e f:Fin q}(he:e∈Prim)(hf:f∈Prim)(hPhase:e=f→i=k)
    (V W:Set ℂ)(hVo:IsOpen V)(hWo:IsOpen W)
    (hV:K₀ i⊆V)(hW:K₀ k⊆W)
    (hVE:V⊆A.isle (some e))(hWF:W⊆A.isle (some f))
    (hFinite:∀s t:ℝ,0<s→t<1→(boundaryContacts A (leaf D j x) s t).Finite)
    (hXY:X⊆Y₀)
    (B:Set ℂ)(hBo:IsOpen B)(hBs:IsSimplyConnected B)(hBb:Bornology.IsBounded B)
    (hCoreC:IsCompact (K₀ i))(hCoreConn:IsPreconnected (K₀ i))(hCoreFull:IsPreconnected (K₀ i)ᶜ)
    (hCoreNon:(K₀ i).Nontrivial)(hCoreB:K₀ i⊆B)(hBY:B\K₀ i⊆Y₀)(hKY:Disjoint (K₀ i) Y₀)
    (hIsle:A.isle (some e)∩Y₀⊆B\K₀ i)
    (hColl:∀z:X,z∈O H L (some e)→(z:ℂ)∈B\K₀ i):
    Nonempty (PhysicalWalk (U:=U) (K:=K) Prim (leaf D j x) e):=by
  let g:=realLeaf H₀ D j hx
  have hg:IsProperMap g:=leaf_proper H₀ D j hx (physical_end_avoids_compact C₀)
  have hNon:¬PTriv g:=actual_nontrivial H₀ L₀ hY (markedLeaf H₀ D j hx)
  have hG(u:J):leaf D j x u=(g u:ℂ):=rfl
  have hLo(Z:Set ℂ)(hZo:IsOpen Z)(hZ:K₀ i⊆Z):∃s>0,∀u:J,(u:ℝ)<s→(g u:ℂ)∈Z:=by
    have hMem:Z∈physicalF U₀ K₀ (a j).e:=by rw [hStart];exact hZo.mem_nhdsSet.2 hZ
    exact ev_low (D.start j x hx Z hMem)
  have hHi(Z:Set ℂ)(hZo:IsOpen Z)(hZ:K₀ k⊆Z):∃s>0,∀u:J,1-s<(u:ℝ)→(g u:ℂ)∈Z:=by
    have hMem:Z∈physicalF U₀ K₀ (a j).f:=by rw [hFinish];exact hZo.mem_nhdsSet.2 hZ
    exact ev_high (D.finish j x hx Z hMem)
  obtain ⟨s,hs,hS⟩:=hLo V hVo hV
  obtain ⟨t,ht,hT⟩:=hHi W hWo hW
  let l:=min s (1/4:ℝ)/2
  let r:=1-min t (1/4:ℝ)/2
  have hl:0<l:=by dsimp [l];positivity
  have hr:r<1:=by dsimp [r];linarith [lt_min ht (show (0:ℝ)<1/4 by norm_num)]
  have hlr:l<r:=by dsimp [l,r];linarith [min_le_right s (1/4:ℝ),min_le_right t (1/4:ℝ)]
  have hls:l<s:=by dsimp [l];linarith [min_le_left s (1/4:ℝ)]
  have hrt:1-t<r:=by dsimp [r];linarith [min_le_left t (1/4:ℝ)]
  have hSub:Icc l r⊆J:=fun u hu=>⟨hl.trans_le hu.1,hu.2.trans_lt hr⟩
  have hlM:leaf D j x l∈A.isle (some e):=hVE (hS ⟨l,hSub ⟨le_rfl,hlr.le⟩⟩ hls)
  have hrM:leaf D j x r∈A.isle (some f):=hWF (hT ⟨r,hSub ⟨hlr.le,le_rfl⟩⟩ hrt)
  have hgcJ:ContinuousOn (leaf D j x) J:=fun u hu=>((actual_leaf_smooth D j hx).1 u hu).continuousAt.continuousWithinAt
  have hgc:ContinuousOn (leaf D j x) (Icc l r):=hgcJ.mono hSub
  obtain ⟨n,hn,T,Lb,hMono,hT0,hTn,hL0,hLn,hAt,hAlt,_⟩:=actual_raw_contact_partition A hlr hgc (hFinite l r hl hr) hlM hrM
  have hTF:∀u≤n,T u∈J:=fun u hu=>hSub (hAt u hu).1
  have hC:ContinuousOn (leaf D j x) (Icc (T 0) (T n)):=by rw [hT0,hTn];exact hgc
  have hNonGap:e≠f∨∃u<n,FreeGap A (leaf D j x) T u∧∃γ:C(unitInterval,ℂ),
      (∀v:unitInterval,γ v=leaf D j x (T u+(v:ℝ)*(T (u+1)-T u)))∧
      ∃hh:∀u:unitInterval,u≠0→u≠1→γ u∈X,¬PTriv (gapPath γ hh):=by
    by_cases hh:e=f
    · right
      have hSame:=hPhase hh
      subst k
      have hTail(u:J)(hu:(u:ℝ)∉Ioo (T 0) (T n)):(g u:ℂ)∈A.isle (some e):=by
        rw [hT0,hTn] at hu
        have he':(u:ℝ)≤l∨r≤(u:ℝ):=by simpa only [mem_Ioo,not_and_or,not_lt] using hu
        rcases he' with hle|hge
        · exact hVE (hS u (hle.trans_lt hls))
        · rw [hh];exact hWF (hT u (hrt.trans_le hge))
      exact actual_nontrivial_leaf_has_gap A hA H L Ex hXY hBo hBs hBb hCoreC hCoreConn hCoreFull hCoreNon
        hCoreB hBY hKY g hg hNon hLo hHi (leaf D j x) hG hn hMono hTF (fun u hu=>(hAt u hu).2)
        hAlt hL0 hTail hIsle hColl
    · exact Or.inl hh
  exact actual_retained_physical_walk A hA H L Ex Prim (leaf D j x) hn hMono hTF hC
    (fun u hu=>(hAt u hu).2) hAlt hL0 hLn he hf hNonGap
end GeneralMultibrot.ActualPrimitiveCanonicalRetainedLeaf
end

/- Exact original draft ActualPrimitiveSegmentMarkTransport.lean; SHA archive retained. -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveProperLiftClasses
open GeneralMultibrot.ActualPrimitiveProperClassEquiv GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedGapExclusion
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveTrimmedLowNear
namespace GeneralMultibrot.ActualPrimitiveSegmentMarkTransport
set_option maxHeartbeats 3000000

/-- Source terminal fine label, as for the initial one, gives
actual low raw target neighborhood by the same projection. -/
theorem actual_low_projection_of_source_finish {D:Type}{X K:Set ℂ}
    {N:Option D→Filter ℂ}{P:Option D→ℂ→ℂ}{h:Option D→ℝ}
    (H:Sys X N P h)(L:LowSystem H)
    {F:ℂ→ℂ}(hF:Continuous F){B O V A:Set ℂ}
    (hOo:IsOpen O)(hBO:closure B⊆O)(hRaw:O∩V⊆A)
    (hMap:MapsTo F K (closure B))(hX:MapsTo F X V)
    (s:GenuineSegment H L)(hSrc:N s.tgt=𝓝ˢ K):
    ∃r>0,∀t:J,1-r<(t:ℝ)→F (s.path t)∈A:=by
  have hKO:K⊆F ⁻¹' O:=fun z hz=>hBO (hMap hz)
  have hN:F ⁻¹' O∈N s.tgt:=by rw [hSrc];exact (hOo.preimage hF).mem_nhdsSet.2 hKO
  obtain ⟨ε,hε,hLow⟩:=(H.af s.tgt).low (F ⁻¹' O) hN
  obtain ⟨r,hr,hR⟩:=s.finish (min ε (h s.tgt)) (lt_min hε (H.pos _))
  refine ⟨r,hr,fun t ht=>hRaw ⟨?_,hX (s.path t).2⟩⟩
  obtain ⟨z,hz,hP⟩:=hR t ht
  exact hP ▸ hLow z (S_mono (min_le_right _ _) hz) (hz.2.trans_le (min_le_left _ _))

/-- Outer fine end: exact polynomial properness ensures any compact
subset of the outer original target is eventually avoided by every
genuine physical source terminal tail. -/
theorem actual_outer_source_finish {D:Type}{X U V:Set ℂ}
    {N:Option D→Filter ℂ}{P:Option D→ℂ→ℂ}{h:Option D→ℝ}
    (H:Sys X N P h)(L:LowSystem H)
    {F:ℂ→ℂ}(hF:IsProperMap F)(hX:MapsTo F X V)
    {B:Set ℂ}(hB:IsCompact B)(hBU:B⊆U){A:Set ℂ}(hRaw:V\B⊆A)
    (s:GenuineSegment H L)(hEnd:s.tgt=none)(hN:N none=outerF (F ⁻¹' U)):
    ∃r>0,∀t:J,1-r<(t:ℝ)→F (s.path t)∈A:=by
  have hK:IsCompact (F ⁻¹' B):=hF.isCompact_preimage hB
  have hNF:(F ⁻¹' B)ᶜ∈N none:=by
    rw [hN];exact ⟨F ⁻¹' B,preimage_mono hBU,hK,subset_rfl⟩
  obtain ⟨ε,hε,hLow⟩:=(H.af none).low _ hNF
  obtain ⟨r,hr,hR⟩:=s.finish (min ε (h none)) (lt_min hε (H.pos _))
  refine ⟨r,hr,fun t ht=>hRaw ⟨hX (s.path t).2,?_⟩⟩
  obtain ⟨z,hz,hP⟩:=hR t ht
  rw [hEnd] at hP
  exact hP ▸ hLow z (S_mono (min_le_right _ _) hz) (hz.2.trans_le (min_le_left _ _))

variable {p d n:ℕ}{c:ℂ}{U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
local notation "Y₀"=>physicalDomain U K
local notation "F"=>(criticalIter d c)^[n]
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (r:Option (Fin p)→ℝ)(hr:∀e,0≤r e∧r e<L.k e/2)
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L r}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L r (fun e=>radialPull (r e) (L.k e/2)) x)
local notation "V"=>trimmed H L r
local notation "X"=>physicalSource (d:=d) (c:=c) (n:=n) V

include hr hEi in
theorem actual_inverse_trim_preserves_low (e:Option (Fin p))(z:V)
    (hz:(z:ℂ)∈P e '' S (L.k e)):
    (E.symm z:ℂ)∈P e '' S (L.k e):=by
  obtain ⟨w,hw,hW⟩:=hz
  have hwu:r e<w.im:=z.property.2 e w hw hW
  have hM:=pull_maps H L r hr e ⟨hwu,hw.2⟩
  refine ⟨radialLift (radialPull (r e) (L.k e/2)) w,?_,?_⟩
  · change (radialLift (radialPull (r e) (L.k e/2)) w).im∈Ioo 0 (L.k e)
    rw [radialLift_im];exact hM
  · exact (actual_trim_inverse_formula H L r hr hEi hw hW).symm

variable {D A:Type}{Ns:Option D→Filter ℂ}{Ps:Option D→ℂ→ℂ}{hs:Option D→ℝ}
variable (Hs:Sys (physicalSource (d:=d) (c:=c) (n:=n) (trimmed H L r)) Ns Ps hs)(Ls:LowSystem Hs)
    (b:A→Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))

include hr hEi in
/-- Exact oriented target markings from literal raw low tails of a
genuine physical source proper segment. In particular a genuinely
outer terminal end can never project to a selected inner arc. -/
theorem actual_projected_seg_labels (hd:2≤d)(hY:IsOpen Y₀)
    (s:GenuineSegment Hs Ls)(α:A)
    (hSel:proj Hs Ls H L (q H L r (E:=E) (d:=d) (c:=c) (n:=n) hd)
       (q_proper H L r (E:=E) (d:=d) (c:=c) (n:=n) hd) b hneq hY (mk Hs Ls s)=some α)
    (e f:Option (Fin p))
    (hStart:∃δ>0,∀t:J,(t:ℝ)<δ→F (s.path t)∈P e '' S (L.k e))
    (hFinish:∃δ>0,∀t:J,1-δ<(t:ℝ)→F (s.path t)∈P f '' S (L.k f)):
    (b α).e=e∧(b α).f=f:=by
  let Q:=physicalProjection (d:=d) (c:=c) (n:=n) V
  change (b α).e=e∧(b α).f=f
  refine actual_segment_projection_marks Hs Ls H L _ _ b hneq hY s α hSel e f ?_ ?_
  · obtain ⟨δ,hδ,hD⟩:=hStart
    refine ⟨δ,hδ,fun t ht=>?_⟩
    change (E.symm (Q (s.path t)):ℂ)∈P e '' S (L.k e)
    exact actual_inverse_trim_preserves_low H L r hr hEi e (Q (s.path t)) (hD t ht)
  · obtain ⟨δ,hδ,hD⟩:=hFinish
    refine ⟨δ,hδ,fun t ht=>?_⟩
    change (E.symm (Q (s.path t)):ℂ)∈P f '' S (L.k f)
    exact actual_inverse_trim_preserves_low H L r hr hEi f (Q (s.path t)) (hD t ht)
end GeneralMultibrot.ActualPrimitiveSegmentMarkTransport
end

/- Exact original draft ActualPrimitiveIndexedArch.lean; SHA archive retained. -/
section
noncomputable section
open Set Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.RouteOrder GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualFiniteContactWalk
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.ActualPrimitiveClosedSourceArch GeneralMultibrot.ActualPrimitiveArchContactBridge
open GeneralMultibrot.ActualPrimitiveGoodLeaves
namespace GeneralMultibrot.ActualPrimitiveIndexedArch
set_option maxHeartbeats 2000000
variable {X D E:Type}[TopologicalSpace X]

def reindexArch (A:Arch X D)(e:E≃D):Arch X E where
  isle:=A.isle∘e
  intr:=A.intr∘e
  W:=A.W
  fin:=letI:=A.fin;Finite.of_injective e e.injective
  closed:=fun i=>A.closed (e i)
  io:=fun i=>A.io (e i)
  disj:=fun i j x hi hj=>e.injective (A.disj (e i) (e j) x hi hj)
  sub:=fun i=>A.sub (e i)
  dense:=fun i=>A.dense (e i)

theorem reindex_boundary_contacts(A:Arch X D)(e:E≃D)(g:ℝ→X)(s t:ℝ):
    boundaryContacts (reindexArch A e) g s t=boundaryContacts A g s t:=by
  ext u;constructor
  · rintro ⟨hu,i,hi,hi'⟩;exact ⟨hu,e i,hi,hi'⟩
  · rintro ⟨hu,i,hi,hi'⟩
    refine ⟨hu,e.symm i,?_,?_⟩
    · change g u∈A.isle (e (e.symm i));simpa using hi
    · change g u∉A.intr (e (e.symm i));simpa using hi'

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:Marked d p c}
local notation "n"=>τ*p
local notation "F"=>(criticalIter d c)^[n]

theorem actual_indexed_source_arch (O:Outer M)(hd:2≤d)(hc:c∈multibrotSet d)
    (hO:O.U={z:ℂ|greenPotential d c z<1})
    (hJ:∀i,TauCeti.IsJordanDomain (M.B i))
    (hClosed:Pairwise (Disjoint on fun i=>closure (M.B i)))
    (hSub:∀i,closure (M.B i)⊆O.U)
    {q:ℕ}(e:Fin q≃M.level n):
    ∃A:Arch ℂ (Option (Fin q)),(∀i,A.isle i=endBoundary (F ⁻¹' O.U) (fun j=>closure (e j).val) i)∧
      ∀g:ℝ→ℂ,{y∈Ioo (0:ℝ) 1|sourceContact (τ:=τ) O (g y)}.Finite→
        ∀a b:ℝ,0<a→b<1→(boundaryContacts A g a b).Finite:=by
  let B:=actual_source_arch (τ:=τ) O hd hc hO hJ hClosed hSub
  let E':Option (Fin q)≃Option (M.level n):=Equiv.optionCongr e
  let A:=reindexArch B E'
  refine ⟨A,?_,?_⟩
  · rintro (_|i)
    · rfl
    · rfl
  · intro g hFin a b ha hb
    rw [reindex_boundary_contacts B E']
    exact actual_arch_finite_contacts O hd hc hO hJ hClosed hSub hFin ha hb
end GeneralMultibrot.ActualPrimitiveIndexedArch
end
