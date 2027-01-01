/- Actual factor relative homotopy and entire canonical selected target-class plane metric. -/
module
public import GeneralMultibrot.PrimitiveActualGaloisFactor
public import GeneralMultibrot.ActualPrimitiveRawBridgeChain
public import GeneralMultibrot.ActualPrimitivePhysicalBaseFeatures
public import GeneralMultibrot.ActualPrimitiveRetainedAssemblyRecovery
@[expose] public section
section
/- Exact source draft ActualPrimitiveGaloisBridgeHomotopy.lean SHA archived. -/
noncomputable section
open Set Filter Topology Function
namespace GeneralMultibrot.ActualPrimitiveGaloisBridgeHomotopy
set_option maxHeartbeats 2000000
local notation "I"=>unitInterval
variable {S E X:Type*}[TopologicalSpace S][TopologicalSpace E][TopologicalSpace X]
variable {P:E→X}{G:S→X}{F:S→E}(hp:IsCoveringMap P)(hG:IsCoveringMap G)
variable (hF:Continuous F)(hComp:∀z,P (F z)=G z)

include hp hG hF hComp in
/-- Exact relative-endpoint downstairs path deformation, lifted through
the genuine Galois projection and reflected in its distinguished factor
coordinate by covering-map uniqueness. -/
theorem actual_factor_relative_homotopy (γ:C(I,S))(B:C(I×I,E))
    (hB0:∀u,B (0,u)=F (γ u))
    (hEnds:∀t,B (t,0)=B (0,0)∧B (t,1)=B (0,1)):
    ∃L:C(I×I,S),(∀q,F (L q)=B q)∧(∀u,L (0,u)=γ u)∧
      ∀t,L (t,0)=γ 0∧L (t,1)=γ 1:=by
  let B':C(I×I,X):=⟨fun q=>P (B q),hp.continuous.comp B.continuous⟩
  have hInit(u:I):B' (0,u)=G (γ u):=by change P (B (0,u))=G (γ u);rw [hB0,hComp]
  let L:=hG.liftHomotopy B' γ hInit
  have hL(q:I×I):G (L q)=P (B q):=congrFun (hG.liftHomotopy_lifts B' γ hInit) q
  have hL0(u:I):L (0,u)=γ u:=hG.liftHomotopy_zero B' γ hInit u
  have hEq:(fun q:I×I=>F (L q))=(fun q=>B q):=by
    refine hp.eq_of_comp_eq (hF.comp L.continuous) B.continuous ?_ (0,0) ?_
    · funext q
      change P (F (L q))=P (B q)
      rw [hComp,hL]
    · change F (L (0,0))=B (0,0)
      rw [hL0,hB0]
  refine ⟨L,congrFun hEq,hL0,?_⟩
  intro t
  have hFix(u:I)(hU:∀t,B (t,u)=B (0,u)):(fun t:I=>L (t,u))=fun _=>γ u:=by
    refine hG.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const ?_ 0 (hL0 u)
    funext t
    change G (L (t,u))=G (γ u)
    rw [hL,hU,hB0,hComp]
  exact ⟨congrFun (hFix 0 (fun t=>(hEnds t).1)) t,congrFun (hFix 1 (fun t=>(hEnds t).2)) t⟩

include hp hG hF hComp in
/-- A genuine retained-gap bridge homotopy into one physical larger
island region gives one upstairs connected component, not just an
identity of downstairs labels. -/
theorem actual_factor_bridge_same_component (γ:C(I,S))(B:C(I×I,E))
    (hB0:∀u,B (0,u)=F (γ u))
    (hEnds:∀t,B (t,0)=B (0,0)∧B (t,1)=B (0,1))
    {U:Set E}(hInto:∀t,B (1,t)∈U):γ 1∈connectedComponentIn (F ⁻¹' U) (γ 0):=by
  obtain ⟨L,hL,_,hFix⟩:=actual_factor_relative_homotopy hp hG hF hComp γ B hB0 hEnds
  let α:I→S:=fun t=>L (1,t)
  have hC:Continuous α:=L.continuous.comp (continuous_const.prodMk continuous_id)
  have hSub:range α⊆F ⁻¹' U:=by
    rintro _ ⟨t,rfl⟩
    change F (L (1,t))∈U
    rw [hL];exact hInto t
  have h0:γ 0∈range α:=⟨0,(hFix 1).1⟩
  have h1:γ 1∈range α:=⟨1,(hFix 1).2⟩
  exact (isPreconnected_range hC).subset_connectedComponentIn h0 hSub h1
end GeneralMultibrot.ActualPrimitiveGaloisBridgeHomotopy
end

section
/- Exact source draft ActualPrimitiveUniformTargetLiftMetric.lean SHA archived. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveAlignedClassMetric
namespace GeneralMultibrot.ActualPrimitiveUniformTargetLiftMetric
set_option maxHeartbeats 3000000
variable {ι:Type}{Y X:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(b:Arc P h)(R:Rec b)
variable (G:ℂ→ℂ)(hG:DifferentiableOn ℂ G (S (h b.e)))(hGn:∀z∈S (h b.e),deriv G z≠0)
variable (r₀ r₁ δ₀ δ₁:ℝ)(h₀:r₀<δ₀*h b.e)(h₁:r₁<δ₁*h b.f)
    (hδ:δ₀+δ₁<1)(hCost:2*(δ₀+δ₁)*(b.wid+1)≤1)
variable (Admissible:(J→X)→Prop)
variable (hLift:∀g':J→X,Admissible g'→∃w:C(J,ℂ),(∀t,w t∈S (h b.e))∧
        (∀t,G (w t)=(g' t:ℂ))∧(∀ε>0,∃s>0,∀t:J,(t:ℝ)<s→(w t).im<r₀+ε)∧
        ∀ε>0,∃s>0,∀t:J,1-s<(t:ℝ)→(b.T (w t)).im<r₁+ε)
include H R hG hGn h₀ h₁ hδ hCost hLift in
/-- Every smooth actual normalized gap in this one source class has
length at least 1 in one physical plane metric with the exact selected
area bound. Arbitrarily small end-height excess suffices; no false
endpoint continuity of the conformal coordinate is presumed. -/
theorem actual_selected_metric_for_all_admissible_lifts:
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (b.wid+1)∧
      ∀(g':J→X)(hHom:Admissible g')(f v:ℝ→ℂ),(∀t:J,f t=(g' t:ℂ))→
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

end GeneralMultibrot.ActualPrimitiveUniformTargetLiftMetric

open GeneralMultibrot GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPrimitiveTrimmedMarking GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift GeneralMultibrot.ActualPrimitiveTrimMarkedConverse
open GeneralMultibrot.ActualPrimitiveUniformTargetLiftMetric GeneralMultibrot.ActualPrimitiveProperLiftClasses
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
open GeneralMultibrot.ActualPrimitiveProjectedGapExclusion GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.ActualPrimitiveRadialJoint GeneralMultibrot.ActualPrimitiveProjectedNontrivial
namespace GeneralMultibrot.ActualPrimitiveUniformPhysicalTargetMetric
set_option maxHeartbeats 4000000
local notation "I"=>unitInterval
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (C:PhysicalHoles U K)(Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (r:Option (Fin p)→ℝ)(hr:∀e,0≤r e∧r e<L.k e/2)
    (hY:IsOpen (physicalDomain U K))(hC:∀B:Set ℂ,IsCompact B→B⊆physicalDomain U K→∀i,Bᶜ∈physicalF U K i)
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L r}
    (hE:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (r e) (L.k e/2)) x)
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L r (fun e=>radialPull (r e) (L.k e/2)) x)
variable (b:Arc P h)
local notation "V"=>trimmed H L r
local notation "Y₀"=>physicalDomain U K

def AdmissibleTarget (β:J→V):Prop:=IsProperMap β∧∃B:MarkedPath (Y:=Y₀) b,B.path=pulledPath H L r (E:=E) β

include C Ex hr hY hC hE hEi in
/-- Reverse the actual marking deformation for an arbitrary admissible
raw target path; both target strip heights approach their true cut
heights from above with arbitrarily small excess. This is independent
of which source inverse component or proper Seg class produced it. -/
theorem actual_marked_trimmed_target_lift (β:J→V)(hβ:AdmissibleTarget H L r (E:=E) b β):
    ∃w:C(J,ℂ),(∀t,w t∈S (h b.e))∧(∀t,P b.e (w t)=(β t:ℂ))∧
      (∀ε>0,∃s>0,∀t:J,(t:ℝ)<s→(w t).im<r b.e+ε)∧
      ∀ε>0,∃s>0,∀t:J,1-s<(t:ℝ)→(b.T (w t)).im<r b.f+ε:=by
  obtain ⟨hβp,B,hB⟩:=hβ
  obtain ⟨D,hD,hDP,hD1⟩:=actual_reverse_motion_lift H L r hr hY hC hEi β hβp.continuous b.e B.lift B.maps
    (fun t=>by rw [←hB];exact B.projects t)
  let z:C(J,ℂ):=⟨fun t=>D (0,t),D.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hzM(t:J):z t∈S (h b.e):=hD (0,t)
  have hzP(t:J):P b.e (z t)=(β t:ℂ):=(hDP (0,t)).trans ((actual_partial_pull_motion H L hY hC r hr).2.1 _)
  have hβconst:IsProperMap (β∘Prod.snd:I×J→V):=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hβp.continuous.comp continuous_snd,fun D hD=>?_⟩
    have he:(β∘Prod.snd:I×J→V) ⁻¹' D=(univ:Set I)×ˢ(β ⁻¹' D):=by ext z;simp
    rw [he]
    exact isCompact_univ.prod (hβp.isCompact_preimage hD)
  let W:C(I×J,ℂ):=⟨z∘Prod.snd,z.continuous.comp continuous_snd⟩
  obtain ⟨hLow,hHigh⟩:=actual_marked_family_cutoffs H L C Ex r hr hY hC hE hEi b B (β∘Prod.snd) hβconst
    (fun t=>congrFun hB t) W (fun s=>hzM s.2) (fun s=>hzP s.2) D
    (fun s=>hD s) (fun s t=>hDP (s,t)) (fun t=>rfl) hD1
  exact ⟨z,hzM,hzP,fun ε hε=>let ⟨s,hs,hS⟩:=hLow ε hε;⟨s,hs,fun t ht=>hS 0 t ht⟩,
    fun ε hε=>let ⟨s,hs,hS⟩:=hHigh ε hε;⟨s,hs,fun t ht=>hS 0 t ht⟩⟩

include C Ex hr hY hC hE hEi in
/-- One physical TARGET-plane metric per canonical selected support,
with the actual area bound and unit length for every admissible raw
projected target path, across ALL lifts/source classes. -/
theorem actual_uniform_target_class_metric (R:Rec b)(η:ℝ)
    (h0:r b.e<η*h b.e)(h1:r b.f<η*h b.f)(hη:η+η<1)(hCost:2*(η+η)*(b.wid+1)≤1):
    ∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧(∫⁻z,ρ z^2)≤ENNReal.ofReal (b.wid+1)∧
      ∀β:J→V,AdmissibleTarget H L r (E:=E) b β→∀f v:ℝ→ℂ,(∀t:J,f t=(β t:ℂ))→
        (∀u∈Ioo (0:ℝ) 1,HasDerivAt f (v u) u)→1≤∫⁻u in Ioo (0:ℝ) 1,ρ (f u)*‖v u‖ₑ:=
  actual_selected_metric_for_all_admissible_lifts H b R (P b.e) (H.af b.e).diff (H.af b.e).deriv_ne
    (r b.e) (r b.f) η η h0 h1 hη hCost (AdmissibleTarget H L r (E:=E) b)
    (actual_marked_trimmed_target_lift H L C Ex r hr hY hC hE hEi b)

variable {d n:ℕ}{c:ℂ}(hd:2≤d)
variable {D A:Type}{Ns:Option D→Filter ℂ}{Ps:Option D→ℂ→ℂ}{hs:Option D→ℝ}
variable (Hs:Sys (physicalSource (d:=d) (c:=c) (n:=n) (trimmed H L r)) Ns Ps hs)(Ls:LowSystem Hs)
    (b₀:A→Arc P h)(hneq:∀α β,α≠β→¬(b₀ α).Eqv (b₀ β))
include C Ex in
/-- A selected literal proper source quotient class yields exactly
an admissible raw projected target path. Thus the target metric is
not reselected per downstairs Seg or upstairs lift. -/
theorem actual_selected_source_target_admissible (s:GenuineSegment Hs Ls)(α:A)
    (hSel:proj Hs Ls H L (q H L r (E:=E) (d:=d) (c:=c) (n:=n) hd)
       (q_proper H L r (E:=E) (d:=d) (c:=c) (n:=n) hd) b₀ hneq hY (mk Hs Ls s)=some α):
    AdmissibleTarget H L r (E:=E) (b₀ α) (physicalProjection (d:=d) (c:=c) (n:=n) V∘s.path):=by
  let Q:=physicalProjection (d:=d) (c:=c) (n:=n) V
  have hQ:IsProperMap Q:=actual_polynomial_projection_proper hd V
  obtain ⟨B,hB⟩:=(rawProj_some_iff Hs Ls H L
    (q H L r (E:=E) (d:=d) (c:=c) (n:=n) hd) b₀ hneq hY s α).1 hSel
  have hPath:pulledPath H L r (E:=E) (Q∘s.path)=
      q H L r (E:=E) (d:=d) (c:=c) (n:=n) hd∘s.path:=by funext t;exact Subtype.ext rfl
  obtain ⟨B',hB'⟩:=actual_marked_path_in_class H L C Ex hY (b₀ α) B
    (pulledPath H L r (E:=E) (Q∘s.path)) (by rw [hPath];exact phom_symm hB)
  exact ⟨hQ.comp s.proper,B',hB'⟩
end GeneralMultibrot.ActualPrimitiveUniformPhysicalTargetMetric
end
