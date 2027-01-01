/- Genuine physical upper end atlas and relative continuous actual vertical lift sections. -/
module
public import GeneralMultibrot.ActualPrimitiveRawUpperChain
public import GeneralMultibrot.ActualPrimitiveThinCoverEndsChain
public import GeneralMultibrot.ActualPrimitivePreparedPrefixLift
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.SeparatedMap
@[expose] public section
section
/- Verbatim originally uncompiled ActualPrimitiveTargetEndAtlas SHA256 af30d39a5c8e474e4725b66b24be5c032b2b921852770dbc2bf9a5f1f4c208a1. -/
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePreparedSource GeneralMultibrot.ActualPrimitivePreparedFineFill
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.ActualPrimitivePreparedIslandClamp GeneralMultibrot.ActualPrimitiveThinFactorSurface
open GeneralMultibrot.ActualPrimitiveProperEndExhaustion GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualPrimitiveTargetEndAtlas
set_option maxHeartbeats 3200000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {w Wout Cerr:ℝ}{A:Arcs p 1 w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)

def R (e:Option (Fin p)):ℝ:=(Q.r e+Q.L.k e)/2
theorem radius_bounds (e:Option (Fin p)):0<R Q e∧Q.r e<R Q e∧R Q e<Q.L.k e:=by
  have hSmall:Q.r e<Q.L.k e:=(Q.hr e).2.trans (half_lt_self (Q.L.pos e))
  dsimp [R]
  refine ⟨by linarith [(Q.hr e).1,Q.L.pos e],by linarith,by linarith⟩

def endSet (e:Option (Fin p)):Set (trimmed H Q.L Q.r):=Subtype.val ⁻¹' (P e '' S (R Q e))
def middle : Set (trimmed H Q.L Q.r):=(⋃e,endSet Q e)ᶜ

theorem end_open (e:Option (Fin p)):IsOpen (endSet Q e):=
  (image_open (H.af e) (isOpen_S _) (S_mono (((radius_bounds Q e).2.2.le.trans (Q.L.half e)).trans (half_le_self (H.pos e).le)))).preimage continuous_subtype_val

theorem end_disjoint:Pairwise (Disjoint on endSet Q):=by
  intro e f hne
  apply disjoint_left.2
  intro z hz hw
  let x:physicalDomain U K:=⟨z.val,z.property.1⟩
  have hx:x∈O H Q.L e:=(image_mono (S_mono (radius_bounds Q e).2.2.le)) hz
  have hy:x∈O H Q.L f:=(image_mono (S_mono (radius_bounds Q f).2.2.le)) hw
  exact disjoint_left.1 (Odisj H Q.L hne) hx hy

/-- True compact complement of all marked larger low collars. The
new cut is positive at every end, and strictly above every fine
deleted contour; hence this is exactly the old physical compact
cutoff, not a potentially nonclosed subset of it. -/
theorem middle_compact (Ex:EndExhaustion (U:=U) (K:=K) P h):IsCompact (middle Q):=by
  let V:=trimmed H Q.L Q.r
  have hEq:Subtype.val '' middle Q=physicalDomain U K\⋃e,P e '' S (R Q e):=by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨v.property.1,?_⟩
      intro hz
      obtain ⟨e,he⟩:=mem_iUnion.1 hz
      exact hv (mem_iUnion.2 ⟨e,he⟩)
    · intro hz
      have hV:z∈V:=by
        refine ⟨hz.1,?_⟩
        intro e x hx he
        by_contra! hNot
        exact hz.2 (mem_iUnion.2 ⟨e,x,⟨hx.1,hNot.trans_lt (radius_bounds Q e).2.1⟩,he⟩)
      refine ⟨⟨z,hV⟩,?_,rfl⟩
      intro h
      obtain ⟨e,he⟩:=mem_iUnion.1 h
      exact hz.2 (mem_iUnion.2 ⟨e,he⟩)
  rw [Subtype.isCompact_iff,hEq]
  exact actual_compact_individual C H Ex (R Q) (fun e=>(radius_bounds Q e).1) (fun e=>
    (((radius_bounds Q e).2.2.le.trans (Q.L.half e))).trans (half_le_self (H.pos e).le))

theorem end_cover:(middle Q)ᶜ⊆⋃e,endSet Q e:=by rw [middle,compl_compl]

/-- Any proper physical trimmed-target path has genuine initial
and final labels in this actual complete collar atlas. -/
theorem actual_trimmed_target_ends (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (β:J→trimmed H Q.L Q.r)(hp:IsProperMap β):
    ∃e f:Option (Fin p),(∃s>0,∀t:J,(t:ℝ)<s→β t∈endSet Q e)∧
      (∃s>0,∀t:J,1-s<(t:ℝ)→β t∈endSet Q f):=by
  obtain ⟨e,he⟩:=actual_proper_path_one_low_end (endSet Q) (end_open Q) (end_disjoint Q) (middle_compact Q Ex) (end_cover Q) β hp
  obtain ⟨f,hf⟩:=actual_proper_path_one_high_end (endSet Q) (end_open Q) (end_disjoint Q) (middle_compact Q Ex) (end_cover Q) β hp
  exact ⟨e,f,he,hf⟩

/-- Target inner end e=some phase belongs literally to the chosen
enlarged physical filled phase, never a detached marker. -/
theorem actual_inner_end_in_large (i:ZMod p)(z:trimmed H Q.L Q.r)(hz:z∈endSet Q (some (phase i))):
    (z:ℂ)∈fill (K:=K) (P:=P) (phase i) (ActualPrimitiveRawUpperChain.Rbig Q i):=
  Or.inr hz

/-- Homotopy of proper target arcs preserves the entire actual
eventual low-end labels, uniformly in the homotopy time. -/
theorem actual_target_uniform_low (Ex:EndExhaustion (U:=U) (K:=K) P h)
    {B:unitInterval×J→trimmed H Q.L Q.r}(hp:IsProperMap B)(e:Option (Fin p))
    (hInit:∃r>0,∀t:J,(t:ℝ)<r→B (0,t)∈endSet Q e):
    ∃r>0,∀s:unitInterval,∀t:J,(t:ℝ)<r→B (s,t)∈endSet Q e:=
  proper_uniform_low (endSet Q) (end_open Q) (end_disjoint Q) (middle_compact Q Ex) (end_cover Q) hp e hInit

theorem actual_target_uniform_high (Ex:EndExhaustion (U:=U) (K:=K) P h)
    {B:unitInterval×J→trimmed H Q.L Q.r}(hp:IsProperMap B)(e:Option (Fin p))
    (hInit:∃r>0,∀t:J,1-r<(t:ℝ)→B (0,t)∈endSet Q e):
    ∃r>0,∀s:unitInterval,∀t:J,1-r<(t:ℝ)→B (s,t)∈endSet Q e:=
  proper_uniform_high (endSet Q) (end_open Q) (end_disjoint Q) (middle_compact Q Ex) (end_cover Q) hp e hInit
end GeneralMultibrot.ActualPrimitiveTargetEndAtlas
end

section
/- Verbatim originally uncompiled ActualPrimitiveUpperMarkedEnds SHA256 4b6f4bc2b8d674d1ccd03669bd3e7e4cbe2bdea4b271dad14fe71e2089e7db61. -/
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePreparedSource GeneralMultibrot.ActualPrimitiveThinFactorSurface
open GeneralMultibrot.ActualPrimitiveTargetEndAtlas GeneralMultibrot.ActualPrimitivePreparedIslandClamp GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.ActualPrimitiveRawUpperChain
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveActualRegularCover
open GeneralMultibrot.PrimitiveCanonicalProperClass
namespace GeneralMultibrot.ActualPrimitiveUpperMarkedEnds
set_option maxHeartbeats 3200000
set_option Elab.async false

/-- Every two late/early points of a connected true proper-arc tail
have the same actual connected component within its physical open
island. -/
theorem low_tail_same_component {S:Type*}[TopologicalSpace S]
    {β:J→S}(hβ:Continuous β){V:Set S}{r:ℝ}
    (hR:∀t:J,(t:ℝ)<r→β t∈V){a b:J}(ha:(a:ℝ)<r)(hb:(b:ℝ)<r):
    β b∈connectedComponentIn V (β a):=by
  let T:Set J:={t|(t:ℝ)<r}
  have hTc:IsPreconnected T:=by
    rw [←IsInducing.subtypeVal.isPreconnected_image]
    have he:Subtype.val '' T=Ioo 0 (min 1 r):=by
      ext z
      constructor
      · rintro ⟨t,ht,rfl⟩;exact ⟨t.property.1,lt_min t.property.2 ht⟩
      · intro hz;exact ⟨⟨z,hz.1,hz.2.trans_le (min_le_left _ _)⟩,hz.2.trans_le (min_le_right _ _),rfl⟩
    rw [he];exact isPreconnected_Ioo
  exact (hTc.image _ hβ.continuousOn).subset_connectedComponentIn (mem_image_of_mem _ ha)
    (by rintro _ ⟨t,ht,rfl⟩;exact hR t ht) (mem_image_of_mem _ hb)

theorem high_tail_same_component {S:Type*}[TopologicalSpace S]
    {β:J→S}(hβ:Continuous β){V:Set S}{r:ℝ}
    (hR:∀t:J,1-r<(t:ℝ)→β t∈V){a b:J}(ha:1-r<(a:ℝ))(hb:1-r<(b:ℝ)):
    β b∈connectedComponentIn V (β a):=by
  have h1:∀t:J,(t:ℝ)<r→(β∘revH) t∈V:=fun t ht=>hR (rev t) (by change 1-r<1-(t:ℝ);linarith)
  have he:=low_tail_same_component (hβ.comp revH.continuous) h1
    (a:=rev a) (b:=rev b) (by change 1-(a:ℝ)<r;linarith) (by change 1-(b:ℝ)<r;linarith)
  change β (rev (rev b))∈connectedComponentIn V (β (rev (rev a))) at he
  rwa [rev_rev,rev_rev] at he

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {w Wout Cerr:ℝ}{A:Arcs p 1 w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:Prepared (τ:=τ) (c:=c) hd C H D A b hneq)
local notation "X₀"=>regularTarget (d:=d) c (τ*p) U
variable {S:Type*}[TopologicalSpace S]

def islandRegion (Q':Prepared (τ:=τ) (c:=c) hd C H D A b hneq) (g:S→X₀) (i:ZMod p):Set S:=g ⁻¹' (show Set X₀ from large Q' i (Rbig Q' i))

/-- Islands indexed by their actual phase and actual enlarged
punctured inverse connected component. By the checked nested
collar theorem this is in bijection with fine punctured islands. -/
def Isl (Q':Prepared (τ:=τ) (c:=c) hd C H D A b hneq) (g:S→X₀) := Σ i:ZMod p,{V:Set S|∃x∈islandRegion Q' g i,V=connectedComponentIn (islandRegion Q' g i) x}

def islAt (Q':Prepared (τ:=τ) (c:=c) hd C H D A b hneq)(G:S→X₀)(i:ZMod p)(z:S)(hz:z∈islandRegion Q' G i):Isl Q' G:=
  ⟨i,⟨connectedComponentIn (islandRegion Q' G i) z,⟨z,hz,rfl⟩⟩⟩

#check islAt

theorem islAt_eq (G:S→X₀) {i:ZMod p}{x y:S}(hx:x∈islandRegion Q G i)(hy:y∈islandRegion Q G i):
    islAt Q G i x hx=islAt Q G i y hy↔ y∈connectedComponentIn (islandRegion Q G i) x:=by
  constructor
  · intro hEq
    have he:=congrArg (fun v:Isl Q G=>v.2.val) hEq
    change connectedComponentIn (islandRegion Q G i) x=connectedComponentIn (islandRegion Q G i) y at he
    rw [he]
    exact mem_connectedComponentIn hy
  · intro hm
    let V:{V:Set S//∃z∈islandRegion Q G i,V=connectedComponentIn (islandRegion Q G i) z}:=(islAt Q G i x hx).2
    let W:{V:Set S//∃z∈islandRegion Q G i,V=connectedComponentIn (islandRegion Q G i) z}:=(islAt Q G i y hy).2
    have he:V=W:=Subtype.ext (connectedComponentIn_eq hm)
    exact congrArg (fun v:{V:Set S//∃z∈islandRegion Q G i,V=connectedComponentIn (islandRegion Q G i) z}=>(⟨i,v⟩:Isl Q G)) he

theorem true_target_low_inner (G:S→X₀) (i:ZMod p)(z:upperThin Q G)
    (hz:projectionThin Q G z∈endSet Q (some (phase i))):
    z.val∈islandRegion Q G i:=by
  change (G z.val).val∈fill (K:=K) (P:=P) (phase i) (Rbig Q i)
  rw [←actual_thin_projection_coordinate Q G z]
  exact actual_inner_end_in_large Q i (projectionThin Q G z) hz

/-- First contact-label path in a genuine upper island: all low
physical representatives are equal as actual enlarged components. -/
theorem actual_upper_low_component (G:S→X₀) (i:ZMod p)(β:J→upperThin Q G)(hβ:Continuous β)
    {r:ℝ}(hR:∀t:J,(t:ℝ)<r→projectionThin Q G (β t)∈endSet Q (some (phase i)))
    {t₀ t₁:J}(ha:(t₀:ℝ)<r)(hb:(t₁:ℝ)<r):
    (β t₁).val∈connectedComponentIn (islandRegion Q G i) (β t₀).val:=
  low_tail_same_component (continuous_subtype_val.comp hβ)
    (fun t ht=>true_target_low_inner Q G i (β t) (hR t ht)) ha hb

theorem actual_upper_high_component (G:S→X₀) (i:ZMod p)(β:J→upperThin Q G)(hβ:Continuous β)
    {r:ℝ}(hR:∀t:J,1-r<(t:ℝ)→projectionThin Q G (β t)∈endSet Q (some (phase i)))
    {t₀ t₁:J}(ha:1-r<(t₀:ℝ))(hb:1-r<(t₁:ℝ)):
    (β t₁).val∈connectedComponentIn (islandRegion Q G i) (β t₀).val:=
  high_tail_same_component (continuous_subtype_val.comp hβ)
    (fun t ht=>true_target_low_inner Q G i (β t) (hR t ht)) ha hb

/-- Proper homotopies of actual upper paths preserve the true upper
initial component, not merely the phase label of the target. -/
theorem actual_upper_homotopy_low (G:S→X₀)(hG:IsCoveringMap G)(hGp:IsProperMap G)(Ex:EndExhaustion (U:=U) (K:=K) P h) (B:unitInterval×J→upperThin Q G)(hB:IsProperMap B)
    (i:ZMod p)(hInit:∃r>0,∀t:J,(t:ℝ)<r→projectionThin Q G (B (0,t))∈endSet Q (some (phase i))):
    ∃r>0,∀t:J,(t:ℝ)<r→
      (B (1,t)).val∈connectedComponentIn (islandRegion Q G i) (B (0,t)).val:=by
  obtain ⟨r,hr,hR⟩:=actual_target_uniform_low Q Ex ((actual_thin_projection_cover Q G hG hGp).2.comp hB) (some (phase i)) hInit
  refine ⟨r,hr,fun t ht=>?_⟩
  let α:unitInterval→S:=fun s=>(B (s,t)).val
  have ha:Continuous α:=continuous_subtype_val.comp (hB.continuous.comp (continuous_id.prodMk continuous_const))
  have hSub:range α⊆islandRegion Q G i:=by
    rintro _ ⟨s,rfl⟩
    exact true_target_low_inner Q G i (B (s,t)) (hR s t ht)
  exact (isPreconnected_range ha).subset_connectedComponentIn (mem_range_self 0) hSub (mem_range_self 1)

theorem actual_upper_homotopy_high (G:S→X₀)(hG:IsCoveringMap G)(hGp:IsProperMap G)(Ex:EndExhaustion (U:=U) (K:=K) P h) (B:unitInterval×J→upperThin Q G)(hB:IsProperMap B)
    (i:ZMod p)(hInit:∃r>0,∀t:J,1-r<(t:ℝ)→projectionThin Q G (B (0,t))∈endSet Q (some (phase i))):
    ∃r>0,∀t:J,1-r<(t:ℝ)→
      (B (1,t)).val∈connectedComponentIn (islandRegion Q G i) (B (0,t)).val:=by
  obtain ⟨r,hr,hR⟩:=actual_target_uniform_high Q Ex ((actual_thin_projection_cover Q G hG hGp).2.comp hB) (some (phase i)) hInit
  refine ⟨r,hr,fun t ht=>?_⟩
  let α:unitInterval→S:=fun s=>(B (s,t)).val
  have ha:Continuous α:=continuous_subtype_val.comp (hB.continuous.comp (continuous_id.prodMk continuous_const))
  have hSub:range α⊆islandRegion Q G i:=by
    rintro _ ⟨s,rfl⟩
    exact true_target_low_inner Q G i (B (s,t)) (hR s t ht)
  exact (isPreconnected_range ha).subset_connectedComponentIn (mem_range_self 0) hSub (mem_range_self 1)
end GeneralMultibrot.ActualPrimitiveUpperMarkedEnds
end

section
/- Verbatim originally uncompiled PrimitiveVerticalCoverLiftContinuity SHA256 01723b1c3035bd12aa1fbc796fe04f8e8c43fa246b36d50ba62a5f97917468ca. -/
noncomputable section
open Set Filter Topology Metric Function
open scoped unitInterval
namespace GeneralMultibrot.PrimitiveVerticalCoverLiftContinuity
set_option maxHeartbeats 3600000
set_option Elab.async false
local notation "I₀"=>unitInterval
variable (Ω:Set (ℝ×ℝ))(r:ℝ)

def affine (q:ℝ×ℝ)(u:I₀):ℝ×ℝ:=(q.1,r+(u:ℝ)*(q.2-r))
theorem affine_continuous : Continuous (fun q:(ℝ×ℝ)×I₀=>affine r q.1 q.2):=by unfold affine;fun_prop

def verticalDomain:Set (ℝ×ℝ):={q|∀u:I₀,affine r q u∈Ω}

/-- For fixed sample height, the actual vertical segment is wholly
in the open physical domain precisely on an open parameter region.
The proof is closed projection past the compact interval. -/
theorem vertical_domain_open (hΩ:IsOpen Ω):IsOpen (verticalDomain Ω r):=by
  let B:Set ((ℝ×ℝ)×I₀):={q|affine r q.1 q.2∉Ω}
  have hB:IsClosed B:=hΩ.isClosed_compl.preimage (affine_continuous r)
  have he:(verticalDomain Ω r)ᶜ=Prod.fst '' B:=by
    ext q
    change (¬∀u:I₀,affine r q u∈Ω)↔_
    constructor
    · intro h
      push_neg at h
      obtain ⟨u,hu⟩:=h
      exact ⟨(q,u),hu,rfl⟩
    · rintro ⟨⟨_,u⟩,hu,rfl⟩ h
      exact hu (h u)
  rw [←isClosed_compl_iff,he]
  exact isClosedMap_fst_of_compactSpace _ hB

variable {X S:Type*}[TopologicalSpace X][TopologicalSpace S]{P:S→X}
variable (hP:IsCoveringMap P)(f:C(Ω,X))

def physicalPoint (q:verticalDomain Ω r)(u:I₀):Ω:=⟨affine r q.val u,q.property u⟩
theorem physical_point_continuous:Continuous (fun q:verticalDomain Ω r×I₀=>physicalPoint Ω r q.1 q.2):=
  ((affine_continuous r).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

def physicalPath (q:verticalDomain Ω r):C(I₀,X):=
  ⟨fun u=>f (physicalPoint Ω r q u),f.continuous.comp ((physical_point_continuous Ω r).comp (continuous_const.prodMk continuous_id))⟩

variable {E:Set (verticalDomain Ω r)}(init:E→S)
variable (hInit:∀q:E, P (init q)=physicalPath Ω r f q.val 0)

/-- Literal physical endpoint of the actual lifted vertical path
from the specified genuine fiber element of that leaf. -/
def liftEval(q:E):S:=(hP.liftPath (physicalPath Ω r f q.val) (init q) (hInit q).symm) 1

include hInit in
theorem lift_eval_projection (q:E):P (liftEval Ω r hP f init hInit q)=physicalPath Ω r f q.val 1:=
  congrFun (hP.liftPath_lifts (physicalPath Ω r f q.val) (init q) (hInit q).symm) 1

/-- On ANY relative parameter stratum, a continuous genuine initial
fiber section gives a jointly continuous physical lifted evaluation.
The stratum need not be locally connected. We lift a small actual
convex ball in the open vertical-reachable plane times the compact
time interval, and reflect the chosen initial sheet by local
injectivity near the reference point. -/
theorem actual_vertical_lift_eval_continuous (hΩ:IsOpen Ω)(hCont:Continuous init):
    Continuous (liftEval Ω r hP f init hInit):=by
  apply continuous_iff_continuousAt.2
  intro q₀
  let z₀:ℝ×ℝ:=q₀.val.val
  have hz₀:z₀∈verticalDomain Ω r:=q₀.val.property
  obtain ⟨δ,hδ,hδsub⟩:=Metric.mem_nhds_iff.1 ((vertical_domain_open Ω r hΩ).mem_nhds hz₀)
  let B:=ball z₀ δ
  let b₀:B:=⟨z₀,mem_ball_self hδ⟩
  let J:B→verticalDomain Ω r:=fun z=>⟨z.val,hδsub z.property⟩
  have hJ:Continuous J:=continuous_subtype_val.subtype_mk _
  let ψ:C(B×I₀,X):=⟨fun q=>f (physicalPoint Ω r (J q.1) q.2),
    f.continuous.comp ((physical_point_continuous Ω r).comp ((hJ.comp continuous_fst).prodMk continuous_snd))⟩
  letI:LocallyPathConnectedSpace B:=(convex_ball z₀ δ).locallyPathConnectedSpace
  letI:ContractibleSpace B:=(convex_ball z₀ δ).contractibleSpace ⟨z₀,mem_ball_self hδ⟩
  letI:LocallyPathConnectedSpace I₀:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  letI:ContractibleSpace I₀:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  have hP0:P (init q₀)=ψ (b₀,0):=hInit q₀
  obtain ⟨L,⟨hL0,hL⟩,_⟩:=hP.existsUnique_continuousMap_lifts ψ (b₀,0) (init q₀) hP0
  let W:Set E:={q|q.val.val∈B}
  have hWo:IsOpen W:=(isOpen_ball).preimage (continuous_subtype_val.comp continuous_subtype_val)
  let p₀:W:=⟨q₀,mem_ball_self hδ⟩
  let v:W→B:=fun q=>⟨q.val.val.val,q.property⟩
  have hv:Continuous v:=(continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let l:W→S:=fun q=>L (v q,0)
  let s:W→S:=fun q=>init q.val
  have hl:Continuous l:=L.continuous.comp (hv.prodMk continuous_const)
  have hs:Continuous s:=hCont.comp continuous_subtype_val
  have hl0:l p₀=init q₀:=hL0
  have hs0:s p₀=init q₀:=rfl
  have hEqProj(q:W):P (l q)=P (s q):=by
    rw [hInit q.val]
    exact congrFun hL (v q,0)
  obtain ⟨N,hNo,hN,hinj⟩:=hP.isLocalHomeomorph.isLocallyInjective (init q₀)
  have hEv:∀ᶠ q in 𝓝 p₀,l q=s q:=by
    have hlN:∀ᶠ q in 𝓝 p₀,l q∈N:=hl.continuousAt.tendsto.eventually (hNo.mem_nhds (hl0.symm ▸ hN))
    have hsN:∀ᶠ q in 𝓝 p₀,s q∈N:=hs.continuousAt.tendsto.eventually (hNo.mem_nhds (hs0.symm ▸ hN))
    filter_upwards [hlN,hsN] with q h1 h2
    exact hinj h1 h2 (hEqProj q)
  have hEval(q:W)(he:l q=s q):liftEval Ω r hP f init hInit q.val=L (v q,1):=by
    let γ:C(I₀,X):=physicalPath Ω r f q.val.val
    let Lq:C(I₀,S):=⟨fun t=>L (v q,t),L.continuous.comp (continuous_const.prodMk continuous_id)⟩
    have hProj:(fun t:I₀=>P (Lq t))=(γ:I₀→X):=by funext t;exact congrFun hL (v q,t)
    have hInit0:Lq 0=init q.val:=he
    have heq:=hP.eq_of_comp_eq (Lq.continuous) (hP.liftPath γ (init q.val) (hInit q.val).symm).continuous
      (hProj.trans (hP.liftPath_lifts γ (init q.val) (hInit q.val).symm).symm) 0
      (hInit0.trans (hP.liftPath_zero γ (init q.val) (hInit q.val).symm).symm)
    exact (congrFun heq 1).symm
  have hLcont:Continuous (fun q:W=>L (v q,1)):=L.continuous.comp (hv.prodMk continuous_const)
  have hAt:ContinuousAt (fun q:W=>liftEval Ω r hP f init hInit q.val) p₀:=
    hLcont.continuousAt.congr (hEv.mono fun q h=>(hEval q h).symm)
  have hWithin:ContinuousWithinAt (liftEval Ω r hP f init hInit) W q₀:=
    (continuousWithinAt_iff_continuousAt_domRestrict (liftEval Ω r hP f init hInit) (show q₀∈W from p₀.property)).2 hAt
  exact hWithin.continuousAt (hWo.mem_nhds p₀.property)
end GeneralMultibrot.PrimitiveVerticalCoverLiftContinuity
end

#check GeneralMultibrot.ActualPrimitiveTargetEndAtlas.middle_compact
#check GeneralMultibrot.ActualPrimitiveUpperMarkedEnds.actual_upper_homotopy_low
#check GeneralMultibrot.PrimitiveVerticalCoverLiftContinuity.actual_vertical_lift_eval_continuous
