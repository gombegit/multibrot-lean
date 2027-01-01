/- Actual completed physical endpoint labels and exact fine projected class count. -/
module
public import GeneralMultibrot.ActualPrimitivePhysicalBaseFeatures
public import GeneralMultibrot.ActualPrimitiveSourceContours
public import GeneralMultibrot.ActualPrimitiveFineInputs
public import GeneralMultibrot.ActualPrimitiveSegDomainTransport
public import GeneralMultibrot.ActualPrimitiveWalkRecordAssembly
@[expose] public section
section
/- Exact source draft ActualPrimitiveCompletedGapEnds.lean SHA archived. -/
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualPrimitiveTrimmedGapTails GeneralMultibrot.ActualPrimitiveOmittedGapTest
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitiveSourceContours GeneralMultibrot.PrimitiveCanonicalProperClass
namespace GeneralMultibrot.ActualPrimitiveCompletedGapEnds
set_option maxHeartbeats 2200000
local notation "I"=>unitInterval

/-- A completed actual initial gap touching a closed hole does not
start in its interior, because every actual intermediate point
misses the hole. -/
theorem actual_completed_start_frontier {B:Set ℂ}(hB:IsOpen B)(γ:C(I,ℂ))
    (h0:γ 0∈closure B)(hInt:∀t:J,γ (toClosed t)∉B):γ 0∈frontier B:=by
  rw [frontier,hB.interior_eq]
  refine ⟨h0,?_⟩
  intro hb
  obtain ⟨r,hr,hR⟩:=actual_gap_start_near hB hb
  obtain ⟨t,ht,_⟩:=choose_low_time hr hr
  exact hInt t (hR t ht)

/-- Same at the final physical end. -/
theorem actual_completed_finish_frontier {B:Set ℂ}(hB:IsOpen B)(γ:C(I,ℂ))
    (h1:γ 1∈closure B)(hInt:∀t:J,γ (toClosed t)∉B):γ 1∈frontier B:=by
  rw [frontier,hB.interior_eq]
  refine ⟨h1,?_⟩
  intro hb
  obtain ⟨r,hr,hR⟩:=actual_gap_finish_near hB hb
  obtain ⟨t,ht,_⟩:=choose_high_time hr hr
  exact hInt t (hR t ht)

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M:Marked d p c}(hd:2≤d)
variable {U:Set ℂ}{q:ℕ}(e:Fin q≃M.level (τ*p))
local notation "n"=>τ*p
local notation "F₀"=>(criticalIter d c)^[n]
variable {P:Option (Fin p)→ℂ→ℂ}(r:Option (Fin p)→ℝ)
variable (hFr:∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (some (phase i)):ℂ)*Complex.I)) '' Icc 0 1)

include hd hFr in
/-- Both literal completed physical endpoints give their correct
target AtEnd witnesses. The terminal outer case is exactly the
outer physical complement, not an inserted phase. -/
theorem actual_raw_gap_end_witness {g:ℝ→ℂ}{s t:ℝ}{j:Fin q}{k:Option (Fin q)}
    (G:RawGap (U:=F₀ ⁻¹' U) (K:=fun i:Fin q=>closure (e i).val) g s t (some j) k):
    AtEnd (U:=U) (P:=P) r (F₀ (G.γ 0)) (some (phase (ov (e j))))∧
      AtEnd (U:=U) (P:=P) r (F₀ (G.γ 1)) (k.map (fun i=>phase (ov (e i)))):=by
  have hOpen(i:Fin q):IsOpen (e i).val:=by
    obtain ⟨l,x,hx,hY⟩:=(e i).property
    rw [hY];exact (M.pre_open hd n l).connectedComponentIn
  have hInt(i:Fin q)(u:J):G.γ (toClosed u)∉(e i).val:=by
    have hU:=G.inner (toClosed u) (fun he=>u.property.1.ne' (congrArg Subtype.val he))
      (fun he=>u.property.2.ne (congrArg Subtype.val he))
    exact fun hz=>hU.2 (mem_iUnion.2 ⟨i,subset_closure hz⟩)
  have h0: G.γ 0∈frontier (e j).val:=actual_completed_start_frontier (hOpen j) G.γ G.start (hInt j)
  have hT0:=actual_level_frontier_image (τ:=τ) hd (e j) _ h0
  rw [hFr] at hT0
  obtain ⟨u,hu,hU⟩:=hT0
  refine ⟨⟨(u:ℂ)+(r (some (phase (ov (e j)))):ℂ)*Complex.I,by simp,hU⟩,?_⟩
  cases k with
  |none=>
    exact G.finish
  |some k=>
    have h1:G.γ 1∈frontier (e k).val:=actual_completed_finish_frontier (hOpen k) G.γ G.finish (hInt k)
    have hT1:=actual_level_frontier_image (τ:=τ) hd (e k) _ h1
    rw [hFr] at hT1
    obtain ⟨v,hv,hV⟩:=hT1
    exact ⟨(v:ℂ)+(r (some (phase (ov (e k)))):ℂ)*Complex.I,by simp,hV⟩
end GeneralMultibrot.ActualPrimitiveCompletedGapEnds
end

section
/- Exact source draft ActualPrimitiveLiteralProjection.lean SHA archived. -/
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.PolynomialCovering GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProperLiftClasses
open GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedGapExclusion
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveFineProjectionMarks GeneralMultibrot.ActualPrimitiveSegDomainTransport
open GeneralMultibrot.PrimitiveActualMarkedTower GeneralMultibrot.PrimitiveActualMarkedCover
open GeneralMultibrot.PrimitiveActualBaseMonodromy GeneralMultibrot.PrimitivePhysicalCyclicScale
open GeneralMultibrot.ActualPrimitiveWalkBaseData GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitiveLiteralProjection
set_option maxHeartbeats 3600000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{M M':Marked d p c}(hd:2≤d)
variable {U:Set ℂ}{K:Fin p→Set ℂ}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
local notation "N₀"=>τ*p
local notation "F₀"=>(criticalIter d c)^[N₀]
local notation "Y₀"=>physicalDomain U K
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable (r:Option (Fin p)→ℝ)(hr:∀e,0≤r e∧r e<L.k e/2)
    (hrPos:∀i:Fin p,0<r (some i))
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L r}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L r (fun e=>radialPull (r e) (L.k e/2)) x)
variable (hV:trimmed H L r=U\⋃i:ZMod p,closure (M.B i))
    (hFr:∀i:ZMod p,frontier (M.B i)=(fun x:ℝ=>P (some (phase i)) ((x:ℂ)+(r (some (phase i)):ℂ)*I)) '' Icc 0 1)
variable {q₀:ℕ}(e:Fin q₀≃M.level (τ*p))
variable {Ps:Option (Fin q₀)→ℂ→ℂ}{hs:Option (Fin q₀)→ℝ}
local notation "X₀"=>physicalDomain (F₀ ⁻¹' U) (fun i:Fin q₀=>closure (Subtype.val (e i)))
local notation "X₁"=>physicalSource (d:=d) (c:=c) (n:=(τ*p)) (trimmed H L r)
variable (Hs:Sys (physicalDomain (((criticalIter d c)^[τ*p]) ⁻¹' U) (fun i:Fin q₀=>closure (e i).val))
    (physicalF (((criticalIter d c)^[τ*p]) ⁻¹' U) (fun i:Fin q₀=>closure (e i).val)) Ps hs)
variable (Ls:LowSystem Hs)
variable (he:physicalDomain (((criticalIter d c)^[τ*p]) ⁻¹' U) (fun i:Fin q₀=>closure (e i).val)=
    physicalSource (d:=d) (c:=c) (n:=(τ*p)) (trimmed H L r))
variable {w Wout Cerr:ℝ}(A:Arcs p 1 w Wout Cerr)(b:A.Arc→Arc P h)
variable (hneq:∀α β,α≠β→¬(b α).Eqv (b β))(hY:IsOpen (physicalDomain U K))
variable (hb0:∀α,(b α).e=some (phase (A.asrc α)))(hb1:∀α,(b α).f=some (phase (A.atgt α)))
variable (hSub:∀i:ZMod p,closure (M.B i)⊆M'.B i)
    (hNon:∀i,(M.K i).Nontrivial)
    (hVreg:trimmed H L r⊆(criticalValueSet d c (τ*p))ᶜ)
    (hCompact:∀C:Set (physicalDomain U K),IsCompact C→∀j,(Subtype.val '' C)ᶜ∈physicalF U K j)
    (hLowOld:∀i:ZMod p,P (some (phase i)) '' S (L.k (some (phase i)))⊆M'.B i)
    (hE:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (r e) (L.k e/2)) x)

/-- The actual map of the literal source quotient is the proper polynomial
projection followed by the actual radial trim inverse. -/
def literalMap : X₀→Y₀:=
  q H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd ∘ Homeomorph.setCongr he

theorem literalMap_proper : IsProperMap (literalMap hd H L r (E:=E) e he):=
  (q_proper H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd).comp (Homeomorph.setCongr he).isProperMap

def literalProj : Seg Hs Ls→Option A.Arc:=
  proj Hs Ls H L (literalMap hd H L r (E:=E) e he) (literalMap_proper hd H L r (E:=E) e he) b hneq hY

theorem literal_proj_cast (s:Seg Hs Ls):literalProj hd H L r (E:=E) e Hs Ls he A b hneq hY s=
    proj (sysCast he Hs) (lowCast he Hs Ls) H L (q H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd)
      (q_proper H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd) b hneq hY (segCast he Hs Ls s):=
  cast_proj he Hs Ls H L b hneq hY (literalMap hd H L r (E:=E) e he)
    (q H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd) (literalMap_proper hd H L r (E:=E) e he)
    (q_proper H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd) (fun _=>rfl) s

include hr hrPos hEi hV hFr Ex hb0 hb1 in
/-- Exact actual current inverse component labels for every selected Seg. -/
theorem actual_literal_projection_marks (s:Seg Hs Ls)(α:A.Arc)
    (hSel:literalProj hd H L r (E:=E) e Hs Ls he A b hneq hY s=some α):
    A.asrc α=ov (sourceOf Hs Ls e s)∧∃J,targetOf Hs Ls e s=some J∧ov J=A.atgt α:=by
  have hSel':proj (sysCast he Hs) (lowCast he Hs Ls) H L (q H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd)
      (q_proper H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd) b hneq hY (segCast he Hs Ls s)=some α:=
    (literal_proj_cast hd H L r (E:=E) e Hs Ls he A b hneq hY s).symm.trans hSel
  have hMarks:=actual_fine_quotient_marks hd H L Ex r hr hrPos hEi hV hFr e (sysCast he Hs) (lowCast he Hs Ls) b hneq hY _ α hSel'
  change (b α).e=some (label e (src (sysCast he Hs) (lowCast he Hs Ls) (segCast he Hs Ls s)))∧
    (b α).f=(tgt (sysCast he Hs) (lowCast he Hs Ls) (segCast he Hs Ls s)).map (label e) at hMarks
  rw [cast_src he Hs Ls s,cast_tgt he Hs Ls s] at hMarks
  refine ⟨?_,?_⟩
  · exact (ZMod.finEquiv p).symm.injective (Option.some.inj ((hb0 α).symm.trans hMarks.1))
  · cases ht:tgt Hs Ls s with
    | none=>rw [ht,Option.map_none,hb1 α] at hMarks;cases hMarks.2
    | some j=>
      refine ⟨e j,?_,?_⟩
      · simp [targetOf,ht]
      · rw [ht,hb1 α] at hMarks
        exact (ZMod.finEquiv p).symm.injective (Option.some.inj hMarks.2).symm

include hr hrPos hEi hV hFr Ex hSub hNon hVreg hCompact hLowOld hE in
/-- Exact lift count from the literal full regular preimage, with no
independent assumption of multiplicity or orbit incidence. -/
theorem actual_literal_projection_card (W:M.level (τ*p))(α:A.Arc):
    {s:Seg Hs Ls|sourceOf Hs Ls e s=W∧literalProj hd H L r (E:=E) e Hs Ls he A b hneq hY s=some α}.encard≤
      (M.actualTower hd).deg d (τ*p) W:=by
  let j:=e.symm W
  have hj:e j=W:=e.apply_symm_apply W
  have hSet:{s:Seg Hs Ls|sourceOf Hs Ls e s=W∧literalProj hd H L r (E:=E) e Hs Ls he A b hneq hY s=some α}=
      {s:Seg Hs Ls|src Hs Ls s=j∧proj Hs Ls H L (literalMap hd H L r (E:=E) e he)
        (literalMap_proper hd H L r (E:=E) e he) b hneq hY s=some α}:=by
    ext s
    change (e (src Hs Ls s)=W∧_)↔(src Hs Ls s=j∧_)
    rw [←hj,e.injective.eq_iff]
    rfl
  rw [hSet,cast_selected_encard he Hs Ls H L b hneq hY (literalMap hd H L r (E:=E) e he)
      (q H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd) (literalMap_proper hd H L r (E:=E) e he)
      (q_proper H L r (E:=E) (d:=d) (c:=c) (n:=(τ*p)) hd) (fun _=>rfl) j α,←hj]
  exact actual_fine_quotient_lift_card hd H L Ex r hr hrPos hEi hV hFr e (sysCast he Hs) (lowCast he Hs Ls) b hneq hY
    hSub hNon hVreg hCompact hLowOld hE j α
end GeneralMultibrot.ActualPrimitiveLiteralProjection
end

section
/- Exact source draft ActualPrimitiveSmoothGapAdapter SHA archived. -/
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitivePhysicalGapPaths
namespace GeneralMultibrot.ActualPrimitiveSmoothGapAdapter
set_option maxHeartbeats 1400000
variable {U:Set ℂ}{q:ℕ}{K:Fin q→Set ℂ}{g:ℝ→ℂ}{s t:ℝ}{i j:Option (Fin q)}
    (G:RawGap (U:=U) (K:=K) g s t i j)
    (hs:0<s)(hst:s<t)(ht:t<1)
    (hSmooth:DifferentiableOn ℝ g (Ioo (0:ℝ) 1))
    (hDeriv:ContinuousOn (deriv g) (Ioo (0:ℝ) 1))

def normalizedGap (_G:RawGap (U:=U) (K:=K) g s t i j) : ℝ→ℂ:=fun u=>g (s+u*(t-s))

theorem normalized_gap_eq (u:J):normalizedGap G u=G.γ (toClosed u):=(G.eq (toClosed u)).symm

include hs hst ht hSmooth hDeriv in
theorem actual_normalized_gap_smooth:
    (∀u∈Ioo (0:ℝ) 1,HasDerivAt (normalizedGap G) (deriv (normalizedGap G) u) u)∧
      ContinuousOn (deriv (normalizedGap G)) (Ioo (0:ℝ) 1):=by
  let v:ℝ→ℝ:=fun u=>s+u*(t-s)
  have hv(u:ℝ)(hu:u∈Ioo (0:ℝ) 1):v u∈Ioo (0:ℝ) 1:=by
    constructor
    · change 0<s+u*(t-s)
      exact add_pos hs (mul_pos hu.1 (sub_pos.2 hst))
    · have hSub:0<(1-u)*(t-s):=mul_pos (sub_pos.2 hu.2) (sub_pos.2 hst)
      change s+u*(t-s)<1
      nlinarith
  have hVD(u:ℝ):HasDerivAt v (t-s) u:=by
    convert (hasDerivAt_const u s).add ((hasDerivAt_id' u).mul_const (t-s)) using 1<;>first|rfl|simp [Pi.add_apply]
  have hD(u:ℝ)(hu:u∈Ioo (0:ℝ) 1):HasDerivAt (normalizedGap G) ((t-s) • deriv g (v u)) u:=by
    have hg:HasDerivAt g (deriv g (v u)) (v u):=
      (hSmooth.differentiableAt (isOpen_Ioo.mem_nhds (hv u hu))).hasDerivAt
    exact hg.scomp u (hVD u)
  refine ⟨fun u hu=>(hD u hu).differentiableAt.hasDerivAt,?_⟩
  have hvC:ContinuousOn v (Ioo (0:ℝ) 1):=by unfold v;fun_prop
  have hC₀:ContinuousOn (fun _:ℝ=>(t-s:ℝ)) (Ioo (0:ℝ) 1):=continuousOn_const
  have hC:ContinuousOn (fun u:ℝ=>(t-s) • deriv g (v u)) (Ioo (0:ℝ) 1):=
    hC₀.smul (hDeriv.comp hvC hv)
  exact hC.congr fun u hu=>(hD u hu).deriv
end GeneralMultibrot.ActualPrimitiveSmoothGapAdapter

namespace GeneralMultibrot.ActualPrimitiveEndCompactness
open GeneralMultibrot.CanonicalIdeal
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
/-- The complement of a genuine compact subset of the physical
surface is an actual neighborhood of each of its ends. -/
theorem actual_compact_avoids_ends {C:Set ℂ}(hC:IsCompact C)(hSub:C⊆physicalDomain U K):
    ∀i,Cᶜ∈physicalF U K i:=by
  rintro (_|i)
  · exact ⟨C,fun _ hz=>(hSub hz).1,hC,subset_rfl⟩
  · exact hC.isClosed.isOpen_compl.mem_nhdsSet.2 (fun z hz h=> (hSub h).2 (mem_iUnion.2 ⟨i,hz⟩))
end GeneralMultibrot.ActualPrimitiveEndCompactness
end
