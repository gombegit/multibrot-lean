/- Genuine actual retained source walk, omitted class test, and inverse-trim selected class recovery. -/
module
public import GeneralMultibrot.ActualPrimitiveGapCompressionChain
public import GeneralMultibrot.ActualPrimitiveUniformEndChain
public import GeneralMultibrot.ActualPrimitiveDiagramSetupChain
public import GeneralMultibrot.ActualPrimitiveTrimmedEndGeometryChain
@[expose] public section
/- Exact original draft and SHA provenance archived: ActualPrimitiveRetainedPhysicalWalk.lean -/
section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.RouteArcCount GeneralMultibrot.RouteOrder
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.ActualPrimitiveFreeCompletedGap
open GeneralMultibrot.ActualPrimitiveTrivialGapCompression GeneralMultibrot.ActualPrimitiveRetainedGapOrder
open GeneralMultibrot.ActualPrimitiveTrimPrefix GeneralMultibrot.ActualPrimitiveSourceSegmentClasses
open GeneralMultibrot.ActualPrimitiveCompleteSourceSegment
open GeneralMultibrot.ActualFiniteIslandWalk GeneralMultibrot.ActualPrimitiveRawContactPartition
namespace GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
set_option maxHeartbeats 5000000
local notation "I"=>unitInterval
variable {q:ℕ}{U:Set ℂ}{K:Fin q→ Set ℂ}
variable (A:Arch ℂ (Option (Fin q)))(hA:∀e,A.isle e=endBoundary U K e)
variable {P:Option (Fin q)→ℂ→ℂ}{h:Option (Fin q)→ℝ}
local notation "X"=>physicalDomain U K
variable (H:Sys (physicalDomain U K) (physicalF U K) P h)(L:LowSystem H)(E:EndExhaustion (U:=U) (K:=K) P h)

/-- An exact completed nontrivial exterior gap of one raw finite
physical contact partition. Both actual ends and the actual raw
height interval are retained. -/
structure RawGap (g:ℝ→ℂ)(s t:ℝ)(e f:Option (Fin q)) where
  γ:C(I,ℂ)
  eq:∀u:I,γ u=g (s+(u:ℝ)*(t-s))
  inner:∀u:I,u≠0→ u≠1→γ u∈physicalDomain U K
  start:γ 0∈endBoundary U K e
  finish:γ 1∈endBoundary U K f
  proper:IsProperMap (gapPath γ inner)
  nontriv:¬PTriv (gapPath γ inner)

/-- A retained physical sequence, in the original strict increasing
height order and with exact source proper-class marks. The final
end is a true primary or outer; no intermediate source is primary. -/
structure PhysicalWalk (Prim:Set (Fin q))(g:ℝ→ℂ)(e:Fin q) where
  n:ℕ
  pos:0<n
  left:Fin n→ℝ
  right:Fin n→ℝ
  src:Fin n→ Fin q
  tgt:Fin n→ Option (Fin q)
  seg:∀i:Fin n,RawGap (U:=U) (K:=K) g (left i) (right i) (some (src i)) (tgt i)
  bounds:∀i,0<left i∧left i<right i∧right i<1
  order:∀i j,i<j→ right i≤left j
  first:src ⟨0,pos⟩=e
  chain:∀(i j:Fin n),(i:ℕ)+1=(j:ℕ)→ tgt i=some (src j)
  trim:∀i:Fin n,(i:ℕ)>0→ src i∉Prim
  terminal:tgt ⟨n-1,by omega⟩=none∨∃j∈Prim,tgt ⟨n-1,by omega⟩=some j

include hA H L E in
/-- The actual finite raw contact partition and its physical
nontrivial gap give a genuine ordered trimmed leaf walk. No class
bound or cardinality premise is used. -/
theorem actual_retained_physical_walk (Prim:Set (Fin q)) (g:ℝ→ℂ)
    {N₀:ℕ}{t:ℕ→ℝ}{l:ℕ→ Option (Fin q)}{e f:Fin q}
    (hN:0<N₀)(ht:StrictMonoOn t (Iic N₀))(htI:∀i≤N₀,t i∈J)
    (hgc:ContinuousOn g (Icc (t 0) (t N₀)))
    (hAt:∀i≤N₀,g (t i)∈A.isle (l i))
    (hAlt:∀i<N₀,FreeGap A g t i∨MapsTo g (Icc (t i) (t (i+1))) (A.isle (l i)))
    (hl:l 0=some e)(hr:l N₀=some f)(he:e∈Prim)(hf:f∈Prim)
    (hNon:e≠f∨∃i<N₀,FreeGap A g t i∧∃γ:C(I,ℂ),
      (∀u:I,γ u=g (t i+(u:ℝ)*(t (i+1)-t i)))∧
      ∃hγ:∀u:I,u≠0→ u≠1→γ u∈X,¬PTriv (gapPath γ hγ)):
    Nonempty (PhysicalWalk (U:=U) (K:=K) Prim g e):=by
  classical
  have hlt(i:Nat)(hi:i<N₀):t i<t (i+1):=ht hi.le (show i+1≤N₀ from hi) (by omega)
  have hSub(i:ℕ)(hi:i<N₀):Icc (t i) (t (i+1))⊆Icc (t 0) (t N₀):=
    Icc_subset_Icc (ht.monotoneOn (Nat.zero_le _) hi.le (Nat.zero_le _)) (ht.monotoneOn (show i+1≤N₀ from hi) (show N₀≤N₀ from le_rfl) hi)
  let Good:ℕ→ Prop:=fun i=>i<N₀∧FreeGap A g t i∧Nonempty (RawGap (U:=U) (K:=K) g (t i) (t (i+1)) (l i) (l (i+1)))
  have hBuild(i:ℕ)(hi:i<N₀)(hF:FreeGap A g t i):
      ∃γ:C(I,ℂ),(∀u:I,γ u=g (t i+(u:ℝ)*(t (i+1)-t i)))∧
      ∃hγ:∀u:I,u≠0→ u≠1→γ u∈X,
      γ 0∈endBoundary U K (l i)∧γ 1∈endBoundary U K (l (i+1))∧
      IsProperMap (gapPath γ hγ)∧
      (∀ε>0,∃r>0,∀u:J,(u:ℝ)<r→(gapPath γ hγ u:ℂ)∈P (l i) '' S ε)∧
      (∀ε>0,∃r>0,∀u:J,1-r<(u:ℝ)→(gapPath γ hγ u:ℂ)∈P (l (i+1)) '' S ε):=by
    obtain ⟨γ,hEq,hγ,hL,hR,_,_,hPr,hStart,hFinish⟩:=actual_free_completed_gap A hA E (hlt i hi) (hgc.mono (hSub i hi)) _ _ (hAt i hi.le) (hAt (i+1) hi) hF
    exact ⟨γ,hEq,hγ,hL,hR,hPr,hStart,hFinish⟩
  have hBad(i:ℕ)(hi:i<N₀)(hn:¬Good i):l i=l (i+1):=by
    rcases hAlt i hi with hF|hS
    · obtain ⟨γ,hEq,hγ,hL,hR,hPr,hS,hT⟩:=hBuild i hi hF
      have hTriv:PTriv (gapPath γ hγ):=by
        by_contra hNT
        exact hn ⟨hi,hF,⟨⟨γ,hEq,hγ,hL,hR,hPr,hNT⟩⟩⟩
      exact (actual_trivial_contraction H L (gapPath γ hγ) _ _ (hS (L.k _) (L.pos _)) (hT (L.k _) (L.pos _)) hTriv).1
    · exact (A.disj _ _ _ (hAt _ hi) (hS ⟨(hlt i hi).le,le_rfl⟩)).symm
  have hExists:∃i<N₀,Good i:=by
    rcases hNon with hEF|hNon
    · by_contra hn
      have hEq(i:ℕ)(hi:i≤N₀):l 0=l i:=by
        induction i with
        |zero=>rfl
        |succ i ih=>exact (ih (by omega)).trans (hBad i (by omega) (fun hg=>hn ⟨i,by omega,hg⟩))
      exact hEF (Option.some.inj (hl.symm.trans ((hEq N₀ le_rfl).trans hr)))
    · obtain ⟨i,hi,hF,γ,hEq,hγ,hNT⟩:=hNon
      obtain ⟨γ',hEq',hγ',hL,hR,hPr,_,_⟩:=hBuild i hi hF
      have he:γ=γ':=ContinuousMap.ext (fun u=>(hEq u).trans (hEq' u).symm)
      subst γ'
      exact ⟨i,hi,hi,hF,⟨⟨γ,hEq,hγ,hL,hR,hPr,hNT⟩⟩⟩
  obtain ⟨m,s,hs,hGood,hSurj,hZero,hFirst,hLast,hChain⟩:=retained_gap_chain l Good hBad
  have hm:0<m:=by
    obtain ⟨i,hi,hGi⟩:=hExists
    obtain ⟨j,hj⟩:=hSurj i hi hGi
    exact Nat.zero_lt_of_lt j.isLt
  let v:ℕ→ Option (Fin q):=fun j=>if h:j<m then l (s ⟨j,h⟩) else l N₀
  have hv0:v 0=some e:=by rw [show v 0=l (s ⟨0,hm⟩) from dif_pos hm,hFirst ⟨0,hm⟩ rfl,hl]
  have hvm:v m=some f:=by simp [v,hr]
  have hv(i:Fin m):v (i:ℕ)=l (s i):=dif_pos i.isLt
  have hvNext(i:Fin m):v ((i:ℕ)+1)=l ((s i:ℕ)+1):=by
    by_cases hi:(i:ℕ)+1<m
    · rw [show v ((i:ℕ)+1)=l (s ⟨(i:ℕ)+1,hi⟩) from dif_pos hi]
      exact (hChain i ⟨(i:ℕ)+1,hi⟩ rfl).symm
    · rw [show v ((i:ℕ)+1)=l N₀ from dif_neg hi]
      exact (hLast i (by omega)).symm
  obtain ⟨k,hk,hkm,hFinish,hInternal,_⟩:=actual_retained_first_stop hm v Prim hv0 he (Or.inr ⟨f,hf,hvm⟩)
  let ix:Fin k→ Fin m:=fun i=>⟨i,i.isLt.trans_le hkm⟩
  have hSrc(i:Fin k):∃j:Fin q,v i=some j:=by
    rcases eq_or_ne (i:ℕ) 0 with heq|hne
    · exact ⟨e,heq.symm ▸ hv0⟩
    · obtain ⟨j,_,hj⟩:=hInternal i (by omega) i.isLt
      exact ⟨j,hj⟩
  let src:Fin k→ Fin q:=fun i=>(hSrc i).choose
  let tgt:Fin k→ Option (Fin q):=fun i=>v ((i:ℕ)+1)
  have hSrcEq(i:Fin k):v (i:ℕ)=some (src i):=(hSrc i).choose_spec
  have hL(i:Fin k):l (s (ix i))=some (src i):=(hv (ix i)).symm.trans (hSrcEq i)
  have hR(i:Fin k):l ((s (ix i):ℕ)+1)=tgt i:=(hvNext (ix i)).symm
  let a:Fin k→ℝ:=fun i=>t (s (ix i))
  let b:Fin k→ℝ:=fun i=>t ((s (ix i):ℕ)+1)
  have hSeg(i:Fin k):RawGap (U:=U) (K:=K) g (a i) (b i) (some (src i)) (tgt i):=by
    have hN:Nonempty (RawGap (U:=U) (K:=K) g (a i) (b i) (l (s (ix i))) (l ((s (ix i):ℕ)+1))):=(hGood (ix i)).2.2
    rw [hL,hR] at hN
    exact hN.some
  refine ⟨⟨k,hk,a,b,src,tgt,hSeg,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i;exact ⟨(htI _ (s (ix i)).isLt.le).1,hlt _ (s (ix i)).isLt,(htI _ (s (ix i)).isLt).2⟩
  · intro i j hij
    have hlt':s (ix i)<s (ix j):=hs hij
    exact ht.monotoneOn (s (ix i)).isLt (s (ix j)).isLt.le hlt'
  · apply Option.some.inj
    exact (hSrcEq ⟨0,hk⟩).symm.trans hv0
  · intro i j hij
    change v ((i:ℕ)+1)=some (src j)
    rw [hij,hSrcEq]
  · intro i hi
    obtain ⟨j,hj,hj'⟩:=hInternal i (by omega) i.isLt
    have he':src i=j:=Option.some.inj ((hSrcEq i).symm.trans hj')
    exact he'.symm ▸ hj
  · have hEq:k-1+1=k:=by omega
    simpa only [tgt,Fin.val_mk,hEq] using hFinish

end GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk

end

/- Exact original draft and SHA provenance archived: ActualPrimitiveLiteralEndTest.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveTrimmedMarking GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.ActualPrimitiveProperLiftClasses GeneralMultibrot.ActualPrimitiveProjectedNontrivial
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
open GeneralMultibrot.ActualPrimitiveProjectedGapExclusion GeneralMultibrot.ActualPrimitiveMarkedGapLength
open GeneralMultibrot.ActualPrimitiveOmittedGapTest GeneralMultibrot.ActualPrimitiveTrimmedGapTails
open GeneralMultibrot.CanonicalPeriodicGapArea GeneralMultibrot.PrimitiveCanonicalProperClass
namespace GeneralMultibrot.ActualPrimitiveLiteralEndTest
set_option maxHeartbeats 4000000
local notation "I"=>unitInterval

/-- The exact same omitted-gap density tests every literal physical
source segment whose genuine quotient projection omits the selected
outgoing canonical orientations. -/
theorem actual_literal_omitted_segment_length {d n:ℕ}{c:ℂ}(hd:2≤d)
    {p:ℕ}{U:Set ℂ}{K:Fin p→ Set ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (H:Sys (physicalDomain U K) (physicalF U K) P h)
    (L Lsmall:LowSystem H)(a:Option (Fin p)→ℝ)(ha:∀i,0≤a i∧a i<L.k i/2)
    (haSmall:∀i,a i<Lsmall.k i)(hZero:a none=0)(hPos:∀i,0<a (some i))
    {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)
    (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (hY:IsOpen (physicalDomain U K))
    (hCompact:∀C:Set ℂ,IsCompact C→ C⊆physicalDomain U K→∀i,Cᶜ∈physicalF U K i)
    (hV:trimmed H L a⊆(criticalValueSet d c n)ᶜ)
    {D A:Type}{Ns:Option D→ Filter ℂ}{Ps:Option D→ℂ→ℂ}{hs:Option D→ℝ}
    (Hs:Sys (physicalSource (d:=d) (c:=c) (n:=n) (trimmed H L a)) Ns Ps hs)(Ls:LowSystem Hs)
    (b:A→ Arc P h)(hneq:∀α β,α≠β→¬(b α).Eqv (b β))(J₀:Finset A)
    {X O:Set ℂ}{P₀ T R:ℂ→ℂ}{h₀:ℝ}{N₀:Filter ℂ}(A₀:AF X N₀ P₀ h₀)
    (hX:IsOpen X)(e f:Option (Fin p))(Td:DifferentiableOn ℂ T (S h₀))(Tm:MapsTo T (S h₀) (S (h e)))
    (hRT:∀z∈S h₀,R (T z)=z)(hT:∀z∈S h₀,P e (T z)=(criticalIter d c)^[n] (P₀ z))
    (l r:J₀→ℝ)(hBE:∀i:J₀,(b i.val).e=e)(hJ:∀i:J₀,Icc (l i) (r i)⊆(b i.val).J)
    {δ ε:ℝ}(hδ:0<δ)(hδL:δ≤L.k e)(hδE:δ≤ε*h e)(hε:0<ε)
    (hFar:∀i:J₀,∀w∈S (h (b i.val).e),w.re∈Icc (l i) (r i)→ h (b i.val).e-δ<w.im→(b i.val).T w∈S (L.k (b i.val).f))
    (hMiddle:∀i j z w,z∈S (h i)→ w∈S (Lsmall.k j)→ P i z=P j w→ z.im<δ∨h i-δ<z.im)
    {ρ:ℂ→ℝ≥0∞}
    (hMetric:TargetLiftMetricControl P₀ R (h e) ε ((·/(h e)) '' Cm (fun i=> -r i) (fun i=> -l i)) ρ)
    (hOo:IsOpen O)(hSeeds:∀z∈O∩X,∃u∈S h₀,P₀ u=z∧T u∈S (min (ε*h e) (L.k e)))
    (s:GenuineSegment Hs Ls)
    (hOmit:∀α∈J₀,proj Hs Ls H L (q H L a (E:=E) (d:=d) (c:=c) (n:=n) hd)
        (q_proper H L a (E:=E) (d:=d) (c:=c) (n:=n) hd) b hneq hY (mk Hs Ls s)≠some α)
    (γ:C(I,ℂ))(hγ0:γ 0∈O)(hγ:∀t:J,γ (toClosed t)∈X)
    (hPath:∀t:J,(s.path t:ℂ)=γ (toClosed t))
    (hEnd0:AtEnd (U:=U) (P:=P) a ((criticalIter d c)^[n] (γ 0)) e)
    (hEnd1:AtEnd (U:=U) (P:=P) a ((criticalIter d c)^[n] (γ 1)) f)
    {g v:ℝ→ℂ}(hg:∀t:J,g t=γ (toClosed t))
    (hD:∀t∈Ioo 0 1,HasDerivAt g (v t) t)(hVc:ContinuousOn v (Ioo 0 1)):
    1≤∫⁻u in Ioo (0:ℝ) 1,ρ (g u)*‖v u‖ₑ:=by
  let β:J→ trimmed H L a:=physicalProjection (d:=d) (c:=c) (n:=n) (trimmed H L a)∘s.path
  have hβ:Continuous β:=(actual_polynomial_projection_proper (d:=d) (c:=c) (n:=n) hd (trimmed H L a)).continuous.comp s.proper.continuous
  have hProj(t:J):((criticalIter d c)^[n]) (γ (toClosed t))=(β t:ℂ):=by
    change ((criticalIter d c)^[n]) (γ (toClosed t))=((criticalIter d c)^[n]) (s.path t:ℂ)
    rw [hPath]
  obtain ⟨hNon,hSel⟩:=actual_projected_gap_exclusion H L a Hs Ls b hneq (E:=E) hd hV hY s J₀ hOmit
  exact actual_completed_omitted_gap_length H L Lsmall a ha haSmall hZero hPos hEi Ex hY hCompact A₀ hX
    (GeneralMultibrot.LittleCycleDynamics.iterate_holo d c n) e f Td Tm hRT hT
    (fun i:J₀=>b i.val) l r hBE hJ hδ hδL hδE hε hFar hMiddle hMetric hOo hSeeds γ hγ0 hγ β hβ hProj hEnd0 hEnd1
    hNon hSel hg hD hVc

end GeneralMultibrot.ActualPrimitiveLiteralEndTest

end

/- Exact original draft and SHA provenance archived: ActualPrimitiveTrimMarkedConverse.lean -/
section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveTrimmedMarking GeneralMultibrot.ActualPrimitiveRadialJoint
open GeneralMultibrot.ActualPrimitiveTrimmedLiftMark GeneralMultibrot.ActualPrimitiveTrimmedClassLowSystem
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.PrimitiveCanonicalProperClass
namespace GeneralMultibrot.ActualPrimitiveTrimMarkedConverse
set_option maxHeartbeats 3600000
local notation "I"=>unitInterval
variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→ Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(L:LowSystem H)(a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)
variable (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→ C⊆Y→∀i,Cᶜ∈N i)
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L a}
    (hE:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (a e) (L.k e/2)) x)
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L a (fun e=>radialPull (a e) (L.k e/2)) x)

include hY hCompact hEi in
/-- The genuine motion at its already inverted end is the original
untrimmed path; the universal lift can be pinned at that end. -/
theorem actual_reverse_motion_lift (β:J→ trimmed H L a)(hβ:Continuous β)(e:ι)(z:C(J,ℂ))
    (hz:∀t,z t∈S (h e))(hProj:∀t,P e (z t)=(pulledPath H L a (E:=E) β t:ℂ)):
    ∃U:C(I×J,ℂ),(∀q,U q∈S (h e))∧
      (∀q,P e (U q)=(partialMotion H L a ha β q:ℂ))∧∀t,U (1,t)=z t:=by
  have hF1(t:J):(partialMotion H L a ha β (1,t):ℂ)=(pulledPath H L a (E:=E) β t:ℂ):=by
    change radialMap H L a (partialPull H L a 1) (β t)=(E.symm (β t):ℂ)
    rw [(actual_partial_pull_motion H L hY hCompact a ha).2.2,hEi]
  have hF:Continuous (partialMotion H L a ha β):=
    ((actual_partial_pull_motion H L hY hCompact a ha).1.comp (continuous_fst.prodMk (hβ.comp continuous_snd))).subtype_mk _
  let F:C(I×J,Y):=⟨partialMotion H L a ha β,hF⟩
  let t₀:J:=⟨1/2,by norm_num,by norm_num⟩
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  letI:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:LocallyPathConnectedSpace I:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨G,⟨hG1,hG⟩,_⟩:=(H.af e).actual_cover hY |>.existsUnique_continuousMap_lifts F (1,t₀) ⟨z t₀,hz t₀⟩
    (Subtype.ext ((hProj t₀).trans (hF1 t₀).symm))
  let U:C(I×J,ℂ):=⟨fun q=>G q,G.continuous.subtype_val⟩
  have hU(q:I×J):U q∈S (h e):=(G q).2
  have hUp(q:I×J):P e (U q)=(partialMotion H L a ha β q:ℂ):=congrArg Subtype.val (congrFun hG q)
  have hUE(t:J):U (1,t)=z t:=by
    refine (H.af e).uniq (isPreconnected_univ:IsPreconnected (univ:Set J))
      (U.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn z.continuous.continuousOn
      (fun t _=>hU (1,t)) (fun t _=>by change P e (U (1,t))=P e (z t);rw [hUp,hF1,hProj]) (mem_univ t₀) (congrArg Subtype.val hG1) t trivial
  exact ⟨U,hU,hUp,hUE⟩

include hE hEi hY hCompact in
/-- At the original small-height end, the partial trim lift is
known exactly by inverting its one radial affine coordinate. -/
theorem actual_reverse_low_coordinate (β:J→ trimmed H L a)(e:ι)(t:J)(u:C(I,ℂ))
    (hu:∀s,u s∈S (h e))(hProj:∀s,P e (u s)=(partialMotion H L a ha β (s,t):ℂ))
    (hEnd:(u 1).im<L.k e/2):
    u 0=radialLift (radialPush (a e) (L.k e/2)) (u 1):=by
  let r:=L.k e/2
  have hr:0<r:=half_pos (L.pos e)
  have hAr:a e<r:=(ha e).2
  have h0:u 1∈S (L.k e):=⟨(hu 1).1,hEnd.trans (half_lt_self (L.pos e))⟩
  have hF1:P e (u 1)=(E.symm (β t):ℂ):=by
    rw [hProj]
    change radialMap H L a (partialPull H L a 1) (β t)=(E.symm (β t):ℂ)
    rw [(actual_partial_pull_motion H L hY hCompact a ha).2.2,hEi]
  let z:=radialLift (radialPush (a e) r) (u 1)
  have hz:z∈S (L.k e):=by
    have hM:=push_maps H L a ha e h0
    change 0<z.im∧z.im<L.k e
    rw [show z.im=radialPush (a e) r (u 1).im from radialLift_im _ _]
    exact ⟨(ha e).1.trans_lt hM.1,hM.2⟩
  have hZP:P e z=(β t:ℂ):=by
    calc P e z=radialMap H L (fun _=>0) (fun e=>radialPush (a e) (L.k e/2)) (E.symm (β t)):=
        (radialMap_eq H L (fun _=>le_rfl) (fun e=>(ha e).1) (push_maps H L a ha) h0 hF1).symm
      _=(β t:ℂ):=by rw [←hE,E.apply_symm_apply]
  let v:I→ℂ:=fun s=>radialLift (partialPull H L a s e) z
  have hvc:Continuous v:=by unfold v radialLift partialPull;fun_prop
  have hvm(s:I):v s∈S (h e):=by
    apply S_mono ((L.half e).trans (half_le_self (H.pos e).le))
    change (v s).im∈Ioo 0 (L.k e)
    rw [show (v s).im=partialPull H L a s e z.im from radialLift_im _ _]
    exact partialPull_maps H L a ha s e ⟨(β t).2.2 e z hz hZP,hz.2⟩
  have hvp(s:I):P e (v s)=(partialMotion H L a ha β (s,t):ℂ):=
    (radialMap_eq H L (fun e=>(ha e).1) (fun _=>le_rfl) (partialPull_maps H L a ha s) hz hZP).symm
  have hzle:z.im≤r:=by
    rw [show z.im=radialPush (a e) r (u 1).im from radialLift_im _ _,radialPush_low hr hEnd.le]
    have hP:0≤(r-a e)/r:=(div_pos (sub_pos.2 hAr) hr).le
    have hMul:=mul_le_mul_of_nonneg_left hEnd.le hP
    rw [div_mul_cancel₀ _ hr.ne'] at hMul
    linarith
  have hJoin:v 1=u 1:=by
    apply Complex.ext
    · rw [show (v 1).re=z.re from radialLift_re _ _,show z.re=(u 1).re from radialLift_re _ _]
    · rw [show (v 1).im=partialPull H L a 1 e z.im from radialLift_im _ _]
      simp only [partialPull,show (↑(1:I):ℝ)=1 from rfl,sub_self,zero_mul,one_mul,zero_add]
      rw [radialPull_low hAr hzle,show z.im=radialPush (a e) r (u 1).im from radialLift_im _ _,radialPush_low hr hEnd.le]
      field_simp <;> ring
  have hEq:∀s,u s=v s:=fun s=>(H.af e).uniq (isPreconnected_univ:IsPreconnected (univ:Set I))
    u.continuous.continuousOn hvc.continuousOn (fun s _=>hu s) (fun s _=>(hProj s).trans (hvp s).symm)
    (mem_univ (1:I)) hJoin.symm s trivial
  rw [hEq 0]
  exact radialLift_fixed (by simp [partialPull])

include ha hY hCompact hE hEi in
/-- Therefore every marked original class has its compatible true
raw cutoff lift, in the same source and terminal coordinates. The
height defect at each end is at most the selected physical trim
plus an arbitrarily small positive error. -/
theorem actual_marked_trim_converse (β:J→ trimmed H L a)(hβ:Continuous β)
    (b:Arc P h)(B:MarkedPath (Y:=Y) b)(hB:B.path=pulledPath H L a (E:=E) β):
    ∃z:C(J,ℂ),(∀t,z t∈S (h b.e))∧(∀t,P b.e (z t)=(β t:ℂ))∧
      (∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(z t).im<a b.e+ε)∧
      (∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(b.T (z t)).im<a b.f+ε):=by
  obtain ⟨U,hUm,hUp,hU1⟩:=actual_reverse_motion_lift H L a ha hY hCompact hEi β hβ b.e B.lift B.maps
    (fun t=>by rw [←hB];exact B.projects t)
  let z:C(J,ℂ):=⟨fun t=>U (0,t),U.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hZP(t:J):P b.e (z t)=(β t:ℂ):=(hUp (0,t)).trans ((actual_partial_pull_motion H L hY hCompact a ha).2.1 _)
  have hHeight(e:ι)(v:ℂ)(ε:ℝ)(hV:0<v.im)(hL:v.im<L.k e/2)(hε:v.im<ε):
      (radialLift (radialPush (a e) (L.k e/2)) v).im<a e+ε:=by
    rw [radialLift_im,radialPush_low (half_pos (L.pos e)) hL.le]
    have hP:(L.k e/2-a e)/(L.k e/2)≤1:=(div_le_one (half_pos (L.pos e))).2 (by linarith [(ha e).1])
    have hMul:= (mul_le_of_le_one_left hV.le hP).trans_lt hε
    linarith
  refine ⟨z,fun t=>hUm (0,t),hZP,?_,?_⟩
  · intro ε hε
    obtain ⟨r,hr,hR⟩:=B.start (min ε (L.k b.e/2)) (lt_min hε (half_pos (L.pos _)))
    refine ⟨r,hr,fun t ht=>?_⟩
    let u:C(I,ℂ):=⟨fun s=>U (s,t),U.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have h₁:(u 1).im<L.k b.e/2:=by change (U (1,t)).im<_;rw [hU1];exact (hR t ht).trans_le (min_le_right _ _)
    have he:=actual_reverse_low_coordinate H L a ha hY hCompact hE hEi β b.e t u (fun s=>hUm (s,t)) (fun s=>hUp (s,t)) h₁
    change (u 0).im<a b.e+ε
    rw [he]
    exact hHeight _ _ ε (hUm (1,t)).1 h₁ (by change (U (1,t)).im<ε;rw [hU1];exact (hR t ht).trans_le (min_le_left _ _))
  · intro ε hε
    obtain ⟨r,hr,hR⟩:=B.finish (min ε (L.k b.f/2)) (lt_min hε (half_pos (L.pos _)))
    refine ⟨r,hr,fun t ht=>?_⟩
    let u:C(I,ℂ):=⟨fun s=>b.T (U (s,t)),b.L.d.continuousOn.comp_continuous
      (U.continuous.comp (continuous_id.prodMk continuous_const)) (fun s=>hUm (s,t))⟩
    have h₁:(u 1).im<L.k b.f/2:=by change (b.T (U (1,t))).im<_;rw [hU1];exact (hR t ht).trans_le (min_le_right _ _)
    have hUproj(s:I):P b.f (u s)=(partialMotion H L a ha β (s,t):ℂ):=(b.L.c _ (hUm (s,t))).trans (hUp (s,t))
    have he:=actual_reverse_low_coordinate H L a ha hY hCompact hE hEi β b.f t u (fun s=>b.L.m (hUm (s,t))) hUproj h₁
    change (u 0).im<a b.f+ε
    rw [he]
    exact hHeight _ _ ε (b.L.m (hUm (1,t))).1 h₁ (by change (b.T (U (1,t))).im<ε;rw [hU1];exact (hR t ht).trans_le (min_le_left _ _))

end GeneralMultibrot.ActualPrimitiveTrimMarkedConverse

end
