/- Source-only corrected primitive Wk from literal measured positions,
   exact uSrc/uTgt fine labels, true actual finite skipped gaps and
   original PhysicalWalk.trim. No assumption of Wk.visit, no circular
   use of Sys, Pas, or Cover.topo. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoLiteralFineEndpoints
public import GeneralMultibrot.RouteFirstHits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical ENNReal Finset
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoMarkedTower
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.ActualPrimitivePseudoActualArch GeneralMultibrot.ActualPrimitivePseudoIslandDown
open GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass GeneralMultibrot.ActualPrimitivePseudoFlowRetainedGapPasPass
open GeneralMultibrot.ActualPrimitivePseudoFineEndpointAndFree GeneralMultibrot.ActualPrimitivePseudoLiteralFineEndpoints
open GeneralMultibrot.ActualPrimitivePseudoTerminalPrefixExtension GeneralMultibrot.ActualPrimitivePseudoLiteralUpperSegments
open GeneralMultibrot.ActualPrimitivePseudoMeasuredFlow
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore GeneralMultibrot.ActualPrimitivePseudoUpperLiftRep
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentProjection GeneralMultibrot.ActualPrimitivePseudoCountableCharts
open GeneralMultibrot.ActualPrimitivePseudoMeasuredSource GeneralMultibrot.ActualPrimitiveWalkBaseData
open GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular (lastIdx)
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoPhysicalWk
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 5200000
local notation "I₀"=>unitInterval

/-- Elementary no-return lemma, BEFORE Wk is constructed.
The finite ordered intervals and actual pass/free properties suffice:
the least n whose right endpoint exceeds y either gives an open
retained segment (impossible) or one intermediate gap, whose label
is not the first one. -/
theorem noReturn_from_ordered_cuts {Y J:Type}[TopologicalSpace Y]
    (Ar:GeneralMultibrot.RouteOrder.Arch Y J)(v:ℕ→Option J)(g:ℝ→Y)(c d:ℕ→ℝ)(M:ℕ)
    (hM:0<M)(hLt:∀n<M,c n<d n)(hLe:∀n,n+1<M→d n≤c (n+1))
    (hFree:∀n<M,∀z∈Ioo (c n) (d n),∀I:J,g z∉Ar.isle I)
    (hPass:∀n,n+1<M→∀z∈Icc (d n) (c (n+1)),∀I:J,g z∈Ar.isle I→v (n+1)=some I)
    (hLabels:∀n,0<n→n<M→v n≠v 0):
    ∀z∈Ioo (c 0) (d (M-1)),∀I:J,g z∈Ar.isle I→v 0≠some I:=by
  intro z hz I hI hFirst
  have hEx:∃n,n<M∧z≤d n:=⟨M-1,by omega,hz.2.le⟩
  let n:=Nat.find hEx
  have hn:n<M:=(Nat.find_spec hEx).1
  have hzD:z≤d n:=(Nat.find_spec hEx).2
  by_cases hzC:z≤c n
  · have hn0:0<n:=by
      by_contra hn'
      have he:n=0:=by omega
      rw [he] at hzC
      exact (not_le_of_gt hz.1) hzC
    have hn':n-1+1=n:=by omega
    have hzPrev:d (n-1)<z:=by
      by_contra hnz
      exact Nat.find_min hEx (show n-1<n from by omega) ⟨by omega,le_of_not_gt hnz⟩
    have hPass' :=hPass (n-1) (by omega) z ⟨hzPrev.le,by rwa [hn']⟩ I hI
    rw [hn'] at hPass'
    exact hLabels n hn0 hn (hPass'.trans hFirst.symm)
  · have hzOpen:c n<z:=lt_of_not_ge hzC
    rcases eq_or_lt_of_le hzD with he|he
    · have hNext:n+1<M:=by
        by_contra hh
        have hnFinal:n=M-1:=by omega
        rw [he,hnFinal] at hz
        exact (lt_irrefl _) hz.2
      have hPass':=hPass n hNext z ⟨he.ge,he.symm ▸ hLe n hNext⟩ I hI
      exact hLabels (n+1) (by omega) hNext (hPass'.trans hFirst.symm)
    · exact hFree n hn z ⟨hzOpen,he⟩ I hI

variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "π₀"=>π (τ:=τ) Q.O.outer
local notation "D₀"=>fun i:ZMod p=>small Q i
local notation "B₀"=>fun i:ZMod p=>large Q i (Rbig Q i)
local notation "W₀"=>Q.W.data.W
local notation "pidx"=>pseudoPrimaryIndex (τ:=τ) hd Q.e Q.W.data.start
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {Y:Type}[TopologicalSpace Y][PolishSpace Y][MeasurableSpace Y][BorelSpace Y]
variable [LocallyPathConnectedSpace (GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer)]{G:Y→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer)}(hG:IsCoveringMap G)(hGp:IsProperMap G)
local notation "J₀"=>Island (G:=G) D₀
variable (hFin:Finite (Island (G:=G) (fun i:ZMod p=>small Q i)))
local notation "AF"=>fineArch Q Ex hG hFin
variable {F:Y→(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer)}{e:ℕ}(hF:IsCoveringMap F)(hFp:IsProperMap F)
variable (T:ℕ→Chart F e)(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer),∃k,z∈(T k).U)
variable (hComp:∀z,(π (τ:=τ) Q.O.outer) (F z)=G z)
local notation "Gℂ"=>fun z:Y=>(G z:ℂ)
variable (hLoc:∀z:Y,∃N∈𝓝 z,InjOn (fun z:Y=>(G z:ℂ)) N)
variable {AS:Measure Y}(hA:∀B,MeasurableSet B→AS B=∫⁻ y,((B∩(fun z:Y=>(G z:ℂ))⁻¹'{y}).encard:ℝ≥0∞))
variable (z₀:Y)(ℓ:Q.W.data.Leaf×Fin e)
local notation "g₀"=>routePosition Q hG hF T hT hComp hLoc hA z₀ ℓ
local notation "N₀"=>(W₀ ℓ.1).n
local notation "useg₀"=>useg Q hF hFp hG hGp hComp T hT Ex ℓ

def c₀(n:ℕ):ℝ:=(W₀ ℓ.1).left (index Q.e pidx Q.W.data.g W₀ ℓ.1 n)
def d₀(n:ℕ):ℝ:=(W₀ ℓ.1).right (index Q.e pidx Q.W.data.g W₀ ℓ.1 n)
def vertex(n:ℕ):Option J₀:=
  if hn:n<N₀ then some (fineSource Q Ex hG hGp (useg₀ n))
  else if n=N₀ then fineTarget Q Ex hG hGp (useg₀ (N₀-1)) else none
local notation "v₀"=>vertex Q Ex hG hGp hF hFp T hT hComp ℓ

theorem c₀_eq(n:ℕ)(hn:n<N₀):c₀ Q ℓ n=(W₀ ℓ.1).left ⟨n,hn⟩:=by
  simp [c₀,index_eq Q.e pidx Q.W.data.g W₀ ℓ.1 hn]
theorem d₀_eq(n:ℕ)(hn:n<N₀):d₀ Q ℓ n=(W₀ ℓ.1).right ⟨n,hn⟩:=by
  simp [d₀,index_eq Q.e pidx Q.W.data.g W₀ ℓ.1 hn]
theorem vertex_src(n:ℕ)(hn:n<N₀):v₀ n=some (fineSource Q Ex hG hGp (useg₀ n)):=by simp [vertex,hn]
theorem vertex_terminal:v₀ N₀=fineTarget Q Ex hG hGp (useg₀ (N₀-1)):=by simp [vertex]

/-- The actual merged gap labels: this transfers the existing
   certified-W gap theorem to data.W using the literal equality of
   both walks, preserving every indexed measured height. -/
theorem actual_data_consecutive_gap(j k:Fin N₀)(hNext:j.val+1=k.val):
    ∃I:J₀,I.1=ov (Q.e ((W₀ ℓ.1).src k))∧
      (∀z∈Icc ((W₀ ℓ.1).right j) ((W₀ ℓ.1).left k),∀J:J₀,g₀ z∈(AF).isle J→I=J)∧
      ∃v:C(I₀,Y),(∀s,v s∈bigIsland D₀ B₀ I)∧
        GeneralMultibrot.RouteOrder.Hom ((AF).S {I}) ({v 0}:Set Y) ({v 1}:Set Y) v
          (GeneralMultibrot.RouteOrder.cut g₀ ((W₀ ℓ.1).right j) ((W₀ ℓ.1).left k)):=by
  have hC:=actual_flow_consecutive_gap_Pas_pass Q Ex hG hFin hF T hT hComp hLoc hA z₀ ℓ
  rw [Q.W.same ℓ.1] at hC
  exact hC j k hNext

theorem actual_src_contact(n:ℕ)(hn:n<N₀):
    g₀ (c₀ Q ℓ n)∈(AF).isle (fineSource Q Ex hG hGp (useg₀ n)):=by
  rw [c₀_eq Q ℓ n hn,actual_useg_source_fine Q Ex hG hGp hF hFp T hT hComp ℓ ⟨n,hn⟩]
  exact actual_flow_left_fine Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ ⟨n,hn⟩

theorem actual_tgt_inner_contact(n:ℕ)(hn:n<N₀)(q:Fin Q.q₀)
    (he:(W₀ ℓ.1).tgt ⟨n,hn⟩=some q):
    ∃I:J₀,fineTarget Q Ex hG hGp (useg₀ n)=some I∧g₀ (d₀ Q ℓ n)∈(AF).isle I:=by
  let j:Fin N₀:=⟨n,hn⟩
  let i:=ov (Q.e q)
  have ht:(physicalUpperRep Q hF hFp hG hGp hComp T hT Ex ℓ j).tgt=some (GeneralMultibrot.ActualPrimitiveCycleIndex.phase i):=by
    rw [actual_rep_tgt Q Ex hG hGp hF hFp T hT hComp ℓ j,he]
    rfl
  let I:=finishFine Q Ex hG hGp hF hFp T hT hComp ℓ j i ht
  refine ⟨I,actual_useg_target_fine Q Ex hG hGp hF hFp T hT hComp ℓ j q he,?_⟩
  rw [d₀_eq Q ℓ n hn]
  exact actual_flow_right_fine Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ j q he

theorem actual_tgt_some_contact(n:ℕ)(hn:n<N₀)(I:J₀)
    (he:fineTarget Q Ex hG hGp (useg₀ n)=some I):g₀ (d₀ Q ℓ n)∈(AF).isle I:=by
  cases ht:(W₀ ℓ.1).tgt ⟨n,hn⟩ with
  | none=>
    rw [actual_useg_target_none Q Ex hG hGp hF hFp T hT hComp ℓ ⟨n,hn⟩ ht] at he
    contradiction
  | some q=>
    obtain ⟨J,hJ,hP⟩:=actual_tgt_inner_contact Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n hn q ht
    exact (Option.some.inj (hJ.symm.trans he)) ▸ hP

include hFin hLoc hA z₀ in
/-- End and next start of each consecutive actual retained pair
   have the same proper-segment fine label, even if an arbitrary
   finite number of true trivial gaps are between them. -/
theorem actual_chain_fine(n:ℕ)(hn:n+1<N₀):
    fineTarget Q Ex hG hGp (useg₀ n)=some (fineSource Q Ex hG hGp (useg₀ (n+1))):=by
  have hn':n<N₀:=by omega
  let j:Fin N₀:=⟨n,hn'⟩
  let k:Fin N₀:=⟨n+1,hn⟩
  obtain ⟨I,hPhase,hPass,v,hV,hHom⟩:=actual_data_consecutive_gap Q Ex hG hFin hF T hT hComp hLoc hA z₀ ℓ j k rfl
  have hLe: (W₀ ℓ.1).right j≤(W₀ ℓ.1).left k:=(W₀ ℓ.1).order j k (by change n<n+1;omega)
  obtain ⟨J,hJ,hRight⟩:=actual_tgt_inner_contact Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ
    n hn' ((W₀ ℓ.1).src k) ((W₀ ℓ.1).chain j k rfl)
  have hI1:I=J:=hPass _ ⟨le_rfl,hLe⟩ J (by simpa only [d₀_eq Q ℓ n hn'] using hRight)
  have hI2:I=fineSource Q Ex hG hGp (useg₀ (n+1)):=hPass _ ⟨hLe,le_rfl⟩ _
    (by simpa only [c₀_eq Q ℓ (n+1) hn] using actual_src_contact Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ (n+1) hn)
  exact hJ.trans (congrArg some (hI1.symm.trans hI2))

include hFin hLoc hA z₀ in
theorem vertex_tgt(n:ℕ)(hn:n<N₀):v₀ (n+1)=fineTarget Q Ex hG hGp (useg₀ n):=by
  by_cases h:n+1<N₀
  · rw [vertex_src Q Ex hG hGp hF hFp T hT hComp ℓ (n+1) h]
    exact (actual_chain_fine Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n h).symm
  · have he:n+1=N₀:=by omega
    rw [he,vertex_terminal Q Ex hG hGp hF hFp T hT hComp ℓ]
    have he':N₀-1=n:=by omega
    rw [he']

/-- One physical source level underneath the literal enlarged
   proper label. Equality of that level is forced by the existing
   exact quotient down map (not merely phase equality). -/
def fineDown (I:J₀):Q.M.level (τ*p):=
  down Q G F hG hComp Ex (fineEquiv Q Ex hG I)

theorem actual_startFine_down(j:Fin N₀):
    fineDown Q Ex hG hComp (startFine Q Ex hG hGp hF hFp T hT hComp ℓ j)=Q.e ((W₀ ℓ.1).src j):=by
  let rep:=physicalUpperRep Q hF hFp hG hGp hComp T hT Ex ℓ j
  let β:=lowerRep Q ℓ j
  have he:=actual_lift_class_down Q G F hComp hG hGp hF hFp Ex β
    (liftedRep Q hF T hT ℓ j) (liftedRep Q hF T hT ℓ j).continuous
    (actual_lifted_rep_factor Q hF T hT ℓ j)
  have hRep:(sourceRep Q G F hComp hF hFp Ex rep).src=β.src:=
    congrArg (ActualPrimitiveSourceSegmentClasses.src Q.Hs Q.Ls) he
  unfold fineDown startFine
  rw [Equiv.apply_symm_apply,actual_start_down Q G F hG hF.continuous hComp Ex hF hFp rep,hRep]
  rfl

/-- This is precisely original PhysicalWalk.trim after passing
   through the actual source disk identity. No return to the first
   fine island at any intermediate vertex. -/
theorem actual_vertex_no_primary_return(n:ℕ)(h0:0<n)(hn:n<N₀):v₀ n≠v₀ 0:=by
  intro he
  have hN:(0:ℕ)<N₀:=(W₀ ℓ.1).pos
  rw [vertex_src Q Ex hG hGp hF hFp T hT hComp ℓ n hn,
    vertex_src Q Ex hG hGp hF hFp T hT hComp ℓ 0 hN] at he
  have he':=congrArg (fineDown Q Ex hG hComp) (Option.some.inj he)
  rw [actual_useg_source_fine Q Ex hG hGp hF hFp T hT hComp ℓ ⟨n,hn⟩,
    actual_useg_source_fine Q Ex hG hGp hF hFp T hT hComp ℓ ⟨0,hN⟩,
    actual_startFine_down Q Ex hG hGp hF hFp T hT hComp ℓ ⟨n,hn⟩,
    actual_startFine_down Q Ex hG hGp hF hFp T hT hComp ℓ ⟨0,hN⟩] at he'
  have hP:(W₀ ℓ.1).src ⟨n,hn⟩∈Q.e ⁻¹' Set.range ((Q.M.actualTower hd).prim (τ*p)):=by
    change Q.e ((W₀ ℓ.1).src ⟨n,hn⟩)∈Set.range ((Q.M.actualTower hd).prim (τ*p))
    rw [he',(W₀ ℓ.1).first]
    exact ⟨Q.W.data.start ℓ.1,by simp [pseudoPrimaryIndex]⟩
  exact (W₀ ℓ.1).trim ⟨n,hn⟩ h0 hP

/-- Exact Pas gap and Wk.pass with the route vertex label, because
   the actual next marked source belongs to its fine closure. -/
theorem actual_vertex_gap(n:ℕ)(hn:n+1<N₀):
    ∃I:J₀,v₀ (n+1)=some I∧
      (∀z∈Icc (d₀ Q ℓ n) (c₀ Q ℓ (n+1)),∀J:J₀,g₀ z∈(AF).isle J→v₀ (n+1)=some J)∧
      ∃v:C(I₀,Y),(∀s,v s∈bigIsland D₀ B₀ I)∧
        GeneralMultibrot.RouteOrder.Hom ((AF).S {I}) ({v 0}:Set Y) ({v 1}:Set Y) v
          (GeneralMultibrot.RouteOrder.cut g₀ (d₀ Q ℓ n) (c₀ Q ℓ (n+1))):=by
  have hn':n<N₀:=by omega
  let j:Fin N₀:=⟨n,hn'⟩
  let k:Fin N₀:=⟨n+1,hn⟩
  obtain ⟨I,hPhase,hPass,v,hV,hHom⟩:=actual_data_consecutive_gap Q Ex hG hFin hF T hT hComp hLoc hA z₀ ℓ j k rfl
  have hLe: (W₀ ℓ.1).right j≤(W₀ ℓ.1).left k:=(W₀ ℓ.1).order j k (by change n<n+1;omega)
  have hI:I=fineSource Q Ex hG hGp (useg₀ (n+1)):=hPass _ ⟨hLe,le_rfl⟩ _
    (by simpa only [c₀_eq Q ℓ (n+1) hn] using actual_src_contact Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ (n+1) hn)
  have hVert:v₀ (n+1)=some I:=(vertex_src Q Ex hG hGp hF hFp T hT hComp ℓ (n+1) hn).trans (congrArg some hI.symm)
  refine ⟨I,hVert,?_,v,hV,?_⟩
  · intro z hz J hJ
    exact hVert.trans (congrArg some (hPass z (by simpa only [d₀_eq Q ℓ n hn',c₀_eq Q ℓ (n+1) hn] using hz) J hJ))
  · simpa only [d₀_eq Q ℓ n hn',c₀_eq Q ℓ (n+1) hn] using hHom

/-- A marked terminal of the route is necessarily an inner
   downstairs terminal. The outer label cannot be faked by extension. -/
theorem actual_marked_terminal_inner(I:J₀)(he:v₀ N₀=some I):terminalInner Q ℓ.1:=by
  let j:Fin N₀:=⟨N₀-1,by have:0<N₀:=(W₀ ℓ.1).pos;omega⟩
  cases ht:(W₀ ℓ.1).tgt j with
  | none=>
    rw [vertex_terminal Q Ex hG hGp hF hFp T hT hComp ℓ,
      actual_useg_target_none Q Ex hG hGp hF hFp T hT hComp ℓ j ht] at he
    contradiction
  | some q=>
    have hC:∀j':Fin (Q.W.cert ℓ.1).W.n,j'.val=(Q.W.cert ℓ.1).W.n-1→
        (Q.W.cert ℓ.1).W.tgt j'=some q→terminalInner Q ℓ.1:=by
      intro j' hIdx hT
      have hh:j'=lastIdx (Q.W.cert ℓ.1):=Fin.ext hIdx
      exact ⟨q,hh ▸ hT⟩
    rw [Q.W.same ℓ.1] at hC
    exact hC j rfl ht

/-- Complete prefix up to a genuine inner vertex is actually
   contained in the extended domain of the same measured sheet. -/
theorem actual_window_of_marked_prefix(M:ℕ)(hM:0<M)(hN:M≤N₀)
    (hSome:∃I:J₀,v₀ M=some I):
    Icc (c₀ Q ℓ 0) (d₀ Q ℓ (M-1))⊆extendedHeight Q ℓ.1:=by
  have hN0:0<N₀:=(W₀ ℓ.1).pos
  have hp:M-1<N₀:=by omega
  rw [c₀_eq Q ℓ 0 hN0,d₀_eq Q ℓ (M-1) hp]
  have hC (W : PhysicalWalk
      (U:=((criticalIter d c ∘ φ)^[τ*p]) ⁻¹' Q.O.outer.U)
      (K:=fun i:Fin Q.q₀=>closure (Q.e i).val)
      (Q.e ⁻¹' Set.range ((Q.M.actualTower hd).prim (τ*p))) (Q.W.data.g ℓ.1) (pidx ℓ.1))
      (he:W=(Q.W.cert ℓ.1).W)(hN':M≤W.n)(hi:M=W.n→terminalInner Q ℓ.1):
      Icc (W.left ⟨0,W.pos⟩) (W.right ⟨M-1,by omega⟩)⊆extendedHeight Q ℓ.1:=by
    subst W
    exact actual_first_hit_window Q ℓ.1 hM hN' hi
  apply hC _ (Q.W.same ℓ.1).symm hN
  intro he
  obtain ⟨I,hI⟩:=hSome
  rw [he] at hI
  exact actual_marked_terminal_inner Q Ex hG hGp hF hFp T hT hComp ℓ I hI

/-- No continuity outside the actual swept domain is asserted.
   The extended prefix gives the complete closed prefix continuity. -/
theorem actual_prefix_continuous(M:ℕ)(hM:0<M)(hN:M≤N₀)
    (hSome:∃I:J₀,v₀ M=some I):
    ContinuousOn g₀ (Icc (c₀ Q ℓ 0) (d₀ Q ℓ (M-1))):=by
  let V:=Icc (c₀ Q ℓ 0) (d₀ Q ℓ (M-1))
  have hV:=actual_window_of_marked_prefix Q Ex hG hGp hF hFp T hT hComp ℓ M hM hN hSome
  rw [continuousOn_iff_continuous_domRestrict]
  have hC:Continuous (fun z:V=>extendedPrefix Q hF T hT ℓ ⟨z.val,hV z.property⟩):=
    (extendedPrefix Q hF T hT ℓ).continuous.comp (continuous_subtype_val.subtype_mk _)
  convert hC using 1
  funext z
  exact routePosition_extended Q hG hF T hT hComp hLoc hA z₀ ℓ ⟨z.val,hV z.property⟩

/-- Full literal Wk on every available marked prefix, in particular
   the one ending at an actual j-th first hit. The no-return proof
   never calls Wk.visit. -/
theorem actual_physical_Wk(M:ℕ)(hM:0<M)(hN:M≤N₀)
    (hSome:∃I:J₀,v₀ M=some I):
    GeneralMultibrot.RouteOrder.Wk AF v₀ M g₀ (c₀ Q ℓ) (d₀ Q ℓ):=by
  have hLt:∀n<M,c₀ Q ℓ n<d₀ Q ℓ n:=by
    intro n hn
    have hn':n<N₀:=hn.trans_le hN
    rw [c₀_eq Q ℓ n hn',d₀_eq Q ℓ n hn']
    exact ((W₀ ℓ.1).bounds ⟨n,hn'⟩).2.1
  have hLe:∀n,n+1<M→d₀ Q ℓ n≤c₀ Q ℓ (n+1):=by
    intro n hn
    have hn':n<N₀:=by omega
    have hn'':n+1<N₀:=hn.trans_le hN
    rw [d₀_eq Q ℓ n hn',c₀_eq Q ℓ (n+1) hn'']
    exact (W₀ ℓ.1).order ⟨n,hn'⟩ ⟨n+1,hn''⟩ (by change n<n+1;omega)
  have hFree:∀n<M,∀z∈Ioo (c₀ Q ℓ n) (d₀ Q ℓ n),∀I:J₀,g₀ z∉(AF).isle I:=by
    intro n hn z hz I
    have hn':n<N₀:=hn.trans_le hN
    rw [c₀_eq Q ℓ n hn',d₀_eq Q ℓ n hn'] at hz
    exact actual_flow_retained_free Q Ex hG hFin hF T hT hComp hLoc hA z₀ ℓ ⟨n,hn'⟩ hz I
  have hPass:∀n,n+1<M→∀z∈Icc (d₀ Q ℓ n) (c₀ Q ℓ (n+1)),∀I:J₀,g₀ z∈(AF).isle I→v₀ (n+1)=some I:=by
    intro n hn
    obtain ⟨I,hI,hP,_⟩:=actual_vertex_gap Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n (hn.trans_le hN)
    exact hP
  refine ⟨hM,hLt,hLe,?_,?_,hFree,hPass,
    actual_prefix_continuous Q Ex hG hGp hF hFp T hT hComp hLoc hA z₀ ℓ M hM hN hSome,
    fun _ _=>mem_univ _,?_⟩
  · intro n hn
    have hn':n<N₀:=hn.trans_le hN
    exact ⟨_,vertex_src Q Ex hG hGp hF hFp T hT hComp ℓ n hn',
      actual_src_contact Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n hn'⟩
  · intro n hn
    have hn':n<N₀:=hn.trans_le hN
    have hSome':∃I:J₀,v₀ (n+1)=some I:=by
      by_cases he:n+1=M
      · simpa only [he] using hSome
      · have hn'':n+1<N₀:=by omega
        exact ⟨_,vertex_src Q Ex hG hGp hF hFp T hT hComp ℓ (n+1) hn''⟩
    obtain ⟨I,hI⟩:=hSome'
    have htgt:fineTarget Q Ex hG hGp (useg₀ n)=some I:=
      (vertex_tgt Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n hn').symm.trans hI
    exact ⟨I,hI,actual_tgt_some_contact Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n hn' I htgt⟩
  · exact noReturn_from_ordered_cuts AF v₀ g₀ (c₀ Q ℓ) (d₀ Q ℓ) M hM hLt hLe hFree hPass
      (fun n hp hlt=>actual_vertex_no_primary_return Q Ex hG hGp hF hFp T hT hComp ℓ n hp (hlt.trans_le hN))

/-- The exact visit conclusion for a marked prefix follows only
   AFTER the true Wk is constructed, so the no-return proof above
   does not circularly use visit. -/
theorem actual_physical_visit(M:ℕ)(hM:0<M)(hN:M≤N₀)(hSome:∃I:J₀,v₀ M=some I)
    {y:ℝ}(hy:y∈Icc (c₀ Q ℓ 0) (d₀ Q ℓ (M-1))){I:J₀}(hI:g₀ y∈(AF).isle I):
    ∃n≤M,v₀ n=some I∧(n=0→y=c₀ Q ℓ 0)∧(0<n→d₀ Q ℓ (n-1)≤y)∧(n<M→y≤c₀ Q ℓ n):=
  (actual_physical_Wk Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ M hM hN hSome).visit hy hI



/-- The first hit is a real marked vertex. Hit bounds and positivity
   follow from the finite first-hits theorem; no fictional extension
   of the measured path is used. -/
theorem actual_hit_prefix_data(k:ℕ)(hk:1≤k)
    (hHits:∃n≤N₀,k+1≤#(GeneralMultibrot.RouteFirstHits.met v₀ n)):
    let M:=GeneralMultibrot.RouteFirstHits.hit v₀ k
    0<M∧M≤N₀∧∃I:J₀,v₀ M=some I:=by
  let M:=GeneralMultibrot.RouteFirstHits.hit v₀ k
  have hEx:∃n,k+1≤#(GeneralMultibrot.RouteFirstHits.met v₀ n):=hHits.imp (fun _ h=>h.2)
  have hPos:0<M:=GeneralMultibrot.RouteFirstHits.hit_pos hk hEx
  obtain ⟨n,hn,hK⟩:=hHits
  have hLe:M≤N₀:=(GeneralMultibrot.RouteFirstHits.hit_le hK).trans hn
  obtain ⟨I,hI,_⟩:=GeneralMultibrot.RouteFirstHits.hit_new hk hEx
  exact ⟨hPos,hLe,I,hI⟩

theorem actual_hit_Wk(k:ℕ)(hk:1≤k)
    (hHits:∃n≤N₀,k+1≤#(GeneralMultibrot.RouteFirstHits.met v₀ n)):
    GeneralMultibrot.RouteOrder.Wk AF v₀ (GeneralMultibrot.RouteFirstHits.hit v₀ k)
      g₀ (c₀ Q ℓ) (d₀ Q ℓ):=by
  obtain ⟨hPos,hLe,hSome⟩:=actual_hit_prefix_data Q Ex hG hGp hF hFp T hT hComp ℓ k hk hHits
  exact actual_physical_Wk Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ _ hPos hLe hSome

theorem actual_hit_sub(k:ℕ)(hk:1≤k)
    (hHits:∃n≤N₀,k+1≤#(GeneralMultibrot.RouteFirstHits.met v₀ n)):
    Icc (c₀ Q ℓ 0) (d₀ Q ℓ (GeneralMultibrot.RouteFirstHits.hit v₀ k-1))⊆udom Q ℓ:=by
  obtain ⟨hPos,hLe,hSome⟩:=actual_hit_prefix_data Q Ex hG hGp hF hFp T hT hComp ℓ k hk hHits
  have hWin:=actual_window_of_marked_prefix Q Ex hG hGp hF hFp T hT hComp ℓ _ hPos hLe hSome
  intro x hx
  exact actual_extended_prefix_udom Q ℓ ⟨x,hWin hx⟩

/-- The actual route system of all measured leaves and covering
   sheets. Injectivity is the already proved global uflow
   injectivity on its actual swept domain. Both wk and sub above
   are proved from the first-hit window, never from this structure. -/
def actualSys:GeneralMultibrot.RouteOrder.Sys AF (Q.W.data.Leaf×Fin e) where
  v:=fun L=>vertex Q Ex hG hGp hF hFp T hT hComp L
  len:=fun L=>(W₀ L.1).n
  γ:=fun L=>routePosition Q hG hF T hT hComp hLoc hA z₀ L
  c:=fun L=>c₀ Q L
  d:=fun L=>d₀ Q L
  dom:=udom Q
  wk:=fun L k hk hHits=>actual_hit_Wk Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ L k hk hHits
  sub:=fun L k hk hHits=>actual_hit_sub Q Ex hG hGp hF hFp T hT hComp L k hk hHits
  inj:=uflow_injective Q hF T hT (continuous_subtype_val.comp hG.continuous)
    (actual_projection_complex_factor Q hComp) hLoc hA z₀

/-- Pas.gap on the actual Sys, not on any synthetic walk.
   Pas.cls_eq is a different proper-to-closed adapter. -/
theorem actualSys_gap (L:Q.W.data.Leaf×Fin e)(k:ℕ)(hk:1≤k)
    (hHits:(actualSys Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀).Hits L k)
    (n:ℕ)(hn:n+1<(actualSys Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀).M L k):
    let Z:=actualSys Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀
    ∃I:J₀,Z.v L (n+1)=some I∧∃v:I₀→Y,Continuous v∧
      (∀s,v s∈bigIsland D₀ B₀ I)∧
      GeneralMultibrot.RouteOrder.Hom ((AF).S {I}) ({v 0}:Set Y) ({v 1}:Set Y) v
        (GeneralMultibrot.RouteOrder.cut (Z.γ L) (Z.d L n) (Z.c L (n+1))):=by
  let Z:=actualSys Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀
  have hH:∃n≤(W₀ L.1).n,k+1≤#(GeneralMultibrot.RouteFirstHits.met (Z.v L) n):=hHits
  obtain ⟨hPos,hLe,hSome⟩:=actual_hit_prefix_data Q Ex hG hGp hF hFp T hT hComp L k hk hH
  have hn':n+1<(W₀ L.1).n:=hn.trans_le hLe
  obtain ⟨I,hI,_,v,hV,hHom⟩:=actual_vertex_gap Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ L n hn'
  exact ⟨I,hI,v,v.continuous,hV,hHom⟩

end GeneralMultibrot.ActualPrimitivePseudoPhysicalWk
