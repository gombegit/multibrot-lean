/- Source-only exact corrected proper-class -> compact cut adapter.
   The same measured flow, same proper quotient and same actual
   fine arch are used. No equality of compact paths or their
   homotopy classes is hypothesized. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoPhysicalWk
public import GeneralMultibrot.ActualPrimitivePseudoActualClosedFromProper
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical ENNReal Finset
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp
open GeneralMultibrot.ActualPrimitivePseudoRawUpperChain GeneralMultibrot.ActualPrimitivePseudoActualArch
open GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass GeneralMultibrot.ActualPrimitivePseudoFlowRetainedGapPasPass
open GeneralMultibrot.ActualPrimitivePseudoFineEndpointAndFree GeneralMultibrot.ActualPrimitivePseudoLiteralFineEndpoints
open GeneralMultibrot.ActualPrimitivePseudoPhysicalWk GeneralMultibrot.ActualPrimitivePseudoActualClosedFromProper
open GeneralMultibrot.ActualPrimitivePseudoLiteralUpperSegments GeneralMultibrot.ActualPrimitivePseudoLiteralPrefixLift
open GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePseudoUpperLiftRep GeneralMultibrot.ActualPrimitivePseudoCountableCharts
open GeneralMultibrot.ActualPrimitiveCycleIndex
open GeneralMultibrot.PrimitivePhysicalCyclicScale hiding phase
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoProperClsCut
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4000000
local notation "I₀"=>unitInterval

/-- If the open cut is free of every closed island, continuity
   prevents even either compact endpoint from falling in an open
   island. Applies to all actual compact retained cuts. -/
theorem compact_cut_no_intr {Y J':Type}[TopologicalSpace Y]
    (Ar:GeneralMultibrot.RouteOrder.Arch Y J')(α:I₀→Y)(hC:Continuous α)
    (hFree:∀s∈Ioo (0:I₀) 1,∀I:J',α s∉Ar.isle I):
    ∀s:I₀,∀I:J',α s∉Ar.intr I:=by
  intro s I
  let V:Set I₀:=α⁻¹'(Ar.intr I)ᶜ
  have hV:IsClosed V:=(Ar.io I).isClosed_compl.preimage hC
  have hInt:Ioo (0:I₀) 1⊆V:=fun t ht hIt=>hFree t ht I (Ar.sub I hIt)
  have hAll:closure (Ioo (0:I₀) 1)⊆V:=closure_minimal hInt hV
  have hs:s∈closure (Ioo (0:I₀) 1):=by
    rw [closure_Ioo (by norm_num:(0:I₀)≠1)]
    exact ⟨s.property.1, s.property.2⟩
  exact hAll hs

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
variable (z₀:Y)
local notation "L₀"=>Q.W.data.Leaf×Fin e
local notation "Z₀"=>actualSys Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀

def literalCut(ℓ:L₀)(n:ℕ):I₀→Y:=
  GeneralMultibrot.RouteOrder.cut ((Z₀).γ ℓ) ((Z₀).c ℓ n) ((Z₀).d ℓ n)

theorem actual_hit_cut_bound (ℓ:L₀)(k:ℕ)(hk:1≤k)(hH:(Z₀).Hits ℓ k)
    (n:ℕ)(hn:n<(Z₀).M ℓ k):n<(W₀ ℓ.1).n:=by
  obtain ⟨hPos,hLe,hSome⟩:=actual_hit_prefix_data Q Ex hG hGp hF hFp T hT hComp ℓ k hk hH
  exact hn.trans_le hLe

/-- An open parameter of the compact affine cut is pointwise
   the actual upper proper representative, using the exact
   measured field equality, not a homotopy-class identification. -/
theorem actual_cut_open_eq_rep (ℓ:L₀)(n:ℕ)(hn:n<(W₀ ℓ.1).n)(t:J):
    literalCut Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n (closeParam t)=
      ((physicalUpperRep Q hF hFp hG hGp hComp T hT Ex ℓ ⟨n,hn⟩).path t).val:=by
  unfold literalCut
  change GeneralMultibrot.RouteOrder.cut (routePosition Q hG hF T hT hComp hLoc hA z₀ ℓ)
    (c₀ Q ℓ n) (d₀ Q ℓ n) (closeParam t)=_
  rw [c₀_eq Q ℓ n hn,d₀_eq Q ℓ n hn]
  change routePosition Q hG hF T hT hComp hLoc hA z₀ ℓ
      (normalTime Q ℓ ⟨n,hn⟩ t).val=
    literalPrefix Q hF T hT ℓ (normalTime Q ℓ ⟨n,hn⟩ t)
  exact routePosition_literal Q hG hF T hT hComp hLoc hA z₀ ℓ (normalTime Q ℓ ⟨n,hn⟩ t)

/-- Real proper segment obtained by restricting the compact cut
   itself to the true thin surface (same open domain J). -/
def properCut(ℓ:L₀)(n:ℕ)(hn:n<(W₀ ℓ.1).n):J→upperThin Q G:=
  fun t=>⟨literalCut Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n (closeParam t),by
    rw [actual_cut_open_eq_rep Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n hn t]
    exact ((physicalUpperRep Q hF hFp hG hGp hComp T hT Ex ℓ ⟨n,hn⟩).path t).property⟩

theorem properCut_eq_rep(ℓ:L₀)(n:ℕ)(hn:n<(W₀ ℓ.1).n):
    properCut Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n hn=
      (physicalUpperRep Q hF hFp hG hGp hComp T hT Ex ℓ ⟨n,hn⟩).path:=by
  funext t
  exact Subtype.ext (actual_cut_open_eq_rep Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n hn t)

/-- Actual quotient equality gives proper homotopy of the actual
   restricted compact cuts by Quotient.exact. -/
theorem actual_equal_useg_properCut (ℓ ℓ':L₀)(n n':ℕ)
    (hn:n<(W₀ ℓ.1).n)(hn':n'<(W₀ ℓ'.1).n)
    (hEq:useg Q hF hFp hG hGp hComp T hT Ex ℓ n=useg Q hF hFp hG hGp hComp T hT Ex ℓ' n'):
    PHom (properCut Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n hn)
      (properCut Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ' n' hn'):=by
  rw [properCut_eq_rep,properCut_eq_rep]
  rw [useg_actual_index Q Ex hG hGp hF hFp T hT hComp ℓ ⟨n,hn⟩,
    useg_actual_index Q Ex hG hGp hF hFp T hT hComp ℓ' ⟨n',hn'⟩] at hEq
  exact Quotient.exact hEq

/-- Positive-result compact segment before the first hit retains
   both actual fine marked endpoints and lies in the unfilled fine
   surface; proof uses only the already constructed literal Wk. -/
theorem actual_hit_cut_geometry(ℓ:L₀)(k:ℕ)(hk:1≤k)(hH:(Z₀).Hits ℓ k)
    (n:ℕ)(hn:n<(Z₀).M ℓ k):
    let α:=literalCut Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n
    Continuous α∧(∀s:I₀,α s∈(AF).S ∅)∧
      (∃I:J₀,α 0∈(AF).isle I)∧(∃I:J₀,α 1∈(AF).isle I):=by
  intro α
  have wk:=actual_hit_Wk Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ k hk hH
  have hL:=wk.lt n hn
  obtain ⟨hC,hD⟩:=wk.c_last hn
  have hCont:Continuous α:=GeneralMultibrot.RouteOrder.cut_cont hL.le (wk.cont.mono (Icc_subset_Icc hC hD))
  have hFree:∀s∈Ioo (0:I₀) 1,∀I:J₀,α s∉(AF).isle I:=
    fun s hs I=>wk.free n hn _ (GeneralMultibrot.RouteOrder.cut_mem' hL hs) I
  have hIntr:=compact_cut_no_intr AF α hCont hFree
  obtain ⟨I,hI,hC0⟩:=wk.mem_c n hn
  obtain ⟨J',hJ,hD1⟩:=wk.mem_d n hn
  refine ⟨hCont,fun s=>(AF).mem_S.2 ⟨mem_univ _,fun I _=>hIntr s I⟩,⟨I,?_⟩,⟨J',?_⟩⟩
  · simp only [α,literalCut,GeneralMultibrot.RouteOrder.cut_zero]
    exact hC0
  · simp only [α,literalCut,GeneralMultibrot.RouteOrder.cut_one]
    exact hD1

include hComp in
theorem upperThin_free {x:Y}(hx:x∈upperThin Q G)(I:J₀):x∉(AF).isle I:=by
  have hFreg:F x∈Ereg Q:=by
    change x∈upperThin Q G at hx
    rw [actual_upper_factor_domain Q G F hComp] at hx
    exact hx
  exact actual_free_from_thin_source Q Ex hG hFin F hComp ((source_membership Q _).1 hFreg) I

/-- Both marked endpoints of a cut in a positive first-hit prefix
   are outside the open thin domain, including the true inner
   terminal. -/
theorem actual_hit_cut_end_not_thin(ℓ:L₀)(k:ℕ)(hk:1≤k)(hH:(Z₀).Hits ℓ k)
    (n:ℕ)(hn:n<(Z₀).M ℓ k):
    let α:=literalCut Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ n
    α 0∉upperThin Q G∧α 1∉upperThin Q G:=by
  intro α
  obtain ⟨_,_,⟨I,hI⟩,⟨J',hJ⟩⟩:=actual_hit_cut_geometry Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ k hk hH n hn
  exact ⟨fun hx=>upperThin_free Q Ex hG hFin (F:=F) hComp hx I hI,fun hx=>upperThin_free Q Ex hG hFin (F:=F) hComp hx J' hJ⟩

/-- Start points in every sample with a positive first hit lie on
   the actual fine boundary, not in an open island. -/
theorem actual_start_not_intr(ℓ:L₀)(k:ℕ)(hk:1≤k)(hH:(Z₀).Hits ℓ k)(I:J₀):
    (Z₀).st ℓ∉(AF).intr I:=by
  obtain ⟨hPos,hLe,hSome⟩:=actual_hit_prefix_data Q Ex hG hGp hF hFp T hT hComp ℓ k hk hH
  have wk:=actual_hit_Wk Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ k hk hH
  let α:=literalCut Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ 0
  obtain ⟨hC,_,_,_⟩:=actual_hit_cut_geometry Q Ex hG hGp hFin hF hFp T hT hComp hLoc hA z₀ ℓ k hk hH 0 hPos
  have hFree:∀s∈Ioo (0:I₀) 1,∀J':J₀,α s∉(AF).isle J':=
    fun s hs J'=>wk.free 0 hPos _ (GeneralMultibrot.RouteOrder.cut_mem' (wk.lt 0 hPos) hs) J'
  have h0:=compact_cut_no_intr AF α hC hFree 0 I
  simpa [α,literalCut,GeneralMultibrot.RouteOrder.Sys.st] using h0

end GeneralMultibrot.ActualPrimitivePseudoProperClsCut
