/- Source-only actual corrected primitive Pas. The actual same-frame
   proper-to-closed theorem consumes literal cuts and their existing
   proper homotopy, after exact frame-arch identification. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoProperClsCut
public import GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
public import GeneralMultibrot.ActualPrimitivePseudoMeasuredFrameFields
public import GeneralMultibrot.RouteTraceCount
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped Classical ENNReal Finset
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoMarkedCover
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
open GeneralMultibrot.ActualPrimitivePseudoActualArch GeneralMultibrot.ActualPrimitivePseudoActualFrameArchRim
open GeneralMultibrot.ActualPrimitivePseudoRetainedGapPasPass GeneralMultibrot.ActualPrimitivePseudoRetainedGapActualFrame
open GeneralMultibrot.ActualPrimitivePseudoPhysicalWk GeneralMultibrot.ActualPrimitivePseudoProperClsCut
open GeneralMultibrot.ActualPrimitivePseudoActualClosedFromProper GeneralMultibrot.ActualPrimitivePseudoPreparedFineFill
open GeneralMultibrot.ActualPrimitivePseudoLiteralUpperSegments GeneralMultibrot.ActualPrimitivePseudoUpperSegmentCore
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitivePseudoGaloisFrame
open GeneralMultibrot.ActualPrimitivePseudoFrameChart GeneralMultibrot.ActualPrimitivePseudoFrameDeck
open GeneralMultibrot.ActualPrimitivePseudoCountableCharts GeneralMultibrot.ActualPrimitivePseudoSmallIslandLabels
open GeneralMultibrot.PrimitiveActualGaloisFactor GeneralMultibrot.PrimitiveActualGaloisAction
open GeneralMultibrot.ActualPrimitiveCycleIndex GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.RoutePunct
open GeneralMultibrot.RouteOrder (Gen)
open GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy (ov)
namespace GeneralMultibrot.ActualPrimitivePseudoFramePas
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "O₀"=>Q.O.outer
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) O₀
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) O₀
local notation "π₀"=>π (τ:=τ) O₀
local notation "baseX"=>commonPoint (τ:=τ) O₀
local notation "D₀"=>fun i:ZMod p=>small Q i
local notation "B₀"=>fun i:ZMod p=>large Q i (Rbig Q i)
local notation "r₀"=>fun j:Fin p=>Q.r (some j)
local notation "R₀"=>fun j:Fin p=>(Q.r (some j)+Q.L.k (some j))/2
local notation "H₀"=>localGroup (τ:=τ) O₀ hd
local notation "G₀"=>globalGroup (τ:=τ) O₀ hd
variable (Ex:EndExhaustion (U:=U) (K:=K) P h)
variable {f:ℕ}(u:Fin (f+1)≃↥(Sheet (τ:=τ) (Q.O.outer)))
local notation "S₀"=>↥(Regular (P:=π₀) (x₀:=baseX) (m:=f) u)
local notation "g₀"=>projection (P:=π₀) (x₀:=baseX) (m:=f) u
local notation "f₀"=>factor (P:=π₀) (x₀:=baseX) (m:=f) u
local notation "e₀"=>factDegree O₀ hd u
local notation "J₀"=>Island (G:=g₀) D₀
local notation "L₀"=>Q.W.data.Leaf×Fin e₀
variable (W:FrameData (Q.O.outer) hd u)
local instance : LocallyPathConnectedSpace X₀:=(targetOpen (τ:=τ) O₀).locallyPathConnectedSpace
local notation "gP"=>actual_frame_projection_proper O₀ hd u W
local notation "hFin"=>islands_fin (τ:=τ) O₀ hd u
local notation "hComp"=>fun z:S₀=>projection_factor (P:=π₀) (x₀:=baseX) (m:=f) u z
local notation "AF"=>fineArch Q Ex W.projCover hFin
local notation "AC"=>actualArch O₀ hd C H Q.L Ex r₀ R₀ (hr_midpoint Q) (hR_midpoint Q)
  Q.fineCore (actual_prepared_fine_fill Q) Q.hFr u W
variable (T:ℕ→Chart (factor (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=f) u) (factDegree (Q.O.outer) hd u))(hT:∀z:(GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) (Q.O.outer)),∃k,z∈(T k).U)(z₀:(↥(Regular (P:=(π (τ:=τ) (Q.O.outer))) (x₀:=(commonPoint (τ:=τ) (Q.O.outer))) (m:=f) u)))
local notation "Z₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; actualSys Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀)
local notation "cut₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; literalCut Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀)
local notation "useg₀"=> (letI : PolishSpace S₀ := W.polish; letI : MeasurableSpace S₀ := W.mS; letI : BorelSpace S₀ := W.borelS; useg Q W.Fcov W.Fproper W.projCover gP hComp T hT Ex)
local notation "Cthin"=>upperThin Q g₀

/-- The actual same physical Rim, on the definitional identical
   fine arch constructed by the literal Wk proof. -/
def frameRim:GeneralMultibrot.RouteOrder.Rim AF:=
  actualRim O₀ hd C H Q.L Ex r₀ R₀ (hr_midpoint Q) (hR_midpoint Q)
      Q.fineCore (actual_prepared_fine_fill Q) Q.hFr u W

/-- Exact Pas.cls_eq. Each closed cut is continuous on its genuine
   positive first-hit prefix, avoids all open fine islands, retains
   marked endpoints, and is the same actual proper upper arc on J.
   The proper segment quotient equality is converted by Quotient.exact. -/
theorem actual_frame_cls_eq (ℓ ℓ':L₀)(k k':ℕ)(hk:1≤k)(hk':1≤k')
    (hH:(Z₀).Hits ℓ k)(hH':(Z₀).Hits ℓ' k')
    (n n':ℕ)(hn:n<(Z₀).M ℓ k)(hn':n'<(Z₀).M ℓ' k')
    (he:useg₀ ℓ n=useg₀ ℓ' n'):
    GeneralMultibrot.RouteOrder.Seq AF (cut₀ ℓ n) (cut₀ ℓ' n'):=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  have hna:=actual_hit_cut_bound Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ k hk hH n hn
  have hnb:=actual_hit_cut_bound Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' k' hk' hH' n' hn'
  obtain ⟨hα,hαS,⟨I,hα0⟩,⟨J',hα1⟩⟩:=
    actual_hit_cut_geometry Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ k hk hH n hn
  obtain ⟨hβ,hβS,_,_⟩:=
    actual_hit_cut_geometry Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' k' hk' hH' n' hn'
  obtain ⟨hβ0,hβ1⟩:=
    actual_hit_cut_end_not_thin Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' k' hk' hH' n' hn'
  have hαW:∀t:J,cut₀ ℓ n (closeParam t)∈Cthin:=fun t=> (properCut Q Ex W.projCover gP hFin
    W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ n hna t).property
  have hβW:∀t:J,cut₀ ℓ' n' (closeParam t)∈Cthin:=fun t=> (properCut Q Ex W.projCover gP hFin
    W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ' n' hnb t).property
  have hSame:=actual_equal_useg_properCut Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀ ℓ ℓ' n n' hna hnb he
  exact actual_frame_seq_of_proper O₀ hd C H Q.L Ex r₀ R₀ (hr_midpoint Q) (hR_midpoint Q)
    Q.fineCore (actual_prepared_fine_fill Q) Q.hFr Q.r (fun _=>rfl) u W
    (cut₀ ℓ n) (cut₀ ℓ' n') hα hβ hαS hβS hαW hβW I J' hα0 hα1 hβ0 hβ1 hSame

/-- Full Pas on the actual Sys. The neighborhood is the very same
   enlarged actual component corresponding to each fine label. -/
def actualFramePas:GeneralMultibrot.RouteOrder.Pas Z₀ (USeg Q g₀):= by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  exact {
    cls:=useg₀
    cls_eq:=fun ℓ ℓ' k k' hk hk' hH hH' n n' hn hn' he=>
      actual_frame_cls_eq Q Ex u W T hT z₀ ℓ ℓ' k k' hk hk' hH hH' n n' hn hn' he
    Q:=bigIsland D₀ B₀
    isle_Q:=fun I=>by
      change closure I.2.val⊆bigIsland D₀ B₀ I
      rw [actual_isle_closed_relation W.projCover D₀ B₀ I
        (fun i=>actual_large_open Q i (Rbig Q i) (Rbig_bounds Q i).1 (Rbig_bounds Q i).2 Ex)
        (same_mark_closure Q) (same_mark_reflect Q Ex W.projCover)]
      exact inter_subset_left
    Q_disj:=fun I J' x hx hy=>actual_big_isl_disj D₀ B₀ (same_mark_closure Q)
      (same_mark_reflect Q Ex W.projCover) (same_mark_disjoint Q) I J' hx hy
    Q_S:=fun I V hI=>(same_big_filled Q Ex W.projCover hFin I).trans
      ((AF).S_mono (singleton_subset_iff.2 hI))
    gap:=fun ℓ k hk hH n hn=>actualSys_gap Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀
      ℓ k hk hH n hn }

include W in
/-- No new uniformization hypothesis: the actual frame is already
   a covering of an open punctured subset of the physical plane. -/
theorem actual_frame_planeCov:GeneralMultibrot.PlaneUniversalCover.PlaneCov S₀:=
  ⟨X₀,g₀,targetOpen (τ:=τ) O₀,W.projCover⟩

/-- The genuine number of rims is bounded by the same local group,
   hence finite. No bound in global sheet multiplicity is used. -/
theorem frame_rim_bound(I:J₀):
    ENat.card ((frameRim Q Ex u W).Cir I)≤Nat.card ↥(H₀ I.1):=by
  obtain ⟨i,g,hI⟩:=actual_fine_isl_surj O₀ hd u I
  rw [←hI]
  exact actual_local_rim_count O₀ hd C H Q.L Ex r₀ R₀ (hr_midpoint Q) (hR_midpoint Q)
    Q.fineCore (actual_prepared_fine_fill Q) Q.hFr u W i g

theorem frame_rim_finite(I:J₀):Finite ((frameRim Q Ex u W).Cir I):=
  ENat.card_lt_top.mp ((frame_rim_bound Q Ex u W I).trans_lt (ENat.natCast_lt_top _))

theorem frame_rim_nat_bound(I:J₀):Nat.card ((frameRim Q Ex u W).Cir I)≤Nat.card ↥(H₀ I.1):=by
  letI:=frame_rim_finite Q Ex u W I
  have h:=frame_rim_bound Q Ex u W I
  rw [ENat.card_eq_coe_natCard] at h
  exact_mod_cast h

include Ex W in
theorem frame_enlarged_rank(I:J₀):Gen (Nat.card ↥(H₀ I.1)*τ) (bigIsland D₀ B₀ I):=by
  obtain ⟨i,g,hI⟩:=actual_fine_isl_surj O₀ hd u I
  rw [←hI]
  exact (actual_large_region_local_rank O₀ hd C H Q.L Ex r₀ R₀ (hr_midpoint Q) (hR_midpoint Q)
    Q.fineCore (actual_prepared_fine_fill Q) Q.hFr u W i g).2

/-- Exact topological count on the actual finite sample of actual
   measured leaves and actual proper segment classes. This is the
   Cover.topo analytic-topological core; no independent rank or
   circle premise remains. The source Long->Hits adapter is separate. -/
theorem actual_frame_trace_bound(k:ℕ)(I₀:J₀)(hTrace:Fin k→Option J₀)
    (P':Finset L₀)(V:Finset J₀)(E:Finset (USeg Q g₀))(R:ℕ)
    (hLocal:∀I∈V,Nat.card ↥(H₀ I.1)≤R)
    (hP:∀ℓ∈P',(Z₀).Hits ℓ k∧(Z₀).v ℓ 0=some I₀∧
      (∀j:Fin k,(Z₀).v ℓ ((Z₀).M ℓ (j+1))=hTrace j)∧
      GeneralMultibrot.RouteFirstHits.met ((Z₀).v ℓ) ((Z₀).M ℓ k)⊆V∧
      ∀n<(Z₀).M ℓ k,useg₀ ℓ n∈E)
    (r:ℕ)(hr:1≤r)(hrk:r≤k):
    #(P'.image ((Z₀).pcls (frameRim Q Ex u W) r))≤GeneralMultibrot.RouteOrder.actualTraceClassBound R τ #V #E∧
      #(P'.image ((Z₀).lcls (frameRim Q Ex u W) r))≤GeneralMultibrot.RouteOrder.actualTraceClassBound R τ #V #E:=by
  letI : PolishSpace S₀ := W.polish
  letI : MeasurableSpace S₀ := W.mS
  letI : BorelSpace S₀ := W.borelS
  apply GeneralMultibrot.RouteOrder.trace_count_checked (B:=frameRim Q Ex u W) (j:=r)
    (actualFramePas Q Ex u W T hT z₀) (actual_frame_planeCov Q u W)
    I₀ hTrace P' V E R τ
  · exact frame_rim_finite Q Ex u W
  · intro I hI;exact (frame_rim_nat_bound Q Ex u W I).trans (hLocal I hI)
  · intro I hI
    exact Gen.mono (frame_enlarged_rank Q Ex u W I)
      ((Nat.mul_le_mul_right τ (hLocal I hI)).trans (Nat.le_add_right _ _))
  · intro ℓ hℓ
    exact ⟨(hP ℓ hℓ).1,fun I=>actual_start_not_intr Q Ex W.projCover gP hFin W.Fcov W.Fproper T hT hComp W.Glocal W.area z₀
      ℓ k (hr.trans hrk) (hP ℓ hℓ).1 I,(hP ℓ hℓ).2⟩
  · exact hr
  · exact hrk

end GeneralMultibrot.ActualPrimitivePseudoFramePas
