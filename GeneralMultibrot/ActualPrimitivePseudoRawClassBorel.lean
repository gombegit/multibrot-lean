/- Source-only corrected-map Borel reconstruction; actual pseudo dynamics, finite contacts and literal certified walks. Not kernel checked. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRawGapEnds
public import GeneralMultibrot.PrimitiveActualLiftBorelChain
public import GeneralMultibrot.PrimitiveActualProperMarkedEventual
public import GeneralMultibrot.ActualPrimitivePseudoLiteralProjection
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePseudoBorelRawGaps GeneralMultibrot.ActualPrimitivePseudoRawGapEnds
open GeneralMultibrot.ActualPrimitivePseudoFullContactStrata
open GeneralMultibrot.PrimitiveActualLiftOpenTest GeneralMultibrot.PrimitiveActualLiftTestCorrespondence
open GeneralMultibrot.PrimitiveActualEventualTestBorel GeneralMultibrot.PrimitiveActualEventualLiftTest
open GeneralMultibrot.PrimitiveActualProperMarkedEventual
open GeneralMultibrot.ActualPrimitivePseudoLiteralProjection GeneralMultibrot.ActualPrimitiveMarkProperPath
open GeneralMultibrot.ActualPrimitiveSourceSegmentClasses GeneralMultibrot.ActualPrimitiveProjectedSegmentClasses
open GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitivePseudoSourceContact GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitiveNormalizedLeaf
namespace GeneralMultibrot.ActualPrimitivePseudoRawClassBorel
set_option maxHeartbeats 3000000
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "Leaf"=>Q.W.data.Leaf
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]
local notation "Yₙ"=>sourceExterior Q
local notation "Uₙ"=>F₀ ⁻¹' U
local notation "Kₙ" => (fun j : Fin Q.q₀ => closure (Subtype.val (Q.e j)))

def point (z:ℝ×ℝ):ℂ:=(z.1:ℂ)+(z.2:ℂ)*Complex.I
theorem point_cont:Continuous point:=by unfold point;fun_prop

def Ω (j:Fin m):Set (ℝ×ℝ):=
  point ⁻¹' GeneralMultibrot.FoliatedRectangleFlow.Bx (D.X j) ∩ (D.q j∘point) ⁻¹' Yₙ

theorem domain_open (j:Fin m):IsOpen (Ω Q j):=
  ((D.rect.hol j).continuousOn.comp point_cont.continuousOn (fun _ hz=>hz)).isOpen_inter_preimage
    ((GeneralMultibrot.FoliatedRectangleFlow.isOpen_Bx _).preimage point_cont) Q.Cs.openDomain

def phys (j:Fin m):C(Ω Q j,Yₙ):=
  ⟨fun z=>⟨D.q j (point z.val),z.property.2⟩,
    (((D.rect.hol j).continuousOn.comp_continuous (point_cont.comp continuous_subtype_val)
      (fun z=>z.property.1))).subtype_mk _⟩

def qMap : Yₙ→physicalDomain U K:=
  literalMap hd H Q.L Q.r (E:=Q.E) Q.e Q.he
theorem qmap_proper:IsProperMap (qMap Q):=literalMap_proper hd H Q.L Q.r (E:=Q.E) Q.e Q.he

def physTarget (j:Fin m):C(Ω Q j,physicalDomain U K):=
  ⟨qMap Q∘phys Q j,(qmap_proper Q).continuous.comp (phys Q j).continuous⟩

def transverse (ℓ:Leaf):ℝ:=(Q.W.coord ℓ).val.2
def atlasIndex (ℓ:Leaf):Fin m:=(Q.W.coord ℓ).val.1
theorem transverse_meas:Measurable (transverse Q):=
  measurable_snd.comp (measurable_subtype_coe.comp Q.W.coord_meas)
theorem atlas_index_meas:Measurable (atlasIndex Q):=
  measurable_fst.comp (measurable_subtype_coe.comp Q.W.coord_meas)

def properGap (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ):J→Yₙ:=
  gapPath (rawPath Q k ℓ hk) (actual_raw_path_free Q k ℓ hk)
theorem proper_gap (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ):IsProperMap (properGap Q k ℓ hk):=
  actual_raw_path_proper Q k ℓ hk

theorem actual_source_coordinate (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ)
    (j:Fin m)(hj:atlasIndex Q ℓ=j):
    ∀t:J,∃hz:(transverse Q ℓ,sortedTime Q k ℓ+(t:ℝ)*(sortedTime Q (k+1) ℓ-sortedTime Q k ℓ))∈Ω Q j,
      phys Q j ⟨(transverse Q ℓ,sortedTime Q k ℓ+(t:ℝ)*(sortedTime Q (k+1) ℓ-sortedTime Q k ℓ)),hz⟩=properGap Q k ℓ hk t:=by
  intro t
  let v:=sortedTime Q k ℓ+(t:ℝ)*(sortedTime Q (k+1) ℓ-sortedTime Q k ℓ)
  have hv:v∈Ioo (0:ℝ) 1:=by
    have ha:=hk.1;have hab:=hk.2.1;have hb:=hk.2.2.1
    constructor
    · nlinarith [mul_pos t.property.1 (sub_pos.2 hab)]
    · nlinarith [mul_pos (sub_pos.2 t.property.2) (sub_pos.2 hab)]
  have hEq:Q.W.data.g ℓ v=D.q j (point (transverse Q ℓ,v)):=by
    rw [Q.W.leaf_eq ℓ]
    unfold ActualPrimitiveNormalizedLeaf.leaf
    change D.q (atlasIndex Q ℓ) (point (transverse Q ℓ,v))=_
    rw [hj]
  have hx:transverse Q ℓ∈Ioo 0 (D.X j):=by
    have h0:=cell_inside Q (Q.W.coord ℓ)
    change transverse Q ℓ∈Ioo 0 (D.X (atlasIndex Q ℓ)) at h0
    simpa [hj] using h0
  have hMem:(transverse Q ℓ,v)∈Ω Q j:=by
    refine ⟨GeneralMultibrot.CanonicalQuadCore.bx_pt hx hv,?_⟩
    change D.q j (point (transverse Q ℓ,v))∈Yₙ
    rw [←hEq]
    exact (properGap Q k ℓ hk t).property
  refine ⟨hMem,Subtype.ext ?_⟩
  change D.q j (point (transverse Q ℓ,v))=Q.W.data.g ℓ v
  exact hEq.symm

theorem actual_target_coordinate (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ)
    (j:Fin m)(hj:atlasIndex Q ℓ=j):
    ∀t:J,∃hz:(transverse Q ℓ,sortedTime Q k ℓ+(t:ℝ)*(sortedTime Q (k+1) ℓ-sortedTime Q k ℓ))∈Ω Q j,
      physTarget Q j ⟨(transverse Q ℓ,sortedTime Q k ℓ+(t:ℝ)*(sortedTime Q (k+1) ℓ-sortedTime Q k ℓ)),hz⟩=
        (qMap Q∘properGap Q k ℓ hk) t:=by
  intro t
  obtain ⟨hz,h⟩:=actual_source_coordinate Q k ℓ hk j hj t
  exact ⟨hz,congrArg (qMap Q) h⟩

def sourceTest (k:ℕ)(j:Fin m)(e:Option (Fin Q.q₀)):Set Leaf:=
  EventuallyOpenTest (x:=transverse Q) (l:=sortedTime Q k) (r:=sortedTime Q (k+1))
    (LiftTest (P:=cov Q.Hs e) (Ω Q j) (phys Q j) (startLow Q.Hs Q.Ls e) (endLow Q.Hs Q.Ls e e id))

theorem source_test_meas (k:ℕ)(j:Fin m)(e:Option (Fin Q.q₀)):MeasurableSet (sourceTest Q k j e):=
  actual_lift_eventual_borel (transverse_meas Q) (sorted_time_meas Q k) (sorted_time_meas Q (k+1))
    ((Q.Hs.af e).actual_cover Q.Cs.openDomain) (Ω Q j) (domain_open Q j) (phys Q j)
    (startLow Q.Hs Q.Ls e) (endLow Q.Hs Q.Ls e e id) (start_low_open Q.Hs Q.Ls e)
    (end_low_open Q.Hs Q.Ls e e id continuous_id.continuousOn)

theorem source_compact_ends (K':Set Yₙ)(hK':IsCompact K')(e:Option (Fin Q.q₀)):
    (Subtype.val '' K')ᶜ∈physicalF Uₙ Kₙ e:=by
  let K₀:Set ℂ:=Subtype.val '' K'
  have hKc:IsCompact K₀:=hK'.image continuous_subtype_val
  have hKY:K₀⊆Yₙ:=by rintro _ ⟨z,hz,rfl⟩;exact z.property
  cases e with
  | none=>exact ⟨K₀,fun z hz=>(hKY hz).1,hKc,subset_rfl⟩
  | some j=>
    apply hKc.isClosed.isOpen_compl.mem_nhdsSet.2
    intro z hz hZ
    exact (hKY hZ).2 (mem_iUnion.2 ⟨j,hz⟩)

def rawTriv (k:ℕ)(ℓ:Leaf):Prop:=
  rawFree Q k ℓ ∧ endAt Q k ℓ=endAt Q (k+1) ℓ ∧ ℓ∈sourceTest Q k (atlasIndex Q ℓ) (endAt Q k ℓ)

theorem raw_triv_meas (k:ℕ):MeasurableSet {ℓ|rawTriv Q k ℓ}:=by
  have he:{ℓ|ℓ∈sourceTest Q k (atlasIndex Q ℓ) (endAt Q k ℓ)}=
      ⋃j:Fin m,⋃e:Option (Fin Q.q₀),
        (atlasIndex Q ⁻¹' {j})∩((endAt Q k ⁻¹' {e})∩sourceTest Q k j e):=by ext ℓ;simp
  change MeasurableSet ({ℓ|rawFree Q k ℓ}∩({ℓ|endAt Q k ℓ=endAt Q (k+1) ℓ}∩{ℓ|ℓ∈sourceTest Q k (atlasIndex Q ℓ) (endAt Q k ℓ)}))
  rw [he]
  have hEq:{ℓ:Leaf|endAt Q k ℓ=endAt Q (k+1) ℓ}=⋃e:Option (Fin Q.q₀),(endAt Q k ⁻¹' {e})∩(endAt Q (k+1) ⁻¹' {e}):=by ext ℓ;simp [eq_comm]
  rw [hEq]
  have hM:=MeasurableSet.iUnion (fun e:Option (Fin Q.q₀)=>((actual_end_at_meas Q k) (measurableSet_singleton e)).inter ((actual_end_at_meas Q (k+1)) (measurableSet_singleton e)))
  exact (actual_raw_free_meas Q k).inter (hM.inter
    (MeasurableSet.iUnion fun j=>MeasurableSet.iUnion fun e=>
      ((atlas_index_meas Q) (measurableSet_singleton j)).inter
        (((actual_end_at_meas Q k) (measurableSet_singleton e)).inter (source_test_meas Q k j e))))

theorem actual_raw_triv_iff (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ):
    rawTriv Q k ℓ↔PTriv (properGap Q k ℓ hk):=by
  obtain ⟨hS,hF⟩:=actual_raw_path_low_tails Q k ℓ hk
  have hC:=actual_source_coordinate Q k ℓ hk (atlasIndex Q ℓ) rfl
  have hE:=actual_eventual_test_iff_open_geom Q.Hs Q.Ls (endAt Q k ℓ) (endAt Q k ℓ) id
    (Ω Q (atlasIndex Q ℓ)) (phys Q (atlasIndex Q ℓ)) (properGap Q k ℓ hk)
    (transverse Q ℓ) (sortedTime Q k ℓ) (sortedTime Q (k+1) ℓ) hC
  have hT:=actual_ptriv_iff_eventual Q.Hs Q.Ls Q.Cs.openDomain (endAt Q k ℓ) (endAt Q (k+1) ℓ)
    (properGap Q k ℓ hk) (proper_gap Q k ℓ hk).continuous hS hF (source_compact_ends Q)
  exact ⟨fun h=>hT.2 ⟨h.2.1,hE.2 h.2.2⟩,fun h=>⟨hk,(hT.1 h).1,hE.1 (hT.1 h).2⟩⟩

def targetTest (k:ℕ)(j:Fin m)(α:A.Arc):Set Leaf:=
  EventuallyOpenTest (x:=transverse Q) (l:=sortedTime Q k) (r:=sortedTime Q (k+1))
    (LiftTest (P:=cov H (b α).e) (Ω Q j) (physTarget Q j) (startLow H Q.L (b α).e)
      (endLow H Q.L (b α).e (b α).f (b α).T))

theorem target_test_meas (k:ℕ)(j:Fin m)(α:A.Arc):MeasurableSet (targetTest Q k j α):=
  actual_lift_eventual_borel (transverse_meas Q) (sorted_time_meas Q k) (sorted_time_meas Q (k+1))
    ((H.af (b α).e).actual_cover C.openDomain) (Ω Q j) (domain_open Q j) (physTarget Q j)
    (startLow H Q.L (b α).e) (endLow H Q.L (b α).e (b α).f (b α).T) (start_low_open H Q.L (b α).e)
    (end_low_open H Q.L (b α).e (b α).f (b α).T (b α).L.d.continuousOn)

def rawSelected (k:ℕ)(ℓ:Leaf)(α:A.Arc):Prop:=rawFree Q k ℓ∧ℓ∈targetTest Q k (atlasIndex Q ℓ) α

theorem raw_selected_meas (k:ℕ)(α:A.Arc):MeasurableSet {ℓ|rawSelected Q k ℓ α}:=by
  have he:{ℓ|ℓ∈targetTest Q k (atlasIndex Q ℓ) α}=
      ⋃j:Fin m,(atlasIndex Q ⁻¹' {j})∩targetTest Q k j α:=by ext ℓ;simp
  change MeasurableSet ({ℓ|rawFree Q k ℓ}∩{ℓ|ℓ∈targetTest Q k (atlasIndex Q ℓ) α})
  rw [he]
  exact (actual_raw_free_meas Q k).inter (MeasurableSet.iUnion fun j=>
    ((atlas_index_meas Q) (measurableSet_singleton j)).inter (target_test_meas Q k j α))

theorem actual_raw_selected_iff (Ex:EndExhaustion (U:=U) (K:=K) P h)
    (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ)(α:A.Arc):
    rawSelected Q k ℓ α↔
      ∃B:MarkedPath (Y:=physicalDomain U K) (b α),B.path=qMap Q∘properGap Q k ℓ hk:=by
  have hE:=actual_eventual_test_iff_open_geom H Q.L (b α).e (b α).f (b α).T
    (Ω Q (atlasIndex Q ℓ)) (physTarget Q (atlasIndex Q ℓ)) (qMap Q∘properGap Q k ℓ hk)
    (transverse Q ℓ) (sortedTime Q k ℓ) (sortedTime Q (k+1) ℓ)
    (actual_target_coordinate Q k ℓ hk (atlasIndex Q ℓ) rfl)
  have hM:=actual_proper_marked_iff_eventual C H Ex Q.L (b α) (qMap Q∘properGap Q k ℓ hk)
    ((qmap_proper Q).comp (proper_gap Q k ℓ hk))
  exact ⟨fun h=>hM.2 (hE.2 h.2),fun h=>⟨hk,hE.1 (hM.1 h)⟩⟩
end GeneralMultibrot.ActualPrimitivePseudoRawClassBorel
