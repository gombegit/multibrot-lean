/- Source-only corrected-map Borel reconstruction; actual pseudo dynamics, finite contacts and literal certified walks. Not kernel checked. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoContactExterior
public import GeneralMultibrot.ActualPrimitivePhysicalGapPaths
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePseudoGoodLeaves GeneralMultibrot.ActualPrimitivePseudoFullContactStrata
open GeneralMultibrot.PrimitiveBorelOpenContactTimes GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked
open GeneralMultibrot.ActualPrimitivePseudoContactExterior GeneralMultibrot.ActualPrimitivePhysicalGapPaths
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitivePseudoSourceContact GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitiveNormalizedLeaf
namespace GeneralMultibrot.ActualPrimitivePseudoBorelRawGaps
set_option maxHeartbeats 2600000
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
def sortedTime (k:ℕ)(ℓ:Leaf):ℝ:=actualContactTime Q k 0 ℓ
theorem sorted_time_meas (k:ℕ):Measurable (sortedTime Q k):=actual_contact_time_meas Q k 0

def safeHeight : ℝ→J:=Function.extend (Subtype.val:J→ℝ) id (fun _=>⟨1/2,by norm_num,by norm_num⟩)
theorem safe_height_meas:Measurable safeHeight:=
  (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurable_extend measurable_id measurable_const
theorem safe_height_eq {t:ℝ}(ht:t∈Ioo (0:ℝ) 1):safeHeight t=⟨t,ht⟩:=
  Subtype.val_injective.extend_apply _ _ ⟨t,ht⟩

def safeEval (t:Leaf→ℝ)(ℓ:Leaf):ℂ:=cellLeaf Q (Q.W.coord ℓ,safeHeight (t ℓ))
theorem safe_eval_meas (t:Leaf→ℝ)(ht:Measurable t):Measurable (safeEval Q t):=
  (actual_cell_leaf_continuous Q).measurable.comp (Q.W.coord_meas.prodMk (safe_height_meas.comp ht))
theorem safe_eval_eq (t:Leaf→ℝ)(ℓ:Leaf)(ht:t ℓ∈Ioo (0:ℝ) 1):
    safeEval Q t ℓ=Q.W.data.g ℓ (t ℓ):=by
  rw [safeEval,safe_height_eq ht,Q.W.leaf_eq ℓ]
  rfl

def rawFree (k:ℕ)(ℓ:Leaf):Prop:=
  0<sortedTime Q k ℓ∧sortedTime Q k ℓ<sortedTime Q (k+1) ℓ∧sortedTime Q (k+1) ℓ<1∧
  safeEval Q (fun u=>(sortedTime Q k u+sortedTime Q (k+1) u)/2) ℓ∈Yₙ

theorem actual_raw_free_meas (k:ℕ):MeasurableSet {ℓ|rawFree Q k ℓ}:=
  (measurableSet_lt measurable_const (sorted_time_meas Q k)).inter
    ((measurableSet_lt (sorted_time_meas Q k) (sorted_time_meas Q (k+1))).inter
      ((measurableSet_lt (sorted_time_meas Q (k+1)) measurable_const).inter
        ((safe_eval_meas Q _ (((sorted_time_meas Q k).add (sorted_time_meas Q (k+1))).div_const 2)) Q.Cs.openDomain.measurableSet)))

theorem actual_raw_rank_valid (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ):
    k+1<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card:=by
  have hpos:0<sortedTime Q (k+1) ℓ:=hk.1.trans hk.2.1
  by_contra hn
  rw [sortedTime,actualContactTime,fullTime,dif_neg hn] at hpos
  exact (lt_irrefl (0:ℝ)) hpos

theorem actual_raw_contact_rank (k:ℕ)(ℓ:Leaf)
    (hk:k<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card):
    sortedTime Q k ℓ=(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).orderEmbOfFin rfl ⟨k,hk⟩:=by
  rw [sortedTime,actualContactTime,fullTime,dif_pos hk]

theorem actual_raw_contact (k:ℕ)(ℓ:Leaf)
    (hk:k<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card):
    sortedTime Q k ℓ∈Ioo (0:ℝ) 1∧pseudoSourceContact (τ:=τ) Q.O.outer (Q.W.data.g ℓ (sortedTime Q k ℓ)):=by
  have hMem:sortedTime Q k ℓ∈fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ):=by
    rw [actual_raw_contact_rank Q k ℓ hk]
    exact Finset.orderEmbOfFin_mem _ _ _
  have he:=show sortedTime Q k ℓ∈{t∈Ioo (0:ℝ) 1|pseudoSourceContact (τ:=τ) Q.O.outer (Q.W.data.g ℓ t)}
    from (actual_contact_heights_eq Q ℓ) ▸ hMem
  exact he

theorem actual_raw_gap_exterior (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ):
    ∀u∈Ioo (sortedTime Q k ℓ) (sortedTime Q (k+1) ℓ),Q.W.data.g ℓ u∈Yₙ:=by
  have hk1:=actual_raw_rank_valid Q k ℓ hk
  have hk0:k<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card:=by omega
  have hNo:∀u∈Ioo (sortedTime Q k ℓ) (sortedTime Q (k+1) ℓ),¬pseudoSourceContact (τ:=τ) Q.O.outer (Q.W.data.g ℓ u):=by
    intro u hu hC
    have hUI:u∈Ioo (0:ℝ) 1:=⟨hk.1.trans hu.1,hu.2.trans hk.2.2.1⟩
    have hMem:u∈fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ):=
      by
        change u∈(↑(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)):Set ℝ)
        rw [actual_contact_heights_eq Q ℓ]
        exact ⟨hUI,hC⟩
    rw [actual_raw_contact_rank Q _ _ hk0,actual_raw_contact_rank Q _ _ hk1] at hu
    exact consecutive_full_time_clear (d:=d) _ k hk1 u hu hMem
  have hm:(sortedTime Q k ℓ+sortedTime Q (k+1) ℓ)/2∈Ioo (0:ℝ) 1:=by
    have ha:=hk.1;have hab:=hk.2.1;have hb:=hk.2.2.1
    constructor <;> linarith
  have hMid:Q.W.data.g ℓ ((sortedTime Q k ℓ+sortedTime Q (k+1) ℓ)/2)∈Yₙ:=by
    have hM:=hk.2.2.2
    rwa [safe_eval_eq Q _ ℓ hm] at hM
  exact true_contact_free_midpoint_exterior Q ℓ hk.1 hk.2.2.1 hk.2.1 hNo hMid

def rawPath (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ):C(unitInterval,ℂ):=
  ⟨fun t=>Q.W.data.g ℓ (sortedTime Q k ℓ+(t:ℝ)*(sortedTime Q (k+1) ℓ-sortedTime Q k ℓ)),
    (Q.W.data.smooth ℓ).continuousOn.comp_continuous (by fun_prop) (fun t=>by
      have ha:=hk.1;have hab:=hk.2.1;have hb:=hk.2.2.1
      constructor
      · nlinarith [mul_nonneg t.property.1 (sub_nonneg.2 hab.le)]
      · nlinarith [mul_nonneg (sub_nonneg.2 t.property.2) (sub_nonneg.2 hab.le)])⟩

theorem actual_raw_path_free (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ):
    ∀t:unitInterval,t≠0→t≠1→ rawPath Q k ℓ hk t∈Yₙ:=by
  intro t h0 h1
  have ht0:0<(t:ℝ):=lt_of_le_of_ne t.property.1 (fun h=>h0 (Subtype.ext h.symm))
  have ht1:(t:ℝ)<1:=lt_of_le_of_ne t.property.2 (fun h=>h1 (Subtype.ext h))
  apply actual_raw_gap_exterior Q k ℓ hk
  have hab:=hk.2.1
  exact ⟨by nlinarith [mul_pos ht0 (sub_pos.2 hab)],by nlinarith [mul_pos (sub_pos.2 ht1) (sub_pos.2 hab)]⟩

theorem actual_contact_outside (z:ℂ)(hz:pseudoSourceContact (τ:=τ) Q.O.outer z):z∉Yₙ:=by
  intro hzX
  rcases hz with ⟨V,hV⟩|hV
  · let j:=Q.e.symm V
    have hcl:z∈closure (Q.e j).val:=by dsimp [j];rw [Q.e.apply_symm_apply];exact frontier_subset_closure hV
    exact hzX.2 (mem_iUnion.2 ⟨j,hcl⟩)
  · have hU:IsOpen Uₙ:=C.openU.preimage Q.smoothF.continuous
    change z∈frontier Uₙ at hV
    rw [frontier,hU.interior_eq] at hV
    exact hV.2 hzX.1

theorem actual_raw_path_proper (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ):
    IsProperMap (gapPath (rawPath Q k ℓ hk) (actual_raw_path_free Q k ℓ hk)):=by
  have hk1:=actual_raw_rank_valid Q k ℓ hk
  have hk0:k<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card:=by omega
  have h0:rawPath Q k ℓ hk 0=Q.W.data.g ℓ (sortedTime Q k ℓ):=by simp [rawPath]
  have h1:rawPath Q k ℓ hk 1=Q.W.data.g ℓ (sortedTime Q (k+1) ℓ):=by
    simp [rawPath]
  exact actual_complete_gap_proper _ _ (h0.symm ▸ actual_contact_outside Q _ (actual_raw_contact Q k ℓ hk0).2)
    (h1.symm ▸ actual_contact_outside Q _ (actual_raw_contact Q (k+1) ℓ hk1).2)

end GeneralMultibrot.ActualPrimitivePseudoBorelRawGaps
