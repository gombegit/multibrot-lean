/-
SPDX-License-Identifier: Apache-2.0
Exact arbitrary physical horizontal-path truncation and reparametrization.
Combines true three-piece same-end homotopy with an actual reparametrization
homotopy of the original path, so no special parametrization is assumed.
-/
module
public import GeneralMultibrot.PrimitiveSameEndHomotopy

@[expose] public section
open Set Filter Topology Metric Function
open scoped Classical
open GeneralMultibrot.PrimitiveHorizontalRetraction GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveHorizontalGluing GeneralMultibrot.PrimitiveHomotopyLiftEnds
open GeneralMultibrot.PrimitiveSameEndHomotopy

namespace GeneralMultibrot.PrimitiveSplitHorizontal
noncomputable section
set_option maxHeartbeats 5000000

abbrev I := unitInterval

def travel (a b t : I) : I := ⟨(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ),
  ⟨add_nonneg (mul_nonneg (sub_nonneg.2 t.property.2) a.property.1) (mul_nonneg t.property.1 b.property.1),by nlinarith [mul_nonneg (sub_nonneg.2 t.property.2) (sub_nonneg.2 a.property.2),mul_nonneg t.property.1 (sub_nonneg.2 b.property.2)]⟩⟩

theorem travel_cont : Continuous (fun z : I×I×I=>travel z.1 z.2.1 z.2.2) :=
  by unfold travel;exact Continuous.subtype_mk (by fun_prop) _

theorem travel_cont_time (a b : I) : Continuous (travel a b) :=
  travel_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))

theorem travel_zero (a b : I) : travel a b 0=a := Subtype.ext (by norm_num [travel])
theorem travel_one (a b : I) : travel a b 1=b := Subtype.ext (by norm_num [travel])

theorem travel_bounds {a b t : I} (h : a≤b) : a≤travel a b t∧travel a b t≤b := by
  change (a:ℝ)≤(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ) ∧ (1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)≤(b:ℝ)
  have h' : (a:ℝ)≤b := h
  constructor <;> nlinarith [mul_nonneg t.property.1 (sub_nonneg.2 h'),mul_nonneg (sub_nonneg.2 t.property.2) (sub_nonneg.2 h')]

theorem travel_gt {a b t : I} (h : a<b) (ht : t≠0) : a<travel a b t := by
  change (a:ℝ)<(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)
  have ht' : 0<(t:ℝ) := lt_of_le_of_ne t.property.1 (fun e=>ht (Subtype.ext e.symm))
  have h' : (a:ℝ)<b := h
  nlinarith [mul_pos ht' (sub_pos.2 h')]

theorem travel_lt {a b t : I} (h : a<b) (ht : t≠1) : travel a b t<b := by
  change (1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)<(b:ℝ)
  have ht' : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun e=>ht (Subtype.ext e))
  have h' : (a:ℝ)<b := h
  nlinarith [mul_pos (sub_pos.2 ht') (sub_pos.2 h')]

def truncate (b : C(I,ℂ)) (u v : I) : C(I,ℂ) := b.comp ⟨travel u v,travel_cont_time u v⟩

theorem truncate_zero (b : C(I,ℂ)) (u v : I) : truncate b u v 0=b u := by change b (travel u v 0)=_;rw [travel_zero]
theorem truncate_one (b : C(I,ℂ)) (u v : I) : truncate b u v 1=b v := by change b (travel u v 1)=_;rw [travel_one]

theorem truncate_left_proper {D : Set ℂ} {b : C(I,ℂ)} (hb : HorizontalProper D b) {u : I} (hu0 : 0<u) (hu1 : u<1) : LeftProper D (truncate b 0 u) := by
  refine ⟨by rw [truncate_zero];exact hb.1,fun t ht=>?_⟩
  change b (travel 0 u t)∉D
  apply hb.2.2
  · exact ne_of_gt (travel_gt hu0 ht)
  · exact ne_of_lt ((travel_bounds hu0.le).2.trans_lt hu1)

theorem truncate_middle_outside {D : Set ℂ} {b : C(I,ℂ)} (hb : HorizontalProper D b) {u v : I}
    (hu0 : 0<u) (huv : u≤v) (hv1 : v<1) : ∀ t,truncate b u v t∉D := by
  intro t
  change b (travel u v t)∉D
  exact hb.2.2 _ (ne_of_gt (hu0.trans_le (travel_bounds huv).1)) (ne_of_lt ((travel_bounds huv).2.trans_lt hv1))

theorem truncate_right_proper {D : Set ℂ} {b : C(I,ℂ)} (hb : HorizontalProper D b) {v : I} (hv0 : 0<v) (hv1 : v<1) : RightProper D (truncate b v 1) := by
  refine ⟨by rw [truncate_one];exact hb.2.1,fun t ht=>?_⟩
  change b (travel v 1 t)∉D
  exact hb.2.2 _ (ne_of_gt (hv0.trans_le (travel_bounds hv1.le).1)) (ne_of_lt (travel_lt hv1 ht))

def timeFamily (a b : I) : C(I×I,I) := constantFamily ⟨travel a b,travel_cont_time a b⟩

def splitFamily (u v : I) : C(I×I,I) :=
  let L := glueTime (timeFamily 0 u) (timeFamily u v) (fun _=>(travel_one 0 u).trans (travel_zero u v).symm)
  glueTime L (timeFamily v 1) (fun s=>(glueTime_one _ _ _ s).trans ((travel_one u v).trans (travel_zero v 1).symm))

def splitTime (u v : I) : C(I,I) := (splitFamily u v).comp ⟨fun t=>(0,t),continuous_const.prodMk continuous_id⟩

theorem splitTime_left (u v t : I) (ht : (t:ℝ)≤1/2) (ht' : (firstHalf t:ℝ)≤1/2) :
    splitTime u v t=travel 0 u (firstHalf (firstHalf t)) := by
  change splitFamily u v (0,t)=_
  unfold splitFamily
  rw [glueTime_left _ _ _ ht,glueTime_left (timeFamily 0 u) (timeFamily u v) (fun _=>(travel_one 0 u).trans (travel_zero u v).symm) ht']
  rfl

theorem splitTime_middle (u v t : I) (ht : (t:ℝ)≤1/2) (ht' : 1/2≤(firstHalf t:ℝ)) :
    splitTime u v t=travel u v (secondHalf (firstHalf t)) := by
  change splitFamily u v (0,t)=_
  unfold splitFamily
  rw [glueTime_left _ _ _ ht,glueTime_right (timeFamily 0 u) (timeFamily u v) (fun _=>(travel_one 0 u).trans (travel_zero u v).symm) ht']
  rfl

theorem splitTime_right (u v t : I) (ht : 1/2≤(t:ℝ)) : splitTime u v t=travel v 1 (secondHalf t) := by
  change splitFamily u v (0,t)=_
  unfold splitFamily
  rw [glueTime_right _ _ _ ht]
  rfl

theorem splitTime_zero (u v : I) : splitTime u v 0=0 := by
  rw [splitTime_left u v 0 (by norm_num) (by rw [first_zero];norm_num),first_zero,first_zero,travel_zero]

theorem splitTime_one (u v : I) : splitTime u v 1=1 := by
  rw [splitTime_right u v 1 (by norm_num),second_one,travel_one]

theorem splitTime_interior {u v t : I} (hu0 : 0<u) (huv : u≤v) (hv1 : v<1) (ht0 : t≠0) (ht1 : t≠1) :
    0<splitTime u v t∧splitTime u v t<1 := by
  rcases le_total (t:ℝ) (1/2) with h|h
  · rcases le_total (firstHalf t:ℝ) (1/2) with h'|h'
    · rw [splitTime_left u v t h h']
      exact ⟨travel_gt hu0 (first_nonzero (first_nonzero ht0)),(travel_bounds hu0.le).2.trans_lt (huv.trans_lt hv1)⟩
    · rw [splitTime_middle u v t h h']
      exact ⟨hu0.trans_le (travel_bounds huv).1,(travel_bounds huv).2.trans_lt hv1⟩
  · rw [splitTime_right u v t h]
    exact ⟨(hu0.trans_le huv).trans_le (travel_bounds hv1.le).1,travel_lt hv1 (second_notone ht1)⟩

theorem assemble_truncates_eq (b : C(I,ℂ)) (u v : I) :
    assemble (truncate b 0 u) (truncate b u v) (truncate b v 1)
      ((truncate_one b 0 u).trans (truncate_zero b u v).symm)
      ((truncate_one b u v).trans (truncate_zero b v 1).symm) = b.comp (splitTime u v) := by
  ext t
  let L := constantFamily (truncate b 0 u)
  let M := constantFamily (truncate b u v)
  let R := constantFamily (truncate b v 1)
  have hLM (s : I) : L (s,1)=M (s,0) := (truncate_one b 0 u).trans (truncate_zero b u v).symm
  have hMR (s : I) : M (s,1)=R (s,0) := (truncate_one b u v).trans (truncate_zero b v 1).symm
  change glueThree L M R hLM hMR (0,t)=b (splitTime u v t)
  rcases le_total (t:ℝ) (1/2) with h|h
  · rcases le_total (firstHalf t:ℝ) (1/2) with h'|h'
    · unfold glueThree
      rw [glueTime_left _ _ _ h,glueTime_left L M hLM h',splitTime_left _ _ _ h h'];rfl
    · unfold glueThree
      rw [glueTime_left _ _ _ h,glueTime_right L M hLM h',splitTime_middle _ _ _ h h'];rfl
  · unfold glueThree
    rw [glueTime_right _ _ _ h,splitTime_right _ _ _ h];rfl

/-- The original path is properly homotopic to the assembled three
truncations for any strictly interior truncation parameters. -/
theorem original_to_truncates {D : Set ℂ} {b : C(I,ℂ)} (hb : HorizontalProper D b)
    {u v : I} (hu0 : 0<u) (huv : u≤v) (hv1 : v<1) :
    HorizontalHomotopic D b (assemble (truncate b 0 u) (truncate b u v) (truncate b v 1)
      ((truncate_one b 0 u).trans (truncate_zero b u v).symm)
      ((truncate_one b u v).trans (truncate_zero b v 1).symm)) := by
  rw [assemble_truncates_eq]
  let f : I×I→I := fun z=>travel z.2 (splitTime u v z.2) z.1
  have hf : Continuous f := travel_cont.comp (continuous_snd.prodMk (((splitTime u v).continuous.comp continuous_snd).prodMk continuous_fst))
  let H : C(I×I,ℂ) := b.comp ⟨f,hf⟩
  refine ⟨H,fun t=>?_,fun t=>?_,fun s=>?_⟩
  · change b (travel t (splitTime u v t) 0)=b t;rw [travel_zero]
  · change b (travel t (splitTime u v t) 1)=b (splitTime u v t);rw [travel_one]
  · refine ⟨?_,?_,fun t ht0 ht1=>?_⟩
    · change b (travel 0 (splitTime u v 0) s)∈D
      rw [splitTime_zero]
      have he : travel 0 0 s=0 := Subtype.ext (by simp [travel])
      rw [he];exact hb.1
    · change b (travel 1 (splitTime u v 1) s)∈D
      rw [splitTime_one]
      have he : travel 1 1 s=1 := Subtype.ext (by simp [travel])
      rw [he];exact hb.2.1
    · change b (travel t (splitTime u v t) s)∉D
      obtain ⟨hLow,hHigh⟩ := splitTime_interior hu0 huv hv1 ht0 ht1
      have htL : 0<t := lt_of_le_of_ne (show 0≤t from t.property.1) ht0.symm
      have htH : t<1 := lt_of_le_of_ne (show t≤1 from t.property.2) ht1
      rcases le_total t (splitTime u v t) with he|he
      · exact hb.2.2 _ (ne_of_gt (htL.trans_le (travel_bounds he).1)) (ne_of_lt ((travel_bounds he).2.trans_lt hHigh))
      · have hrev : travel t (splitTime u v t) s=travel (splitTime u v t) t (GeneralMultibrot.PrimitiveCollarMiddleHomotopy.reverse s) := by
          apply Subtype.ext;unfold travel GeneralMultibrot.PrimitiveCollarMiddleHomotopy.reverse;dsimp;ring
        rw [hrev]
        exact hb.2.2 _ (ne_of_gt (hLow.trans_le (travel_bounds he).1)) (ne_of_lt ((travel_bounds he).2.trans_lt htH))

/-- Actual complete same-end homotopy for arbitrary original proper paths.
They need only be truncated in their genuine collar neighborhoods, and
there must be paths between the corresponding lifted middle endpoints
whose projections stay in those physical collars. -/
theorem actual_same_end_original {D C₀ C₁ N₀ N₁ : Set ℂ}
    (A₀ : PhysicalLowerCollar C₀ D N₀) (A₁ : PhysicalLowerCollar C₁ D N₁)
    (P : ℂ→↥(Dᶜ)) (hP : Continuous P) {b b' : C(I,ℂ)}
    (hb : HorizontalProper D b) (hb' : HorizontalProper D b')
    {u v u' v' : I} (hu0 : 0<u) (huv : u≤v) (hv1 : v<1)
    (hu0' : 0<u') (huv' : u'≤v') (hv1' : v'<1)
    (hLN : ∀ t,truncate b 0 u t∈N₀) (hRN : ∀ t,truncate b v 1 t∈N₁)
    (hLN' : ∀ t,truncate b' 0 u' t∈N₀) (hRN' : ∀ t,truncate b' v' 1 t∈N₁)
    (a a' p q : C(I,ℂ)) (ha : ∀ t,(P (a t):ℂ)=truncate b u v t) (ha' : ∀ t,(P (a' t):ℂ)=truncate b' u' v' t)
    (hp0 : p 0=a 0) (hp1 : p 1=a' 0) (hq0 : q 0=a 1) (hq1 : q 1=a' 1)
    (hpN : ∀ s,(P (p s):ℂ)∈N₀) (hqN : ∀ s,(P (q s):ℂ)∈N₁) :
    HorizontalHomotopic D b b' := by
  have hFirst := original_to_truncates hb hu0 huv hv1
  have hLast := original_to_truncates hb' hu0' huv' hv1'
  have hMid := actual_same_end_homotopy A₀ A₁ P hP
    (truncate b 0 u) (truncate b u v) (truncate b v 1)
    (truncate b' 0 u') (truncate b' u' v') (truncate b' v' 1)
    ((truncate_one b 0 u).trans (truncate_zero b u v).symm) ((truncate_one b u v).trans (truncate_zero b v 1).symm)
    ((truncate_one b' 0 u').trans (truncate_zero b' u' v').symm) ((truncate_one b' u' v').trans (truncate_zero b' v' 1).symm)
    (truncate_left_proper hb hu0 (huv.trans_lt hv1)) (truncate_right_proper hb (hu0.trans_le huv) hv1)
    (truncate_left_proper hb' hu0' (huv'.trans_lt hv1')) (truncate_right_proper hb' (hu0'.trans_le huv') hv1')
    hLN hRN hLN' hRN' a a' p q ha ha' hp0 hp1 hq0 hq1 hpN hqN
  exact horizontal_trans (horizontal_trans hFirst hMid) (horizontal_symm hLast)

end
end GeneralMultibrot.PrimitiveSplitHorizontal
