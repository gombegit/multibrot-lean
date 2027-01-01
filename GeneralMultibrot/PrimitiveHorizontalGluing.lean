/-
SPDX-License-Identifier: Apache-2.0
Continuous actual horizontal homotopy operations with moving endpoints
on physical marked disks. Three pieces (lower collar, compact middle,
upper collar) glue with exact matching endpoints, with interior avoidance
proved even at the seams.
-/
module
public import GeneralMultibrot.PrimitiveHomotopyLiftEnds

@[expose] public section
open Set Filter Topology Metric Function
open scoped Classical
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveHorizontalRetraction
open GeneralMultibrot.PrimitiveHomotopyLiftEnds

namespace GeneralMultibrot.PrimitiveHorizontalGluing
noncomputable section
set_option maxHeartbeats 5000000

abbrev I := unitInterval

theorem first_zero : firstHalf 0=0 := Subtype.ext (by norm_num [firstHalf])
theorem second_one : secondHalf 1=1 := Subtype.ext (by norm_num [secondHalf])

theorem first_nonzero {t : I} (ht : t≠0) : firstHalf t≠0 := by
  intro h
  have hv : (firstHalf t:ℝ)=0 := congrArg Subtype.val h
  have htp : 0<(t:ℝ) := lt_of_le_of_ne t.property.1 (fun he=>ht (Subtype.ext he.symm))
  exact (ne_of_gt (lt_min (mul_pos (by norm_num) htp) zero_lt_one)) hv

theorem second_notone {t : I} (ht : t≠1) : secondHalf t≠1 := by
  intro h
  have hv : (secondHalf t:ℝ)=1 := congrArg Subtype.val h
  have htl : (t:ℝ)<1 := lt_of_le_of_ne t.property.2 (fun he=>ht (Subtype.ext he))
  exact (ne_of_lt (max_lt (show 2*(t:ℝ)-1<1 by linarith) zero_lt_one)) hv

def constantFamily {X : Type*} [TopologicalSpace X] (b : C(I,X)) : C(I×I,X) :=
  b.comp ⟨Prod.snd,continuous_snd⟩

def swapFamily {X : Type*} [TopologicalSpace X] (K : C(I×I,X)) : C(I×I,X) :=
  K.comp ⟨Prod.swap,continuous_swap⟩

/-- Glue two moving path families in their path-time variable. -/
def glueTime {X : Type*} [TopologicalSpace X] (L R : C(I×I,X))
    (hJoin : ∀ s,L (s,1)=R (s,0)) : C(I×I,X) :=
  ⟨fun z=>if (z.2:ℝ)≤1/2 then L (z.1,firstHalf z.2) else R (z.1,secondHalf z.2),
    Continuous.if_le
      (L.continuous.comp (continuous_fst.prodMk (continuous_firstHalf.comp continuous_snd)))
      (R.continuous.comp (continuous_fst.prodMk (continuous_secondHalf.comp continuous_snd)))
      (continuous_subtype_val.comp continuous_snd) continuous_const
      (fun z hz=>by rw [firstHalf_mid hz,secondHalf_mid hz,hJoin])⟩

theorem glueTime_left {X : Type*} [TopologicalSpace X] (L R : C(I×I,X))
    (hJoin : ∀ s,L (s,1)=R (s,0)) {s t : I} (ht : (t:ℝ)≤1/2) :
    glueTime L R hJoin (s,t)=L (s,firstHalf t) := by
  change (if (t:ℝ)≤1/2 then L (s,firstHalf t) else R (s,secondHalf t))=_
  rw [if_pos ht]

theorem glueTime_right {X : Type*} [TopologicalSpace X] (L R : C(I×I,X))
    (hJoin : ∀ s,L (s,1)=R (s,0)) {s t : I} (ht : 1/2≤(t:ℝ)) :
    glueTime L R hJoin (s,t)=R (s,secondHalf t) := by
  rcases eq_or_lt_of_le ht with he|hl
  · rw [glueTime_left L R hJoin he.symm.le,firstHalf_mid he.symm,secondHalf_mid he.symm,hJoin]
  · change (if (t:ℝ)≤1/2 then L (s,firstHalf t) else R (s,secondHalf t))=_
    rw [if_neg (not_le_of_gt hl)]

theorem glueTime_zero {X : Type*} [TopologicalSpace X] (L R : C(I×I,X))
    (hJoin : ∀ s,L (s,1)=R (s,0)) (s : I) : glueTime L R hJoin (s,0)=L (s,0) := by
  rw [glueTime_left L R hJoin (by norm_num),first_zero]

theorem glueTime_one {X : Type*} [TopologicalSpace X] (L R : C(I×I,X))
    (hJoin : ∀ s,L (s,1)=R (s,0)) (s : I) : glueTime L R hJoin (s,1)=R (s,1) := by
  rw [glueTime_right L R hJoin (by norm_num),second_one]

/-- Concatenate homotopies in their homotopy parameter, retaining their
entire slice-wise properties and allowing physical endpoint sliding. -/
def glueParam {X : Type*} [TopologicalSpace X] (L R : C(I×I,X))
    (hJoin : ∀ t,L (1,t)=R (0,t)) : C(I×I,X) :=
  swapFamily (glueTime (swapFamily L) (swapFamily R) hJoin)

theorem glueParam_left {X : Type*} [TopologicalSpace X] (L R : C(I×I,X))
    (hJoin : ∀ t,L (1,t)=R (0,t)) {s t : I} (hs : (s:ℝ)≤1/2) :
    glueParam L R hJoin (s,t)=L (firstHalf s,t) := glueTime_left (swapFamily L) (swapFamily R) hJoin hs

theorem glueParam_right {X : Type*} [TopologicalSpace X] (L R : C(I×I,X))
    (hJoin : ∀ t,L (1,t)=R (0,t)) {s t : I} (hs : 1/2≤(s:ℝ)) :
    glueParam L R hJoin (s,t)=R (secondHalf s,t) := glueTime_right (swapFamily L) (swapFamily R) hJoin hs

theorem glueParam_zero {X : Type*} [TopologicalSpace X] (L R : C(I×I,X))
    (hJoin : ∀ t,L (1,t)=R (0,t)) (t : I) : glueParam L R hJoin (0,t)=L (0,t) := by
  rw [glueParam_left L R hJoin (by norm_num),first_zero]

theorem glueParam_one {X : Type*} [TopologicalSpace X] (L R : C(I×I,X))
    (hJoin : ∀ t,L (1,t)=R (0,t)) (t : I) : glueParam L R hJoin (1,t)=R (1,t) := by
  rw [glueParam_right L R hJoin (by norm_num),second_one]

theorem horizontal_refl {D : Set ℂ} {b : C(I,ℂ)} (hb : HorizontalProper D b) : HorizontalHomotopic D b b :=
  ⟨constantFamily b,fun _=>rfl,fun _=>rfl,fun _=>hb⟩

theorem horizontal_symm {D : Set ℂ} {b b' : C(I,ℂ)} (h : HorizontalHomotopic D b b') : HorizontalHomotopic D b' b := by
  obtain ⟨K,h0,h1,hK⟩ := h
  let rev : I→I := fun s=>⟨1-(s:ℝ),sub_nonneg.2 s.property.2,sub_le_self _ s.property.1⟩
  have hRev : Continuous rev := (continuous_const.sub continuous_subtype_val).subtype_mk _
  let G : C(I×I,ℂ) := K.comp ⟨fun z=>(rev z.1,z.2),(hRev.comp continuous_fst).prodMk continuous_snd⟩
  have h0' : rev 0=1 := Subtype.ext (by norm_num [rev])
  have h1' : rev 1=0 := Subtype.ext (by norm_num [rev])
  refine ⟨G,fun t=>?_,fun t=>?_,fun s=>hK (rev s)⟩
  · change K (rev 0,t)=b' t;rw [h0',h1]
  · change K (rev 1,t)=b t;rw [h1',h0]

theorem horizontal_trans {D : Set ℂ} {a b c : C(I,ℂ)}
    (h₁ : HorizontalHomotopic D a b) (h₂ : HorizontalHomotopic D b c) : HorizontalHomotopic D a c := by
  obtain ⟨L,hL0,hL1,hL⟩ := h₁
  obtain ⟨R,hR0,hR1,hR⟩ := h₂
  have hJoin (t : I) : L (1,t)=R (0,t) := (hL1 t).trans (hR0 t).symm
  let G := glueParam L R hJoin
  refine ⟨G,fun t=>(glueParam_zero L R hJoin t).trans (hL0 t),
    fun t=>(glueParam_one L R hJoin t).trans (hR1 t),?_⟩
  intro s
  rcases le_total (s:ℝ) (1/2) with hs|hs
  · have he : (fun t : I=>G (s,t))=(fun t=>L (firstHalf s,t)) := funext fun t=>glueParam_left L R hJoin hs
    rw [he];exact hL _
  · have he : (fun t : I=>G (s,t))=(fun t=>R (secondHalf s,t)) := funext fun t=>glueParam_right L R hJoin hs
    rw [he];exact hR _

/-- The low collar segment starts on the disk and is otherwise exterior. -/
def LeftProper (D : Set ℂ) (b : I→ℂ) : Prop := b 0∈D ∧ ∀ t,t≠0→b t∉D

/-- The high collar segment is exterior until its final disk endpoint. -/
def RightProper (D : Set ℂ) (b : I→ℂ) : Prop := b 1∈D ∧ ∀ t,t≠1→b t∉D

theorem glue_left_middle {D : Set ℂ} (L M : C(I×I,ℂ)) (hLM : ∀ s,L (s,1)=M (s,0))
    (hL : ∀ s,LeftProper D (fun t=>L (s,t))) (hM : ∀ s t,M (s,t)∉D) :
    ∀ s,LeftProper D (fun t=>glueTime L M hLM (s,t)) := by
  intro s
  refine ⟨by change glueTime L M hLM (s,0)∈D;rw [glueTime_zero];exact (hL s).1,fun t ht=>?_⟩
  change glueTime L M hLM (s,t)∉D
  by_cases hs : (t:ℝ)≤1/2
  · rw [glueTime_left L M hLM hs];exact (hL s).2 _ (first_nonzero ht)
  · rw [glueTime_right L M hLM (le_of_not_ge hs)];exact hM _ _

theorem glue_left_right {D : Set ℂ} (L R : C(I×I,ℂ)) (hLR : ∀ s,L (s,1)=R (s,0))
    (hL : ∀ s,LeftProper D (fun t=>L (s,t))) (hR : ∀ s,RightProper D (fun t=>R (s,t))) :
    ∀ s,HorizontalProper D (fun t=>glueTime L R hLR (s,t)) := by
  intro s
  refine ⟨by change glueTime L R hLR (s,0)∈D;rw [glueTime_zero];exact (hL s).1,by change glueTime L R hLR (s,1)∈D;rw [glueTime_one];exact (hR s).1,fun t ht0 ht1=>?_⟩
  change glueTime L R hLR (s,t)∉D
  by_cases hs : (t:ℝ)≤1/2
  · rw [glueTime_left L R hLR hs];exact (hL s).2 _ (first_nonzero ht0)
  · rw [glueTime_right L R hLR (le_of_not_ge hs)];exact (hR s).2 _ (second_notone ht1)

/-- Three matched path families, with actual collar segments and an exterior
middle segment, combine to a true horizontal proper homotopy at every slice. -/
def glueThree (L M R : C(I×I,ℂ)) (hLM : ∀ s,L (s,1)=M (s,0)) (hMR : ∀ s,M (s,1)=R (s,0)) : C(I×I,ℂ) :=
  glueTime (glueTime L M hLM) R (fun s=>(glueTime_one L M hLM s).trans (hMR s))

theorem glueThree_proper {D : Set ℂ} (L M R : C(I×I,ℂ))
    (hLM : ∀ s,L (s,1)=M (s,0)) (hMR : ∀ s,M (s,1)=R (s,0))
    (hL : ∀ s,LeftProper D (fun t=>L (s,t))) (hM : ∀ s t,M (s,t)∉D)
    (hR : ∀ s,RightProper D (fun t=>R (s,t))) :
    ∀ s,HorizontalProper D (fun t=>glueThree L M R hLM hMR (s,t)) :=
  glue_left_right _ _ _ (glue_left_middle _ _ _ hL hM) hR

end
end GeneralMultibrot.PrimitiveHorizontalGluing
