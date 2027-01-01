/-
SPDX-License-Identifier: Apache-2.0
Matching actual lifted collar ends give proper horizontal homotopy.
The proof first slides both true collar prefixes to radial paths, fills
the middle in the universal plane with prescribed end tracks, and reverses
the final collar slides. No abstract homotopy classification is assumed.
-/
module
public import GeneralMultibrot.PrimitiveCollarMiddleHomotopy

@[expose] public section
open Set Filter Topology Metric Function
open scoped Classical
open GeneralMultibrot.PrimitiveExteriorAccess GeneralMultibrot.PrimitiveHorizontalRetraction
open GeneralMultibrot.PrimitiveHomotopyLiftEnds GeneralMultibrot.PrimitiveHorizontalGluing
open GeneralMultibrot.PrimitiveCollarMiddleHomotopy

namespace GeneralMultibrot.PrimitiveSameEndHomotopy
noncomputable section
set_option maxHeartbeats 5000000

abbrev I := unitInterval

def slice (K : C(I×I,ℂ)) (s : I) : C(I,ℂ) := K.comp ⟨fun t=>(s,t),continuous_const.prodMk continuous_id⟩

def assemble (l m r : C(I,ℂ)) (hLM : l 1=m 0) (hMR : m 1=r 0) : C(I,ℂ) :=
  slice (glueThree (constantFamily l) (constantFamily m) (constantFamily r) (fun _=>hLM) (fun _=>hMR)) 0

theorem glueTime_slice_congr {L M L' M' : C(I×I,ℂ)}
    (hLM : ∀ s,L (s,1)=M (s,0)) (hLM' : ∀ s,L' (s,1)=M' (s,0)) {s u : I}
    (hL : ∀ t,L (s,t)=L' (u,t)) (hM : ∀ t,M (s,t)=M' (u,t)) (t : I) :
    glueTime L M hLM (s,t)=glueTime L' M' hLM' (u,t) := by
  rcases le_total (t:ℝ) (1/2) with h|h
  · rw [glueTime_left L M hLM h,glueTime_left L' M' hLM' h,hL]
  · rw [glueTime_right L M hLM h,glueTime_right L' M' hLM' h,hM]

theorem glueThree_slice_congr {L M R L' M' R' : C(I×I,ℂ)}
    (hLM : ∀ s,L (s,1)=M (s,0)) (hMR : ∀ s,M (s,1)=R (s,0))
    (hLM' : ∀ s,L' (s,1)=M' (s,0)) (hMR' : ∀ s,M' (s,1)=R' (s,0)) {s u : I}
    (hL : ∀ t,L (s,t)=L' (u,t)) (hM : ∀ t,M (s,t)=M' (u,t)) (hR : ∀ t,R (s,t)=R' (u,t)) (t : I) :
    glueThree L M R hLM hMR (s,t)=glueThree L' M' R' hLM' hMR' (u,t) :=
  glueTime_slice_congr _ _ (glueTime_slice_congr hLM hLM' hL hM) hR _

/-- A physical three-piece path assembles to a proper horizontal path. -/
theorem assemble_proper {D : Set ℂ} {l m r : C(I,ℂ)} (hLM : l 1=m 0) (hMR : m 1=r 0)
    (hl : LeftProper D l) (hm : ∀ t,m t∉D) (hr : RightProper D r) :
    HorizontalProper D (assemble l m r hLM hMR) :=
  glueThree_proper (constantFamily l) (constantFamily m) (constantFamily r) (fun _=>hLM) (fun _=>hMR) (fun _=>hl) (fun _=>hm) (fun _=>hr) 0

/-- Matching the three individual boundary families gives an actual
horizontal homotopy of their assembled physical paths. -/
theorem assemble_homotopy {D : Set ℂ} {l m r l' m' r' : C(I,ℂ)}
    (hLM : l 1=m 0) (hMR : m 1=r 0) (hLM' : l' 1=m' 0) (hMR' : m' 1=r' 0)
    (L M R : C(I×I,ℂ)) (hJL : ∀ s,L (s,1)=M (s,0)) (hJR : ∀ s,M (s,1)=R (s,0))
    (hL : ∀ s,LeftProper D (fun t=>L (s,t))) (hM : ∀ s t,M (s,t)∉D) (hR : ∀ s,RightProper D (fun t=>R (s,t)))
    (hL0 : ∀ t,L (0,t)=l t) (hM0 : ∀ t,M (0,t)=m t) (hR0 : ∀ t,R (0,t)=r t)
    (hL1 : ∀ t,L (1,t)=l' t) (hM1 : ∀ t,M (1,t)=m' t) (hR1 : ∀ t,R (1,t)=r' t) :
    HorizontalHomotopic D (assemble l m r hLM hMR) (assemble l' m' r' hLM' hMR') := by
  let G := glueThree L M R hJL hJR
  refine ⟨G,fun t=>?_,fun t=>?_,glueThree_proper _ _ _ _ _ hL hM hR⟩
  · exact glueThree_slice_congr hJL hJR (fun _=>hLM) (fun _=>hMR) hL0 hM0 hR0 t
  · exact glueThree_slice_congr hJL hJR (fun _=>hLM') (fun _=>hMR') hL1 hM1 hR1 t

def radialPath {C D N : Set ℂ} (A : PhysicalLowerCollar C D N) (z : N) : C(I,ℂ) :=
  ⟨radialPoint A z,(radialPoint_cont A).comp (continuous_const.prodMk continuous_id)⟩

theorem radialPath_end {C D N : Set ℂ} (A : PhysicalLowerCollar C D N) (z : N) : radialPath A z 1=z.val := radialPoint_one A z

/-- Both ends of an assembled proper path can be slid in their genuine
physical disk collars to radial endpoints while its middle is unchanged. -/
theorem assemble_radialize {D C₀ C₁ N₀ N₁ : Set ℂ}
    (A₀ : PhysicalLowerCollar C₀ D N₀) (A₁ : PhysicalLowerCollar C₁ D N₁)
    (l m r : C(I,ℂ)) (hLM : l 1=m 0) (hMR : m 1=r 0)
    (hl : LeftProper D l) (hm : ∀ t,m t∉D) (hr : RightProper D r)
    (hLN : ∀ t,l t∈N₀) (hRN : ∀ t,r t∈N₁) :
    HorizontalHomotopic D (assemble l m r hLM hMR)
      (assemble (radialPath A₀ ⟨l 1,hLN 1⟩) m (reversePath (radialPath A₁ ⟨r 0,hRN 0⟩))
        ((radialPath_end A₀ _).trans hLM) (by change m 1=radialPath A₁ _ (reverse 0);rw [reverse_zero,radialPath_end];exact hMR)) := by
  obtain ⟨L,hL0,hL1,hLE,hL⟩ := actual_collar_prefix_slide A₀ l hl hLN
  obtain ⟨G,hG0,hG1,hGE,hG⟩ := actual_collar_prefix_slide A₁ (reversePath r) (reverseRight_left r hr)
    (fun t=>hRN (reverse t))
  let R := reverseTime G
  let M := constantFamily m
  have hJL (s : I) : L (s,1)=M (s,0) := (hLE s).trans hLM
  have hJR (s : I) : M (s,1)=R (s,0) := by
    change m 1=G (s,reverse 0)
    rw [reverse_zero,hGE]
    change m 1=r (reverse 1)
    rw [reverse_one];exact hMR
  have hR0 (t : I) : R (0,t)=r t := by
    change G (0,reverse t)=r t
    rw [hG0]
    change r (reverse (reverse t))=r t
    rw [reverse_reverse]
  have hR1 (t : I) : R (1,t)=reversePath (radialPath A₁ ⟨r 0,hRN 0⟩) t := by
    change G (1,reverse t)=radialPoint A₁ ⟨r 0,hRN 0⟩ (reverse t)
    rw [hG1]
    have he : (⟨reversePath r 1,hRN (reverse 1)⟩ : N₁)=⟨r 0,hRN 0⟩ := by
      apply Subtype.ext
      change r (reverse 1)=r 0
      rw [reverse_one]
    rw [he]
  exact assemble_homotopy hLM hMR _ _ L M R hJL hJR hL (fun _ t=>hm t) (reverseLeft_right hG)
    hL0 (fun _=>rfl) hR0 hL1 (fun _=>rfl) hR1

/-- Two actual middle lifts with continuously joined corresponding ends
inside the same physical collars yield proper horizontal homotopy of the
full paths, retaining both true disk endpoints at all homotopy times. -/
theorem actual_same_end_homotopy {D C₀ C₁ N₀ N₁ : Set ℂ}
    (A₀ : PhysicalLowerCollar C₀ D N₀) (A₁ : PhysicalLowerCollar C₁ D N₁)
    (P : ℂ→↥(Dᶜ)) (hP : Continuous P)
    (l m r l' m' r' : C(I,ℂ)) (hLM : l 1=m 0) (hMR : m 1=r 0)
    (hLM' : l' 1=m' 0) (hMR' : m' 1=r' 0)
    (hl : LeftProper D l) (hr : RightProper D r) (hl' : LeftProper D l') (hr' : RightProper D r')
    (hLN : ∀ t,l t∈N₀) (hRN : ∀ t,r t∈N₁) (hLN' : ∀ t,l' t∈N₀) (hRN' : ∀ t,r' t∈N₁)
    (a b p q : C(I,ℂ)) (ha : ∀ t,(P (a t):ℂ)=m t) (hb : ∀ t,(P (b t):ℂ)=m' t)
    (hp0 : p 0=a 0) (hp1 : p 1=b 0) (hq0 : q 0=a 1) (hq1 : q 1=b 1)
    (hpN : ∀ s,(P (p s):ℂ)∈N₀) (hqN : ∀ s,(P (q s):ℂ)∈N₁) :
    HorizontalHomotopic D (assemble l m r hLM hMR) (assemble l' m' r' hLM' hMR') := by
  have hm : ∀ t,m t∉D := fun t=>ha t ▸ (P (a t)).property
  have hm' : ∀ t,m' t∉D := fun t=>hb t ▸ (P (b t)).property
  have hFirst := assemble_radialize A₀ A₁ l m r hLM hMR hl hm hr hLN hRN
  have hLast := assemble_radialize A₀ A₁ l' m' r' hLM' hMR' hl' hm' hr' hLN' hRN'
  let π : C(ℂ,ℂ) := ⟨fun z=>(P z:ℂ),continuous_subtype_val.comp hP⟩
  let L := radialFamily A₀ (π.comp p) hpN
  let R := reverseTime (radialFamily A₁ (π.comp q) hqN)
  let M := π.comp (middleFill a b p q)
  have hJL (s : I) : L (s,1)=M (s,0) := by
    change (radialFamily A₀ (π.comp p) hpN) (s,1)=π (middleFill a b p q (s,0))
    rw [radialFamily_one,middleFill_left];rfl
  have hJR (s : I) : M (s,1)=R (s,0) := by
    change π (middleFill a b p q (s,1))=radialFamily A₁ (π.comp q) hqN (s,reverse 0)
    rw [middleFill_right,reverse_zero,radialFamily_one];rfl
  have hL : ∀ s,LeftProper D (fun t=>L (s,t)) := radialFamily_proper A₀ (π.comp p) hpN (fun s=>(P (p s)).property)
  have hR : ∀ s,RightProper D (fun t=>R (s,t)) := reverseLeft_right (radialFamily_proper A₁ (π.comp q) hqN fun s=>(P (q s)).property)
  have hM : ∀ s t,M (s,t)∉D := fun s t=>(P (middleFill a b p q (s,t))).property
  have hp0' : (⟨(P (p 0):ℂ),hpN 0⟩:N₀)=⟨l 1,hLN 1⟩ := Subtype.ext (by change (P (p 0):ℂ)=l 1;rw [hp0,ha,←hLM])
  have hp1' : (⟨(P (p 1):ℂ),hpN 1⟩:N₀)=⟨l' 1,hLN' 1⟩ := Subtype.ext (by change (P (p 1):ℂ)=l' 1;rw [hp1,hb,←hLM'])
  have hq0' : (⟨(P (q 0):ℂ),hqN 0⟩:N₁)=⟨r 0,hRN 0⟩ := Subtype.ext (by change (P (q 0):ℂ)=r 0;rw [hq0,ha,hMR])
  have hq1' : (⟨(P (q 1):ℂ),hqN 1⟩:N₁)=⟨r' 0,hRN' 0⟩ := Subtype.ext (by change (P (q 1):ℂ)=r' 0;rw [hq1,hb,hMR'])
  have hMid : HorizontalHomotopic D
      (assemble (radialPath A₀ ⟨l 1,hLN 1⟩) m (reversePath (radialPath A₁ ⟨r 0,hRN 0⟩))
        ((radialPath_end A₀ _).trans hLM) (by change m 1=radialPath A₁ _ (reverse 0);rw [reverse_zero,radialPath_end];exact hMR))
      (assemble (radialPath A₀ ⟨l' 1,hLN' 1⟩) m' (reversePath (radialPath A₁ ⟨r' 0,hRN' 0⟩))
        ((radialPath_end A₀ _).trans hLM') (by change m' 1=radialPath A₁ _ (reverse 0);rw [reverse_zero,radialPath_end];exact hMR')) := by
    refine assemble_homotopy _ _ _ _ L M R hJL hJR hL hM hR (fun t=>?_) (fun t=>?_) (fun t=>?_) (fun t=>?_) (fun t=>?_) (fun t=>?_)
    · change radialPoint A₀ ⟨(P (p 0):ℂ),hpN 0⟩ t=radialPoint A₀ ⟨l 1,hLN 1⟩ t;rw [hp0']
    · change (P (middleFill a b p q (0,t)):ℂ)=m t;rw [middleFill_zero a b p q hp0 hq0,ha]
    · change radialPoint A₁ ⟨(P (q 0):ℂ),hqN 0⟩ (reverse t)=radialPoint A₁ ⟨r 0,hRN 0⟩ (reverse t);rw [hq0']
    · change radialPoint A₀ ⟨(P (p 1):ℂ),hpN 1⟩ t=radialPoint A₀ ⟨l' 1,hLN' 1⟩ t;rw [hp1']
    · change (P (middleFill a b p q (1,t)):ℂ)=m' t;rw [middleFill_one a b p q hp1 hq1,hb]
    · change radialPoint A₁ ⟨(P (q 1):ℂ),hqN 1⟩ (reverse t)=radialPoint A₁ ⟨r' 0,hRN' 0⟩ (reverse t);rw [hq1']
  exact horizontal_trans (horizontal_trans hFirst hMid) (horizontal_symm hLast)

end
end GeneralMultibrot.PrimitiveSameEndHomotopy
