/-
SPDX-License-Identifier: Apache-2.0
Physical time subdivision of a single actual marked leaf. A finite
ordered list of true crossings, with the intervening parameter pieces
inside the newly filled disks, yields the source Conc realization and
proper homotopy to the original leaf. No homotopy realization assumed.
-/
module
public import GeneralMultibrot.PrimitiveKahnSourceAlign

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.PrimitiveKahnSource
open scoped Classical
namespace GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
noncomputable section
set_option maxHeartbeats 5000000
local notation "I" => unitInterval

/-- The actual affine reparametrization of a path restriction. -/
def lerpParam (a b : I) : C(I,I) :=
  ⟨fun t=>⟨(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ),by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) a.2.1) (mul_nonneg t.2.1 b.2.1)
    · have h1 : (1-(t:ℝ))*(a:ℝ)≤1-(t:ℝ) := mul_le_of_le_one_right (by linarith [t.2.2]) a.2.2
      have h2 : (t:ℝ)*(b:ℝ)≤(t:ℝ) := mul_le_of_le_one_right t.2.1 b.2.2
      linarith⟩,
    (show Continuous (fun t:I=>(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)) from by fun_prop).subtype_mk _⟩
@[simp] theorem lerp_zero (a b : I) : lerpParam a b 0=a := by apply Subtype.ext;simp [lerpParam]
@[simp] theorem lerp_one (a b : I) : lerpParam a b 1=b := by apply Subtype.ext;simp [lerpParam]
theorem lerp_mem {a b : I} (hab : a≤b) (t : I) : lerpParam a b t∈Icc a b := by
  change (a:ℝ)≤(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)∧(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)≤(b:ℝ)
  have h : (a:ℝ)≤(b:ℝ) := hab
  constructor <;> nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 h),mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 h)]
theorem lerp_strict {a b : I} (hab : a<b) {t : I} (ht0 : t≠0) (ht1 : t≠1) : lerpParam a b t∈Ioo a b := by
  change (a:ℝ)<(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)∧(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)<(b:ℝ)
  have h : (a:ℝ)<(b:ℝ) := hab
  have h0 := lt_of_le_of_ne t.2.1 (fun e=>ht0 (Subtype.ext e.symm))
  have h1 := lt_of_le_of_ne t.2.2 (fun e=>ht1 (Subtype.ext e))
  constructor <;> nlinarith [mul_pos h0 (sub_pos.2 h),mul_pos (sub_pos.2 h1) (sub_pos.2 h)]

variable {X : Type*} [TopologicalSpace X]
def restrictPath (γ : C(I,X)) (a b : I) : C(I,X) := γ.comp (lerpParam a b)
@[simp] theorem restrict_zero (γ : C(I,X)) (a b : I) : restrictPath γ a b 0=γ a := by simp [restrictPath]
@[simp] theorem restrict_one (γ : C(I,X)) (a b : I) : restrictPath γ a b 1=γ b := by simp [restrictPath]

/-- Physically ordered true path restrictions. In the cons branch the
interval (a,s) is a retained crossing, [s,t] lies entirely in J, and
the remainder is a physically later subdivision. -/
inductive PhysicalCuts (γ : C(I,X)) (J F₁ : Set X) :
    I→ I→ List C(I,X)→ Prop
  | single (a b : I) (hab : a<b) (hp : Proper F₁ (restrictPath γ a b)) :
      PhysicalCuts γ J F₁ a b [restrictPath γ a b]
  | cons (a s t b : I) (has : a<s) (hst : s≤t) (htb : t<b)
      (hp : Proper F₁ (restrictPath γ a s)) (hj : MapsTo γ (Icc s t) J)
      (L : List C(I,X)) (hTail : PhysicalCuts γ J F₁ t b L) :
      PhysicalCuts γ J F₁ a b (restrictPath γ a s::L)

/-- The restrictions of a single physical leaf are concatenated, in
order, by a genuine real-parameter reparametrization. It preserves
both end values and takes interior parameters strictly between them. -/
theorem physical_cut_conc {γ : C(I,X)} {J F₁ : Set X} {a b : I}
    {L : List C(I,X)} (h : PhysicalCuts γ J F₁ a b L) :
    ∃ f : C(I,I),f 0=a∧f 1=b∧(∀ t,f t∈Icc a b)∧
      (∀ t,t≠0→ t≠1→ f t∈Ioo a b)∧Conc J L (γ.comp f) := by
  induction h with
  | single a b hab hp =>
    exact ⟨lerpParam a b,lerp_zero _ _,lerp_one _ _,lerp_mem hab.le,
      fun _ h0 h1=>lerp_strict hab h0 h1,Conc.single _⟩
  | cons a s t b has hst htb hp hj L hTail ih =>
    obtain ⟨f,hf0,hf1,hFm,hFs,hConc⟩:=ih
    let f1 := lerpParam a s
    let f2 := lerpParam s t
    have hm1 : f1 1=f2 0 := by simp [f1,f2]
    have hm2 : f2 1=f 0 := by simp [f2,hf0]
    let g := glue f1 f2 f hm1 hm2
    have hg0 : g 0=a := by rw [show g=glue f1 f2 f hm1 hm2 from rfl,glue_zero];simp [f1]
    have hg1 : g 1=b := by rw [show g=glue f1 f2 f hm1 hm2 from rfl,glue_one,hf1]
    have hGm : ∀ u,g u∈Icc a b := by
      intro u
      rcases glue_cases hm1 hm2 u with ⟨v,he,_⟩|⟨v,he⟩|⟨v,he,_⟩
      · rw [show g u=f1 v from he]
        have h := lerp_mem has.le v
        exact ⟨h.1,h.2.trans (hst.trans htb.le)⟩
      · rw [show g u=f2 v from he]
        have h := lerp_mem hst v
        exact ⟨has.le.trans h.1,h.2.trans htb.le⟩
      · rw [show g u=f v from he]
        exact ⟨(has.le.trans hst).trans (hFm v).1,(hFm v).2⟩
    have hGs : ∀ u,u≠0→ u≠1→ g u∈Ioo a b := by
      intro u hu0 hu1
      rcases glue_cases hm1 hm2 u with ⟨v,he,hv⟩|⟨v,he⟩|⟨v,he,hv⟩
      · rw [show g u=f1 v from he]
        have hup : f1 v<b := (lerp_mem has.le v).2.trans_lt (hst.trans_lt htb)
        by_cases hv1 : v=1
        · rw [hv1,show f1 1=s by simp [f1]]
          exact ⟨has,hst.trans_lt htb⟩
        · exact ⟨(lerp_strict has (hv hu0) hv1).1,hup⟩
      · rw [show g u=f2 v from he]
        exact ⟨has.trans_le (lerp_mem hst v).1,(lerp_mem hst v).2.trans_lt htb⟩
      · rw [show g u=f v from he]
        have hlo : a<f v := (has.trans_le hst).trans_le (hFm v).1
        by_cases hv0 : v=0
        · rw [hv0,hf0];exact ⟨has.trans_le hst,htb⟩
        · exact ⟨hlo,(hFs v hv0 (hv hu1)).2⟩
    have e1 : (γ.comp f1) 1=(γ.comp f2) 0 := congrArg γ hm1
    have e2 : (γ.comp f2) 1=(γ.comp f) 0 := congrArg γ hm2
    have he : γ.comp g=glue (γ.comp f1) (γ.comp f2) (γ.comp f) e1 e2 := by
      ext u
      change γ (g3 f1 f2 f _)=g3 (γ.comp f1) (γ.comp f2) (γ.comp f) _
      unfold g3
      split_ifs <;> rfl
    refine ⟨g,hg0,hg1,hGm,hGs,?_⟩
    rw [he]
    exact Conc.cons (γ.comp f1) (γ.comp f2) (γ.comp f) L e1 e2
      (fun u=>hj (lerp_mem hst u)) hConc

/-- Proper homotopy from a real monotone-end-preserving reparametrized
physical path to the original. In fact monotonicity is unnecessary:
the interpolation stays strictly inside at every interior parameter. -/
theorem proper_reparam {F : Set X} {γ : C(I,X)} (hγ : Proper F γ) (f : C(I,I))
    (hf0 : f 0=0) (hf1 : f 1=1)
    (hF : ∀ t,t≠0→ t≠1→ f t∈Ioo (0:I) 1) :
    Hom F (γ.comp f) γ := by
  let H : C(I×I,X) := γ.comp
    ⟨fun u=>lerpParam (f u.2) u.2 u.1,by
      apply Continuous.subtype_mk
      change Continuous (fun u:I×I=>
        (1-(u.1:ℝ))*(f u.2:ℝ)+(u.1:ℝ)*(u.2:ℝ))
      fun_prop⟩
  refine hom_iff.2 ⟨H,fun t=>?_,fun t=>?_,fun s=>?_⟩
  · change γ (lerpParam (f t) t 0)=γ (f t)
    rw [lerp_zero]
  · change γ (lerpParam (f t) t 1)=γ t
    rw [lerp_one]
  · have h0 : lerpParam (f 0) 0 s=0 := by rw [hf0];apply Subtype.ext;simp [lerpParam]
    have h1 : lerpParam (f 1) 1 s=1 := by rw [hf1];apply Subtype.ext;simp [lerpParam]
    refine ⟨?_,?_,fun t h0 h1=>?_⟩
    · change γ (lerpParam (f 0) 0 s)∈F
      rw [h0]
      exact hγ.1
    · change γ (lerpParam (f 1) 1 s)∈F
      rw [h1]
      exact hγ.2.1
    ·
      have ht0 : 0<(t:ℝ) := lt_of_le_of_ne t.2.1 (fun e=>h0 (Subtype.ext e.symm))
      have ht1 : (t:ℝ)<1 := lt_of_le_of_ne t.2.2 (fun e=>h1 (Subtype.ext e))
      have hu := hF t h0 h1
      have hu0 : 0<(f t:ℝ) := hu.1
      have hu1 : (f t:ℝ)<1 := hu.2
      have hm : 0<(lerpParam (f t) t s:ℝ)∧(lerpParam (f t) t s:ℝ)<1 := by
        change 0<(1-(s:ℝ))*(f t:ℝ)+(s:ℝ)*(t:ℝ)∧(1-(s:ℝ))*(f t:ℝ)+(s:ℝ)*(t:ℝ)<1
        rcases s.2.1.eq_or_lt with he|hs
        · simp [←he,hu0,hu1]
        · have a := mul_pos hs ht0
          have b := mul_pos hs (sub_pos.2 ht1)
          have c := mul_nonneg (sub_nonneg.2 s.2.2) hu0.le
          have d := mul_nonneg (sub_nonneg.2 s.2.2) (sub_nonneg.2 hu1.le)
          constructor <;> nlinarith
      exact hγ.2.2 _ (fun he=>hm.1.ne' (congrArg Subtype.val he)) (fun he=>hm.2.ne (congrArg Subtype.val he))

/-- This proves the exact Conc/Hom input of the retained-alignment
cut and whole fields from genuine finite physical restrictions. -/
theorem actual_physical_realization {F₀ F₁ J : Set X} {γ : C(I,X)}
    {L : List C(I,X)} (hγ : Proper F₀ γ) (h : PhysicalCuts γ J F₁ 0 1 L) :
    ∃ b,Conc J L b∧Hom F₀ b γ := by
  obtain ⟨f,h0,h1,_,hf,hConc⟩:=physical_cut_conc h
  exact ⟨γ.comp f,hConc,proper_reparam hγ f h0 h1 hf⟩

end
end GeneralMultibrot.PrimitivePhysicalSegmentDecomposition
