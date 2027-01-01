/- Exact correction of the two moving endpoint tracks of a finite
middle path homotopy. Only the given actual fixed-end track homotopies
are used; at parameter 0 and 1 the middle is the same physical path
with constant pauses at the two *interior* cutpoints. -/
module
public import GeneralMultibrot.PrimitiveKahnSourcePaths
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
open Set Topology Function
open GeneralMultibrot.PrimitiveKahnSource
namespace GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle
set_option maxHeartbeats 2200000
local notation "I₀"=>unitInterval

def revI(t:I₀):I₀:=⟨1-(t:ℝ),sub_nonneg.2 t.property.2,sub_le_self _ t.property.1⟩
theorem revI_cont:Continuous revI:=by apply Continuous.subtype_mk;fun_prop
@[simp] theorem revI_zero:revI 0=1:=by apply Subtype.ext;simp [revI]
@[simp] theorem revI_one:revI 1=0:=by apply Subtype.ext;simp [revI]

def constI(t:I₀):C(I₀,I₀):=ContinuousMap.const I₀ t
def pause:C(I₀,I₀):=glue (constI 0) (ContinuousMap.id I₀) (constI 1) rfl rfl
@[simp] lemma pause_zero:pause 0=0:=glue_zero _ _
@[simp] lemma pause_one:pause 1=1:=glue_one _ _

variable {Y:Set ℂ}
variable (A KL KR:C(I₀×I₀,ℂ))(hA:∀z,A z∈Y)(hKL:∀z,KL z∈Y)(hKR:∀z,KR z∈Y)
variable (hL:∀s:I₀,KL (0,s)=A (s,0))(hR:∀s:I₀,KR (0,s)=A (s,1))
variable (hLl:∀u:I₀,KL (u,0)=A (0,0))(hLr:∀u:I₀,KL (u,1)=A (1,0))
variable (hRl:∀u:I₀,KR (u,0)=A (0,1))(hRr:∀u:I₀,KR (u,1)=A (1,1))

def L:C(I₀×I₀,ℂ):=⟨fun z=>KL (revI z.2,z.1),
  KL.continuous.comp ((revI_cont.comp continuous_snd).prodMk continuous_fst)⟩
def R:C(I₀×I₀,ℂ):=⟨fun z=>KR (z.2,z.1),
  KR.continuous.comp (continuous_snd.prodMk continuous_fst)⟩

include hL in
lemma L_end(s:I₀):(L KL).curry s 1=A.curry s 0:=by
  change KL (revI 1,s)=A (s,0);rw [revI_one,hL]
include hR in
lemma R_start(s:I₀):A.curry s 1=(R KR).curry s 0:=(hR s).symm

/-- The exact corrected middle. Its endpoint curves are just the
prescribed low tracks, while its endpoint slices retain the given
original middle path. -/
def M:C(I₀×I₀,ℂ):=⟨fun z=>g3 ((L KL).curry z.1) (A.curry z.1) ((R KR).curry z.1) (3*(z.2:ℝ)-1),
    (g3_cont (Y:=I₀) (L KL).continuous A.continuous (R KR).continuous
      (L_end A KL hL) (R_start A KR hR)).comp (f:=fun z:I₀×I₀=>(z.1,3*(z.2:ℝ)-1)) (by fun_prop)⟩
lemma M_row(s:I₀):(M A KL KR hL hR).curry s=
    glue ((L KL).curry s) (A.curry s) ((R KR).curry s) (L_end A KL hL s) (R_start A KR hR s):=rfl
include hA hKL hKR in
theorem M_maps(z:I₀×I₀):M A KL KR hL hR z∈Y:=by
  change ((M A KL KR hL hR).curry z.1) z.2∈Y
  rw [M_row]
  rcases glue_cases (L_end A KL hL z.1) (R_start A KR hR z.1) z.2 with ⟨v,he,_⟩|⟨v,he⟩|⟨v,he,_⟩ <;> rw [he]
  · exact hKL _
  · exact hA _
  · exact hKR _
theorem M_left(s:I₀):M A KL KR hL hR (s,0)=KL (1,s):=by
  change ((M A KL KR hL hR).curry s) 0=_
  rw [M_row,glue_zero]
  change KL (revI 0,s)=_;rw [revI_zero]
theorem M_right(s:I₀):M A KL KR hL hR (s,1)=KR (1,s):=by
  change ((M A KL KR hL hR).curry s) 1=_
  rw [M_row,glue_one];rfl

include hLl hLr hRl hRr in
theorem M_endpoint_slice(s:I₀)(hs:s=0∨s=1):
    (M A KL KR hL hR).curry s=(A.curry s).comp pause:=by
  ext t
  have heL(u:I₀):(L KL).curry s u=A (s,0):=by
    change KL (revI u,s)=A (s,0)
    rcases hs with rfl|rfl
    · exact hLl _
    · exact hLr _
  have heR(u:I₀):(R KR).curry s u=A (s,1):=by
    change KR (u,s)=A (s,1)
    rcases hs with rfl|rfl
    · exact hRl _
    · exact hRr _
  change g3 ((L KL).curry s) (A.curry s) ((R KR).curry s) (3*(t:ℝ)-1)=
    A.curry s (g3 (constI 0) (ContinuousMap.id I₀) (constI 1) (3*(t:ℝ)-1))
  unfold g3
  split_ifs
  · rw [heL];rfl
  · rfl
  · rw [heR];rfl

end GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle
#print axioms GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle.M_maps
#print axioms GeneralMultibrot.ActualPrimitiveTrackCorrectedMiddle.M_endpoint_slice
