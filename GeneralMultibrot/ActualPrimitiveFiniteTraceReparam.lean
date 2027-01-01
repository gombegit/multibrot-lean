/-
Actual paths with one literal ordered finite geometric trace and
two positive parametrization partitions are related by a genuine
strict-interior reparametrization. This is the degree-neutral
interface for the source Conc regrouping.
-/
module
public import GeneralMultibrot.ActualPrimitiveFiniteReparam
public import Mathlib.Topology.ContinuousMap.Basic
@[expose] public section
noncomputable section
open Set Function Topology
open GeneralMultibrot.ActualPrimitiveFiniteReparam
namespace GeneralMultibrot.ActualPrimitiveFiniteTraceReparam
set_option maxHeartbeats 2400000
variable (n:ℕ)(t s:ℕ→ℝ)
variable (ht:∀a b:ℕ,a<b→b≤n→t a<t b)(hs:∀a b:ℕ,a<b→b≤n→s a<s b)
variable (hT0:t 0=0)(hT1:t n=1)(hS0:s 0=0)(hS1:s n=1)
def warpMap:C(I₀,I₀):=⟨fun x=>⟨warp n t s x,warp_mem n t s hs hS0 hS1 x⟩,
  ((warp_cont n t s).comp continuous_subtype_val).subtype_mk _⟩
include ht hT0 hS0 in
lemma warpMap_zero (hn:0<n):warpMap n t s hs hS0 hS1 0=0:=by
  apply Subtype.ext
  have hh:=warp_piece n t s ht hS0 (i:=0) hn (0:I₀)
  change warp n t s (t 0+(t (0+1)-t 0)*0)=s 0+(s (0+1)-s 0)*0 at hh
  simpa [warpMap,hT0,hS0] using hh
include ht hT1 hS0 hS1 in
lemma warpMap_one(hn:0<n):warpMap n t s hs hS0 hS1 1=1:=by
  apply Subtype.ext
  have hh:=warp_piece n t s ht hS0 (i:=n-1) (by omega) (1:I₀)
  change warp n t s (t (n-1)+(t (n-1+1)-t (n-1))*1)=s (n-1)+(s (n-1+1)-s (n-1))*1 at hh
  rw [show n-1+1=n by omega] at hh
  simp only [mul_one,add_sub_cancel] at hh
  simpa [warpMap,hT1,hS1] using hh

def aff (v:ℕ→ℝ)(hv:∀a b:ℕ,a<b→b≤n→v a<v b)(hv0:v 0=0)(hv1:v n=1)
    (i:ℕ)(hi:i<n)(u:I₀):I₀:=
  ⟨v i+(v (i+1)-v i)*(u:ℝ),by
    have hA:0≤v i:=by rw [←hv0];exact before_le n v hv (Nat.zero_le i) (by omega)
    have hB:v (i+1)≤1:=by rw [←hv1];exact before_le n v hv (by omega) le_rfl
    have hD:0≤v (i+1)-v i:=sub_nonneg.2 (hv _ _ (by omega) (by omega)).le
    constructor
    · exact add_nonneg hA (mul_nonneg hD u.property.1)
    · nlinarith [mul_le_of_le_one_right hD u.property.2]⟩

include ht hT0 hT1 in
lemma aff_cover(hn:0<n)(x:I₀):∃i:ℕ,∃hi:i<n,∃u:I₀,aff n t ht hT0 hT1 i hi u=x:=by
  obtain ⟨i,hi,hA,hB⟩:=interval_cover n hn t (x:ℝ) (by rw[hT0];exact x.property.1) (by rw[hT1];exact x.property.2)
  have hD:0<t (i+1)-t i:=sub_pos.2 (ht _ _ (by omega) (by omega))
  let u:I₀:=⟨((x:ℝ)-t i)/(t (i+1)-t i),div_nonneg (sub_nonneg.2 hA) hD.le,(div_le_one hD).2 (by linarith)⟩
  refine ⟨i,hi,u,Subtype.ext ?_⟩
  change t i+(t (i+1)-t i)*(((x:ℝ)-t i)/(t (i+1)-t i))=(x:ℝ)
  field_simp [hD.ne']
  ring

include ht hT0 hT1 in
lemma warpMap_aff {i:ℕ}(hi:i<n)(u:I₀):
    warpMap n t s hs hS0 hS1 (aff n t ht hT0 hT1 i hi u)=aff n s hs hS0 hS1 i hi u:=
  Subtype.ext (warp_piece n t s ht hS0 hi u)

variable {X:Type*}[TopologicalSpace X](P Q:C(I₀,X))
variable (hTrace:∀(i:ℕ)(hi:i<n)(u:I₀),
  Q (aff n t ht hT0 hT1 i hi u)=P (aff n s hs hS0 hS1 i hi u))
include ht hs hT0 hT1 hS0 hS1 hTrace in
theorem actual_same_finite_trace(hn:0<n):
    ∃f:C(I₀,I₀),f 0=0∧f 1=1∧
      (∀u:I₀,u≠0→u≠1→(f u:ℝ)∈Ioo (0:ℝ) 1)∧Q=P.comp f:=by
  let f:=warpMap n t s hs hS0 hS1
  refine ⟨f,warpMap_zero n t s ht hs hT0 hS0 hS1 hn,
    warpMap_one n t s ht hs hT1 hS0 hS1 hn,?_,?_⟩
  · intro u hu0 hu1
    exact warp_end_strict n t s ht hs hT0 hT1 hS0 hS1 hn u
      ⟨lt_of_le_of_ne u.property.1 (fun he=>hu0 (Subtype.ext he.symm)),
        lt_of_le_of_ne u.property.2 (fun he=>hu1 (Subtype.ext he))⟩
  · ext x
    obtain ⟨i,hi,u,rfl⟩:=aff_cover n t ht hT0 hT1 hn x
    change Q (aff n t ht hT0 hT1 i hi u)=P (f (aff n t ht hT0 hT1 i hi u))
    rw [show f (aff n t ht hT0 hT1 i hi u)=_ from warpMap_aff n t s ht hs hT0 hT1 hS0 hS1 hi u]
    exact hTrace i hi u
end GeneralMultibrot.ActualPrimitiveFiniteTraceReparam
#print axioms GeneralMultibrot.ActualPrimitiveFiniteTraceReparam.actual_same_finite_trace
